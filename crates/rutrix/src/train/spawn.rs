//! Spawn-on-full: when a network's training loss stops falling, it spawns a new
//! network from itself, and the child trains on the rest of the budget.
//!
//! Same protocol as the growth experiment ([`crate::train::grow`]): one
//! [784, h, 10] MLP, batch 64, Adam 1e-3, the last `VAL_N` training images held
//! out and never trained on, final numbers on the untouched 10k test set, and a
//! budget that counts training-step time only.
//!
//! Two variants (both at h=64, both spawned from the parent's own weights):
//!   `spawn-replace`   the child replaces the parent: train the parent until its
//!                     training loss plateaus, copy it into a child (small weight
//!                     noise, cold Adam, fresh data order), spend the rest of the
//!                     budget on the child. One network at inference.
//!   `spawn-ensemble`  the parent is frozen at the spawn and the child trains on
//!                     the rest of the budget; the two answer together by
//!                     averaging their logits. Two networks at inference, so
//!                     twice the forward FLOPs of one small net.
//!   `spawn-ens4`      the same with three spawns (four members), reported as an
//!                     exploratory point: it shows what more members cost and buy.
//!
//! The trigger is the *training* loss only: the mean batch loss over each
//! `TRAIN_EVERY_S` of training time, fed to the same plateau detector the growth
//! experiment uses. Validation loss is written to the CSV as a diagnostic and
//! decides nothing; in the growth experiment the validation plateau fired on
//! overfitting, which is why this experiment watches the training curve.

use crate::train::graph::Tape;
use crate::train::grow::{self, eval_test, Plateau, BATCH, LR, VAL_EVERY_S, VAL_N};
use crate::train::mnist::Mnist;
use crate::train::nn::Mlp;
use crate::train::optim::Adam;
use crate::train::rng::Rng;
use std::io::Write;
use std::time::Instant;

pub const IN: usize = 784;
pub const OUT: usize = 10;
pub const H: usize = 64;
/// Symmetry-breaking noise added to the child's copy of the parent's weights,
/// scaled like `grow::GROW_NOISE` (N(0, noise/sqrt(fan_in)) per weight).
pub const SPAWN_NOISE: f32 = 0.01;

/// Training-loss check cadence, in seconds of training time.
pub const TRAIN_EVERY_S: f64 = 0.5;
/// Patience and step size of the training-loss plateau detector.
pub const TRAIN_PATIENCE_S: f64 = 2.0;
pub const TRAIN_MIN_DELTA: f64 = 1e-4;

const EVAL_BATCH: usize = 256;

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    /// The child takes over; the parent is dropped.
    Replace,
    /// The parent is frozen and answers together with the child.
    Ensemble,
}

pub struct SpawnSpec {
    pub name: &'static str,
    pub hidden: usize,
    pub mode: Mode,
    pub max_spawns: usize,
    pub noise: f32,
}

/// The growth-experiment arms re-run on this machine for the comparison.
pub const SWEEP_BASE: [&str; 4] = ["fixed-small", "fixed-large", "grow", "grow-plateau"];
/// The spawn arms the sweep runs (the extra `spawn-ens4` arm stays available
/// through `train spawn spawn-ens4` but is not part of the 3-seed table).
pub const SWEEP_ARMS: [&str; 2] = ["spawn-replace", "spawn-ensemble"];

pub fn specs() -> Vec<SpawnSpec> {
    vec![
        SpawnSpec { name: "spawn-replace", hidden: H, mode: Mode::Replace, max_spawns: 1, noise: SPAWN_NOISE },
        SpawnSpec { name: "spawn-ensemble", hidden: H, mode: Mode::Ensemble, max_spawns: 1, noise: SPAWN_NOISE },
        SpawnSpec { name: "spawn-ens4", hidden: H, mode: Mode::Ensemble, max_spawns: 3, noise: SPAWN_NOISE },
    ]
}

/// Forward FLOPs per sample of one [784, h, 10] MLP (one MAC = 2 FLOPs, biases
/// and ReLUs ignored), the same count the cascade experiment reports.
pub fn mlp_flops(h: usize) -> f64 {
    2.0 * ((IN * h + h * OUT) as f64)
}

/// Add N(0, noise/sqrt(fan_in)) to every weight of every layer. Biases stay put.
pub fn perturb(model: &mut Mlp, rng: &mut Rng, noise: f32) {
    if noise == 0.0 {
        return;
    }
    for l in &mut model.layers {
        let sig = noise / (l.fan_in as f32).sqrt();
        for w in l.w.iter_mut() {
            *w += sig * rng.normal();
        }
    }
}

/// Mean softmax-CE loss and accuracy of an ensemble whose members' logits are
/// averaged (so the mixture's probability is the geometric mean of theirs).
pub fn eval_mean_logits(
    members: &[&Mlp],
    xs: &[u8],
    ys: &[u8],
    take: usize,
    threads: usize,
) -> (f64, f64) {
    assert!(!members.is_empty());
    let n = take.min(ys.len());
    let mut loss = 0.0f64;
    let mut correct = 0usize;
    let mut off = 0usize;
    while off < n {
        let b = EVAL_BATCH.min(n - off);
        let mut acc = vec![0.0f32; b * OUT];
        for m in members {
            let mut x = vec![0.0; b * IN];
            for r in 0..b {
                for p in 0..IN {
                    x[r * IN + p] = xs[(off + r) * IN + p] as f32 / 255.0;
                }
            }
            let l = m.forward_raw(&x, b, threads);
            for (a, v) in acc.iter_mut().zip(&l) {
                *a += *v;
            }
        }
        let k = members.len() as f32;
        for r in 0..b {
            let row: Vec<f32> = acc[r * OUT..(r + 1) * OUT].iter().map(|v| v / k).collect();
            let t = ys[off + r] as usize;
            let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let sum: f32 = row.iter().map(|v| (v - mx).exp()).sum();
            loss += (sum.ln() - (row[t] - mx)) as f64;
            let am = row
                .iter()
                .enumerate()
                .max_by(|a, b| a.1.partial_cmp(b.1).unwrap())
                .unwrap()
                .0;
            if am == t {
                correct += 1;
            }
        }
        off += b;
    }
    (loss / n as f64, correct as f64 / n as f64)
}

/// Max |change in logits| on the first 128 training images.
fn max_logit_change(before: &Mlp, after: &Mlp, data: &Mnist, threads: usize) -> f32 {
    let n = 128;
    let mut x = vec![0.0; n * IN];
    for r in 0..n {
        for p in 0..IN {
            x[r * IN + p] = data.train_x[r * IN + p] as f32 / 255.0;
        }
    }
    let b = before.forward_raw(&x, n, threads);
    let a = after.forward_raw(&x, n, threads);
    b.iter().zip(&a).map(|(u, v)| (u - v).abs()).fold(0.0, f32::max)
}

pub struct RunResult {
    pub arm: String,
    pub seed: u64,
    pub steps: u64,
    pub hidden: usize,
    pub params: usize,
    pub members: usize,
    pub test_loss: f64,
    pub test_acc: f64,
    pub member_accs: Vec<f64>,
    pub spawns: usize,
    pub first_spawn_s: Option<f64>,
    pub train_s: f64,
    pub wall_s: f64,
}

impl RunResult {
    pub fn flops(&self) -> f64 {
        mlp_flops(self.hidden) * self.members as f64
    }
}

/// Train one spawn arm for `seconds` of training time. Streams the curve to
/// `results/<arm>-s<seed>.csv`.
pub fn run_arm(
    arm: &str,
    seconds: u64,
    seed: u64,
    data: &Mnist,
    threads: usize,
    out_dir: &str,
) -> Result<RunResult, String> {
    let spec = specs().into_iter().find(|s| s.name == arm).ok_or_else(|| {
        let names: Vec<&str> = specs().iter().map(|s| s.name).collect();
        format!("unknown arm '{arm}' ({})", names.join("|"))
    })?;
    let budget = seconds as f64;
    let mut rng = Rng::new(seed);
    // Spawn noise from its own stream: the spawn fires at a data-dependent step, so
    // drawing the noise from the shuffle RNG made the seed machine-dependent.
    let mut spawn_rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x5A5A_A5A5_5A5A_A5A5);
    let mut model = Mlp::new(&mut rng, &[IN, spec.hidden, OUT]);
    let mut adam = Adam::new(LR);
    let n_train = data.train_y.len() - VAL_N;
    let mut order: Vec<usize> = (0..n_train).collect();
    rng.shuffle(&mut order);
    let mut pos = 0usize;

    let mut frozen: Vec<Mlp> = Vec::new();
    let mut detector = Plateau::new(TRAIN_PATIENCE_S, TRAIN_MIN_DELTA);
    let mut spawns = 0usize;
    let mut first_spawn_s: Option<f64> = None;

    std::fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
    let stem = format!("{out_dir}/{}-s{}", spec.name, seed);
    let mut csv = std::fs::File::create(format!("{stem}.csv")).map_err(|e| e.to_string())?;
    writeln!(
        csv,
        "# arm={} seed={} batch={} lr={} budget_s={} noise={} val_n={} trigger=train_loss patience_s={} min_delta={} every_s={} mode={} max_spawns={}",
        spec.name,
        seed,
        BATCH,
        LR,
        seconds,
        spec.noise,
        VAL_N,
        TRAIN_PATIENCE_S,
        TRAIN_MIN_DELTA,
        TRAIN_EVERY_S,
        match spec.mode {
            Mode::Replace => "replace",
            Mode::Ensemble => "ensemble",
        },
        spec.max_spawns
    )
    .map_err(|e| e.to_string())?;
    writeln!(csv, "train_s,step,members,train_loss,val_loss,val_acc").map_err(|e| e.to_string())?;

    println!(
        "arm={} h={} mode={} max_spawns={} budget={}s(train steps only) batch={} lr={} seed={} threads={} trigger=train-loss plateau({}s,{})",
        spec.name,
        spec.hidden,
        match spec.mode {
            Mode::Replace => "replace",
            Mode::Ensemble => "ensemble",
        },
        spec.max_spawns,
        seconds,
        BATCH,
        LR,
        seed,
        threads,
        TRAIN_PATIENCE_S,
        TRAIN_MIN_DELTA
    );

    let wall0 = Instant::now();
    let mut train_s = 0.0f64;
    let mut step = 0u64;
    let mut next_log = TRAIN_EVERY_S;
    let mut next_val = VAL_EVERY_S;
    let mut win_loss = 0.0f64;
    let mut win_n = 0u64;

    while train_s < budget {
        if pos + BATCH > n_train {
            rng.shuffle(&mut order);
            pos = 0;
        }
        let idx = &order[pos..pos + BATCH];
        pos += BATCH;
        let mut x = vec![0.0; BATCH * IN];
        let mut y = vec![0u32; BATCH];
        for (r, &i) in idx.iter().enumerate() {
            for p in 0..IN {
                x[r * IN + p] = data.train_x[i * IN + p] as f32 / 255.0;
            }
            y[r] = data.train_y[i] as u32;
        }

        let t_step = Instant::now();
        let mut tape = Tape::new(threads);
        let mut ps = Vec::new();
        let xv = tape.leaf(x, BATCH, IN);
        let logits = model.forward(&mut tape, xv, &mut ps);
        let loss_v = tape.softmax_ce(logits, &y);
        let loss = tape.value(loss_v)[0];
        tape.backward(loss_v);
        adam.step();
        for (l, &(wv, bv)) in model.layers.iter_mut().zip(&ps) {
            adam.update(&mut l.w, tape.grad(wv), &mut l.mw, &mut l.vw);
            adam.update(&mut l.b, tape.grad(bv), &mut l.mb, &mut l.vb);
        }
        train_s += t_step.elapsed().as_secs_f64();
        win_loss += loss as f64;
        win_n += 1;
        step += 1;

        if train_s >= next_log {
            let ema = win_loss / win_n.max(1) as f64;
            win_loss = 0.0;
            win_n = 0;
            let (vl, va) = if train_s >= next_val {
                next_val += VAL_EVERY_S;
                grow::eval_val(&model, data, threads)
            } else {
                (f64::NAN, f64::NAN)
            };
            writeln!(
                csv,
                "{:.2},{},{},{:.4},{:.4},{:.4}",
                train_s,
                step,
                frozen.len() + 1,
                ema,
                vl,
                va
            )
            .map_err(|e| e.to_string())?;
            let _ = csv.flush();

            // The spawn trigger: the training curve, never validation.
            if spawns < spec.max_spawns && detector.observe(train_s, ema) {
                let parent_acc = eval_test(&model, data, 10_000, threads).1;
                let before = model.clone();
                perturb(&mut model, &mut spawn_rng, spec.noise);
                let d = max_logit_change(&before, &model, data, threads);
                if spec.mode == Mode::Ensemble {
                    // Freeze the parent exactly as it was when it filled up.
                    frozen.push(before);
                }
                // Cold optimizer, fresh data order: the child is a new network
                // that starts from the parent's function.
                for l in &mut model.layers {
                    l.reset_optimizer_state();
                }
                adam = Adam::new(LR);
                rng.shuffle(&mut order);
                pos = 0;
                spawns += 1;
                first_spawn_s.get_or_insert(train_s);
                detector.reset(train_s);
                writeln!(
                    csv,
                    "# spawn t={:.2}s members={} hidden={} noise={} max|dlogit|={:.3e} parent_test10k_acc={:.4}",
                    train_s,
                    frozen.len() + 1,
                    model.layers[0].fan_out,
                    spec.noise,
                    d,
                    parent_acc
                )
                .map_err(|e| e.to_string())?;
                println!(
                    "  spawn {spawns} at t={:.2}s: train loss {:.4} plateaued; child copied (max|dlogit|={:.2e}), parent test10k acc {:.4}, members now {}",
                    train_s,
                    ema,
                    d,
                    parent_acc,
                    frozen.len() + 1
                );
            }
            next_log += TRAIN_EVERY_S;
        }
    }

    let wall_s = wall0.elapsed().as_secs_f64();
    let members: Vec<&Mlp> = frozen.iter().chain(std::iter::once(&model)).collect();
    let n_test = data.test_y.len().min(10_000);
    let (te_loss, te_acc) = if members.len() == 1 {
        eval_test(&model, data, n_test, threads)
    } else {
        eval_mean_logits(&members, &data.test_x, &data.test_y, n_test, threads)
    };
    let member_accs: Vec<f64> = members
        .iter()
        .map(|m| eval_test(m, data, n_test, threads).1)
        .collect();
    let params = model.n_params() * members.len();
    writeln!(
        csv,
        "# final steps={} train_s={:.2} wall_s={:.2} hidden={} params={} members={} test10k_loss={:.4} test10k_acc={:.4} spawns={} first_spawn_s={} member_accs={}",
        step,
        train_s,
        wall_s,
        model.layers[0].fan_out,
        params,
        members.len(),
        te_loss,
        te_acc,
        spawns,
        first_spawn_s.map(|v| format!("{v:.2}")).unwrap_or_default(),
        member_accs
            .iter()
            .map(|a| format!("{a:.4}"))
            .collect::<Vec<_>>()
            .join("|")
    )
    .map_err(|e| e.to_string())?;
    println!(
        "arm={} seed={} steps={} train_s={:.1} wall={:.1}s members={} spawns={} | test10k: loss={:.4} acc={:.4} | member accs {}",
        spec.name,
        seed,
        step,
        train_s,
        wall_s,
        members.len(),
        spawns,
        te_loss,
        te_acc,
        member_accs
            .iter()
            .map(|a| format!("{a:.4}"))
            .collect::<Vec<_>>()
            .join(" ")
    );
    Ok(RunResult {
        arm: spec.name.to_string(),
        seed,
        steps: step,
        hidden: model.layers[0].fan_out,
        params,
        members: members.len(),
        test_loss: te_loss,
        test_acc: te_acc,
        member_accs,
        spawns,
        first_spawn_s,
        train_s,
        wall_s,
    })
}

struct Parsed {
    arm: String,
    seed: u64,
    steps: u64,
    hidden: usize,
    params: usize,
    members: usize,
    loss: f64,
    acc: f64,
    member_accs: Vec<f64>,
    spawns: usize,
    growths: usize,
    first_spawn_s: Option<f64>,
    train_s: f64,
    wall_s: f64,
}

fn field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("{key}=");
    line.split_whitespace()
        .find(|w| w.starts_with(&pat))
        .map(|w| &w[pat.len()..])
}

fn parse_run(path: &str, want_budget_s: u64) -> Option<Parsed> {
    let text = std::fs::read_to_string(path).ok()?;
    // Only a run that used the budget being asked for now counts as done.
    let header = text.lines().next()?;
    if field(header, "budget_s")?.parse::<u64>().ok()? != want_budget_s {
        return None;
    }
    let final_line = text.lines().find(|l| l.starts_with("# final"))?;
    let member_accs = field(final_line, "member_accs")
        .map(|v| {
            v.split('|')
                .filter(|s| !s.is_empty())
                .filter_map(|s| s.parse::<f64>().ok())
                .collect()
        })
        .unwrap_or_default();
    Some(Parsed {
        arm: field(&text, "arm")?.to_string(),
        seed: field(&text, "seed")?.parse().ok()?,
        steps: field(final_line, "steps")?.parse().ok()?,
        hidden: field(final_line, "hidden")?.parse().ok()?,
        params: field(final_line, "params")?.parse().ok()?,
        members: field(final_line, "members").and_then(|v| v.parse().ok()).unwrap_or(1),
        loss: field(final_line, "test10k_loss")?.parse().ok()?,
        acc: field(final_line, "test10k_acc")?.parse().ok()?,
        member_accs,
        spawns: field(final_line, "spawns").and_then(|v| v.parse().ok()).unwrap_or(0),
        growths: field(final_line, "growths").and_then(|v| v.parse().ok()).unwrap_or(0),
        first_spawn_s: field(final_line, "first_spawn_s")
            .filter(|s| !s.is_empty())
            .and_then(|s| s.parse::<f64>().ok()),
        train_s: field(final_line, "train_s")?.parse().ok()?,
        wall_s: field(final_line, "wall_s")?.parse().ok()?,
    })
}

fn done(path: &str) -> bool {
    std::fs::read_to_string(path)
        .map(|t| t.lines().any(|l| l.starts_with("# final")))
        .unwrap_or(false)
}

/// Every arm of the comparison at one budget: the growth experiment's arms
/// re-run on this machine (`results/<out>/base/`) so every number in the table
/// comes from the same box, then the spawn arms (`results/<out>/`). Resumable:
/// a run whose CSV already has its `# final` line is skipped, and the sweep
/// stops starting new runs after SWEEP_GUARD_S seconds (default 100) so a long
/// sweep can be driven from a series of bounded calls.
pub fn sweep(seconds: u64, seeds: u64, threads: usize, out_dir: &str) {
    let data = crate::train::mnist::load(crate::train::mnist::DIR).unwrap_or_else(|e| {
        eprintln!("error: {e}");
        eprintln!(
            "MNIST data missing in {}; run ./fetch_data.sh once",
            crate::train::mnist::DIR
        );
        std::process::exit(1);
    });
    let seeds = seeds.max(1);
    let guard: f64 = std::env::var("SWEEP_GUARD_S")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(100.0);
    let t0 = Instant::now();
    let base_dir = format!("{out_dir}/base");
    let _ = std::fs::create_dir_all(&base_dir);

    // (arm, seed, path, is_baseline)
    let mut order: Vec<(&'static str, u64, String, bool)> = Vec::new();
    for spec in grow::arms().into_iter().filter(|s| SWEEP_BASE.contains(&s.name)) {
        for seed in 1..=seeds {
            order.push((
                spec.name,
                seed,
                format!("{base_dir}/{}-s{}.csv", spec.name, seed),
                true,
            ));
        }
    }
    for spec in specs().into_iter().filter(|s| SWEEP_ARMS.contains(&s.name)) {
        for seed in 1..=seeds {
            order.push((spec.name, seed, format!("{out_dir}/{}-s{}.csv", spec.name, seed), false));
        }
    }
    let total = order.len();
    let mut done_n = 0usize;
    for (arm, seed, path, is_base) in &order {
        if done(path) {
            done_n += 1;
            continue;
        }
        if t0.elapsed().as_secs_f64() > guard {
            println!("pause: {done_n}/{total} runs done; call the same command again to resume");
            return;
        }
        let r = if *is_base {
            grow::run_arm(arm, seconds, *seed, &data, threads, &base_dir, false).map(|_| ())
        } else {
            run_arm(arm, seconds, *seed, &data, threads, out_dir).map(|_| ())
        };
        if let Err(e) = r {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
        done_n += 1;
    }

    // Aggregate.
    let mut rows: Vec<Parsed> = Vec::new();
    for (_, _, path, _) in &order {
        match parse_run(path, seconds) {
            Some(r) => rows.push(r),
            None => {
                println!("pause: {path} missing its final line; call the same command again");
                return;
            }
        }
    }
    let large_flops = mlp_flops(grow::H_LARGE);
    let mut out = String::new();
    out.push_str("arm,seed,steps,hidden,members,params,test10k_loss,test10k_acc,train_s,wall_s,spawns,growths,first_spawn_s,flops_per_sample,member_accs\n");
    for r in &rows {
        out.push_str(&format!(
            "{},{},{},{},{},{},{:.4},{:.4},{:.2},{:.2},{},{},{},{:.0},{}\n",
            r.arm,
            r.seed,
            r.steps,
            r.hidden,
            r.members,
            r.params,
            r.loss,
            r.acc,
            r.train_s,
            r.wall_s,
            r.spawns,
            r.growths,
            r.first_spawn_s.map(|v| format!("{v:.2}")).unwrap_or_default(),
            mlp_flops(r.hidden) * r.members as f64,
            r.member_accs
                .iter()
                .map(|a| format!("{a:.4}"))
                .collect::<Vec<_>>()
                .join("|")
        ));
    }
    let _ = std::fs::write(format!("{out_dir}/spawn-summary.csv"), &out);

    let mut arms_in_order: Vec<&str> = grow::arms()
        .iter()
        .map(|s| s.name)
        .filter(|n| SWEEP_BASE.contains(n))
        .collect();
    arms_in_order.extend_from_slice(&SWEEP_ARMS);
    println!(
        "\n== spawn-on-full: {seconds}s of training time per run, seeds 1..={seeds}, threads={threads} =="
    );
    println!(
        "{:<18} {:>4} {:>7} {:>9} {:>9} {:>9} {:>9} {:>7} {:>6} {:>8} {:>8}",
        "arm", "nets", "params", "acc_mean", "acc_min", "acc_max", "loss_mean", "steps", "events", "FLOPs/s", "vs large"
    );
    for arm in arms_in_order {
        let rs: Vec<&Parsed> = rows.iter().filter(|r| r.arm == arm).collect();
        if rs.is_empty() {
            continue;
        }
        let k = rs.len() as f64;
        let acc_mean = rs.iter().map(|r| r.acc).sum::<f64>() / k;
        let acc_min = rs.iter().map(|r| r.acc).fold(f64::INFINITY, f64::min);
        let acc_max = rs.iter().map(|r| r.acc).fold(f64::NEG_INFINITY, f64::max);
        let loss_mean = rs.iter().map(|r| r.loss).sum::<f64>() / k;
        let steps = rs.iter().map(|r| r.steps as f64).sum::<f64>() / k;
        let spawns = rs.iter().map(|r| (r.spawns + r.growths) as f64).sum::<f64>() / k;
        let flops = mlp_flops(rs[0].hidden) * rs[0].members as f64;
        println!(
            "{:<18} {:>4} {:>7} {:>9.4} {:>9.4} {:>9.4} {:>9.4} {:>7.0} {:>6.1} {:>8.0} {:>7.2}x",
            arm,
            rs[0].members,
            rs[0].params,
            acc_mean,
            acc_min,
            acc_max,
            loss_mean,
            steps,
            spawns,
            flops,
            large_flops / flops
        );
    }
    println!("events = spawns (spawn arms) or growths (growth arms); every arm gets the same {seconds}s of training-step time");
    println!(
        "{out_dir}/spawn-summary.csv written; per-run curves in {out_dir}/<arm>-s<seed>.csv, baselines in {base_dir}/"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flops_follow_the_width_and_the_members() {
        assert!((mlp_flops(64) - 101_632.0).abs() < 1e-6);
        assert!((mlp_flops(512) - 813_056.0).abs() < 1e-6);
    }

    #[test]
    fn zero_noise_copy_is_the_same_function_and_a_cold_optimizer() {
        // NOT A LIBRARY LAW, on purpose, for two separate reasons. The first half is
        // that a zero perturbation adds nothing to the weights, which is a fact about
        // `perturb`'s arithmetic and not an identity about a polynomial. The second
        // is that `reset_optimizer_state` clears the Adam moments, and no term in
        // this surface can name an optimizer's state.
        let mut rng = Rng::new(7);
        let mut a = Mlp::new(&mut rng, &[5, 8, 3]);
        let b = a.clone();
        let x: Vec<f32> = (0..16 * 5).map(|_| rng.normal()).collect();
        perturb(&mut a, &mut rng, 0.0);
        let la = a.forward_raw(&x, 16, 1);
        let lb = b.forward_raw(&x, 16, 1);
        assert!(la.iter().zip(&lb).all(|(u, v)| u == v));
        // a real perturbation moves the function only slightly
        perturb(&mut a, &mut rng, SPAWN_NOISE);
        let la2 = a.forward_raw(&x, 16, 1);
        let d = la.iter().zip(&la2).map(|(u, v)| (u - v).abs()).fold(0.0f32, f32::max);
        assert!(d < 0.1, "max|dlogit| {d}");
        // reset_optimizer_state clears Adam moments
        for l in &mut a.layers {
            l.mw.iter_mut().for_each(|v| *v = 1.0);
            l.reset_optimizer_state();
            assert!(l.mw.iter().all(|&v| v == 0.0));
            assert!(l.vw.iter().all(|&v| v == 0.0));
        }
    }

    #[test]
    fn ensemble_of_one_matches_the_single_net() {
        // NOT A LIBRARY LAW, on purpose. The claim is that the mean over one member
        // is that member's own loss, and a mean needs a division. This surface has
        // none, so the statement collapses to `a = a` - the empty-row shape the
        // library header warns about - and a row like that raises `proved` without
        // proving anything. The content is that the averaging code divides by the
        // member count, which is a fact about `eval_mean_logits` and not a
        // polynomial.
        let mut rng = Rng::new(3);
        let m = Mlp::new(&mut rng, &[784, 8, 10]);
        let xs: Vec<u8> = (0..32 * 784).map(|_| (rng.f32() * 255.0) as u8).collect();
        let ys: Vec<u8> = (0..32).map(|_| (rng.f32() * 10.0) as u8).collect();
        let (l1, a1) = eval_mean_logits(&[&m], &xs, &ys, 32, 1);
        // same thing computed by hand from forward_raw
        let x: Vec<f32> = xs.iter().map(|&v| v as f32 / 255.0).collect();
        let logits = m.forward_raw(&x, 32, 1);
        let mut loss = 0.0f64;
        let mut correct = 0usize;
        for r in 0..32 {
            let row = &logits[r * 10..(r + 1) * 10];
            let t = ys[r] as usize;
            let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let sum: f32 = row.iter().map(|v| (v - mx).exp()).sum();
            loss += (sum.ln() - (row[t] - mx)) as f64;
            let am = row.iter().enumerate().max_by(|a, b| a.1.partial_cmp(b.1).unwrap()).unwrap().0;
            if am == t {
                correct += 1;
            }
        }
        assert!((l1 - loss / 32.0).abs() < 1e-9);
        assert!((a1 - correct as f64 / 32.0).abs() < 1e-12);
    }

    #[test]
    fn two_identical_members_average_to_one() {
        // NOT A LIBRARY LAW, on purpose. Two identical members averaged are one, and
        // that is `(a + a) / 2 = a`. With no division the only writable form is
        // `a + a = 2*a`, which `identity` closes because both sides are one
        // polynomial - vacuous, and the vacuity is invisible to the step count. What
        // is worth checking is that the code divides by the member count at all, and
        // that is not a term.
        let mut rng = Rng::new(5);
        let m = Mlp::new(&mut rng, &[784, 8, 10]);
        let xs: Vec<u8> = (0..16 * 784).map(|_| (rng.f32() * 255.0) as u8).collect();
        let ys: Vec<u8> = (0..16).map(|_| (rng.f32() * 10.0) as u8).collect();
        let one = eval_mean_logits(&[&m], &xs, &ys, 16, 1);
        let two = eval_mean_logits(&[&m, &m], &xs, &ys, 16, 1);
        assert!((one.0 - two.0).abs() < 1e-6);
        assert!((one.1 - two.1).abs() < 1e-12);
    }
}
