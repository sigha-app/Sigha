//! The growing-network experiment: fixed-small vs fixed-large vs two growing
//! arms, each trained for the same amount of *training* time on MNIST.
//!
//! Growth policies compared against the fixed baselines:
//!   - `grow`: scheduled doubling at 25/50/75% of the budget (milestone 1).
//!   - `grow-plateau`: doubling when the held-out validation loss stops
//!     improving (no new best by `min_delta` for `patience_s` training seconds).
//!
//! Protocol: the last `VAL_N` training images are held out for validation and
//! are never trained on; growth decisions use that split only. Final numbers are
//! on the 10k test set, which no arm sees during training or growth. The budget
//! counts training-step time only (validation and growth cost are excluded), so
//! every arm gets the same amount of training work; total wall time is reported
//! separately because evaluation is more expensive at larger widths.

use crate::train::graph::Tape;
use crate::train::mnist::Mnist;
use crate::train::nn::Mlp;
use crate::train::optim::Adam;
use crate::train::rng::Rng;
use std::io::Write;
use std::time::Instant;

/// Symmetry-breaking noise scale for `widen_split` (see nn.rs).
pub const GROW_NOISE: f32 = 0.01;

pub const BATCH: usize = 64;
pub const LR: f32 = 1e-3;
pub const H_SMALL: usize = 64;
pub const H_LARGE: usize = 512;
/// Fractions of the time budget at which the scheduled `grow` arm doubles.
pub const GROW_AT: [f64; 3] = [0.25, 0.5, 0.75];

/// Training images held out for validation (growth decisions only).
pub const VAL_N: usize = 2000;
/// Validation cadence, in seconds of training time.
pub const VAL_EVERY_S: f64 = 2.0;

/// When an arm grows.
#[derive(Clone, Copy)]
pub enum Policy {
    /// Never grows.
    Fixed,
    /// Doubles at these fractions of the budget.
    Scheduled(&'static [f64]),
    /// Doubles when validation loss has not improved for `patience_s` seconds.
    Plateau { patience_s: f64, min_delta: f64 },
}

pub struct ArmSpec {
    pub name: &'static str,
    pub hidden0: usize,
    pub grow_to: Option<usize>,
    pub policy: Policy,
    /// On a plateau, widen all the way to `grow_to` in one event instead of one
    /// doubling per plateau.
    pub jump: bool,
}

/// The arms of the experiment. `grow` is milestone 1's schedule, kept so the
/// two growth policies can be compared in one run.
pub fn arms() -> Vec<ArmSpec> {
    vec![
        ArmSpec { name: "fixed-small", hidden0: H_SMALL, grow_to: None, policy: Policy::Fixed, jump: false },
        ArmSpec { name: "fixed-large", hidden0: H_LARGE, grow_to: None, policy: Policy::Fixed, jump: false },
        ArmSpec {
            name: "grow",
            hidden0: H_SMALL,
            grow_to: Some(H_LARGE),
            policy: Policy::Scheduled(&GROW_AT),
            jump: false,
        },
        ArmSpec {
            name: "grow-plateau",
            hidden0: H_SMALL,
            grow_to: Some(H_LARGE),
            policy: Policy::Plateau { patience_s: 2.0, min_delta: 1e-4 },
            jump: false,
        },
        ArmSpec {
            name: "grow-plateau-jump",
            hidden0: H_SMALL,
            grow_to: Some(H_LARGE),
            policy: Policy::Plateau { patience_s: 2.0, min_delta: 1e-4 },
            jump: true,
        },
    ]
}

/// "Validation loss stopped improving" detector, measured in training seconds.
///
/// `observe` returns true when the best validation loss has not improved by at
/// least `min_delta` for `patience_s` seconds. It is a plain struct with no
/// randomness so it can be unit tested on a synthetic curve.
pub struct Plateau {
    pub patience_s: f64,
    pub min_delta: f64,
    best: f64,
    since_best_s: f64,
    fired: bool,
}

impl Plateau {
    pub fn new(patience_s: f64, min_delta: f64) -> Self {
        Plateau { patience_s, min_delta, best: f64::INFINITY, since_best_s: 0.0, fired: false }
    }

    /// Forget the current best; call after a growth event.
    pub fn reset(&mut self, t_s: f64) {
        self.best = f64::INFINITY;
        self.since_best_s = t_s;
        self.fired = false;
    }

    /// Feed one validation measurement. True means "grow now". Fires once per
    /// plateau; a fresh best (after `reset`) re-arms it.
    pub fn observe(&mut self, t_s: f64, val: f64) -> bool {
        if val < self.best - self.min_delta {
            self.best = val;
            self.since_best_s = t_s;
            self.fired = false;
            false
        } else if !self.fired && t_s - self.since_best_s >= self.patience_s {
            self.fired = true;
            true
        } else {
            false
        }
    }

    pub fn best(&self) -> f64 {
        self.best
    }
}

/// Loss (mean softmax CE) and accuracy over `take` images of a byte split
/// starting at `off`.
fn eval_split(
    model: &Mlp,
    xs: &[u8],
    ys: &[u8],
    off: usize,
    take: usize,
    threads: usize,
) -> (f64, f64) {
    let n = take.min(ys.len() - off);
    let mut loss = 0.0f64;
    let mut correct = 0usize;
    let mut done = 0;
    while done < n {
        let b = 256usize.min(n - done);
        let mut x = vec![0.0; b * 784];
        for r in 0..b {
            for p in 0..784 {
                x[r * 784 + p] = xs[(off + done + r) * 784 + p] as f32 / 255.0;
            }
        }
        let logits = model.forward_raw(&x, b, threads);
        for r in 0..b {
            let row = &logits[r * 10..(r + 1) * 10];
            let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let sum: f32 = row.iter().map(|v| (v - mx).exp()).sum();
            let t = ys[off + done + r] as usize;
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
        done += b;
    }
    (loss / n as f64, correct as f64 / n as f64)
}

/// Loss and accuracy on the first `take` test images.
pub fn eval_test(model: &Mlp, data: &Mnist, take: usize, threads: usize) -> (f64, f64) {
    eval_split(model, &data.test_x, &data.test_y, 0, take, threads)
}

/// Loss and accuracy on the held-out validation split.
pub fn eval_val(model: &Mlp, data: &Mnist, threads: usize) -> (f64, f64) {
    let off = data.train_y.len() - VAL_N;
    eval_split(model, &data.train_x, &data.train_y, off, VAL_N, threads)
}

/// Max |change in logits| on the first 128 training images between two models.
fn max_logit_change(before: &Mlp, after: &Mlp, data: &Mnist, threads: usize) -> f32 {
    let n = 128;
    let mut x = vec![0.0; n * 784];
    for r in 0..n {
        for p in 0..784 {
            x[r * 784 + p] = data.train_x[r * 784 + p] as f32 / 255.0;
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
    pub test_loss: f64,
    pub test_acc: f64,
    pub train_s: f64,
    pub wall_s: f64,
    pub growths: usize,
    pub first_growth_s: Option<f64>,
}

/// One growth event: widen, measure how much the function moved, log it.
#[allow(clippy::too_many_arguments)]
fn grow_once(
    model: &mut Mlp,
    rng: &mut Rng,
    data: &Mnist,
    threads: usize,
    csv: &mut std::fs::File,
    train_s: f64,
    reason: &str,
) -> Result<usize, String> {
    let before = model.clone();
    let tg = Instant::now();
    model.widen_hidden(0, rng, GROW_NOISE);
    let d = max_logit_change(&before, model, data, threads);
    let grew = model.layers[0].fan_out;
    writeln!(
        csv,
        "# growth t={:.2}s hidden={} reason={} max|dlogit|={:.3e} cost={:.1}ms",
        train_s,
        grew,
        reason,
        d,
        tg.elapsed().as_secs_f64() * 1e3
    )
    .map_err(|e| e.to_string())?;
    println!(
        "  growth at t={:.2}s ({reason}): hidden -> {}, max|dlogit|={:.2e} on 128 images",
        train_s, grew, d
    );
    Ok(grew)
}

/// Train one arm for `seconds` of training time (validation and growth overhead
/// excluded from the budget). Streams the curve to `results/<arm>-s<seed>.csv`
/// and the final weights to `results/<arm>-s<seed>-final.bin`.
pub fn run_arm(
    arm_name: &str,
    seconds: u64,
    seed: u64,
    data: &Mnist,
    threads: usize,
    out_dir: &str,
    save_ckpt: bool,
) -> Result<RunResult, String> {
    let spec = arms()
        .into_iter()
        .find(|a| a.name == arm_name)
        .ok_or_else(|| {
            let names: Vec<&str> = arms().iter().map(|a| a.name).collect();
            format!("unknown arm '{arm_name}' ({})", names.join("|"))
        })?;
    let mut rng = Rng::new(seed);
    // Growth noise comes from its own stream, seeded from the seed alone. Drawn from
    // the data-shuffle RNG it depended on how many steps had run before the growth,
    // so the same seed produced different noise on a faster machine or with more
    // threads: the run was not reproducible from its seed.
    let mut grow_rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_5A5A_A5A5);
    let mut model = Mlp::new(&mut rng, &[784, spec.hidden0, 10]);
    let mut adam = Adam::new(LR);
    let n_train = data.train_y.len() - VAL_N;
    let mut order: Vec<usize> = (0..n_train).collect();
    rng.shuffle(&mut order);
    let mut pos = 0usize;

    let wall0 = Instant::now();
    let mut train_s = 0.0f64;
    let mut growths = 0usize;
    let mut first_growth_s: Option<f64> = None;
    let mut next_val = 0.0f64;
    let mut next_sched = 0usize;
    let mut plateau = match spec.policy {
        Policy::Plateau { patience_s, min_delta } => Some(Plateau::new(patience_s, min_delta)),
        _ => { crate::law!(catchall); None }
    };

    std::fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
    let stem = format!("{out_dir}/{}-s{}", spec.name, seed);
    let mut csv = std::fs::File::create(format!("{stem}.csv")).map_err(|e| e.to_string())?;
    writeln!(
        csv,
        "# arm={} seed={} batch={} lr={} budget_s={} noise={} val_n={} val_every_s={} policy={}",
        spec.name,
        seed,
        BATCH,
        LR,
        seconds,
        GROW_NOISE,
        VAL_N,
        VAL_EVERY_S,
        match spec.policy {
            Policy::Fixed => "fixed".to_string(),
            Policy::Scheduled(_) => "scheduled 25/50/75%".to_string(),
            Policy::Plateau { patience_s, min_delta } =>
                format!("plateau patience={patience_s}s min_delta={min_delta}"),
        }
    )
    .map_err(|e| e.to_string())?;
    writeln!(csv, "train_s,step,hidden,train_loss,val_loss,val_acc").map_err(|e| e.to_string())?;

    println!(
        "arm={} hidden0={} grow_to={:?} budget={}s(budget counts training steps only) batch={} lr={} seed={} threads={}",
        spec.name, spec.hidden0, spec.grow_to, seconds, BATCH, LR, seed, threads
    );

    let mut step = 0u64;
    let mut recent_loss = 0.0f64;
    let mut recent_n = 0u64;

    while train_s < seconds as f64 {
        // Scheduled growth (milestone 1's policy).
        if let (Policy::Scheduled(fractions), Some(grow_to)) = (spec.policy, spec.grow_to) {
            while next_sched < fractions.len()
                && train_s >= fractions[next_sched] * seconds as f64
                && model.layers[0].fan_out < grow_to
            {
                let reason = format!("schedule {:.0}%", fractions[next_sched] * 100.0);
                grow_once(&mut model, &mut grow_rng, data, threads, &mut csv, train_s, &reason)?;
                growths += 1;
                first_growth_s.get_or_insert(train_s);
                next_sched += 1;
            }
        }

        if pos + BATCH > n_train {
            rng.shuffle(&mut order);
            pos = 0;
        }
        let idx = &order[pos..pos + BATCH];
        pos += BATCH;
        let mut x = vec![0.0; BATCH * 784];
        let mut y = vec![0u32; BATCH];
        for (r, &i) in idx.iter().enumerate() {
            for p in 0..784 {
                x[r * 784 + p] = data.train_x[i * 784 + p] as f32 / 255.0;
            }
            y[r] = data.train_y[i] as u32;
        }

        let t_step = Instant::now();
        let mut tape = Tape::new(threads);
        let mut ps = Vec::new();
        let xv = tape.leaf(x, BATCH, 784);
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
        recent_loss += loss as f64;
        recent_n += 1;
        step += 1;

        if train_s >= next_val {
            let (vl, va) = eval_val(&model, data, threads);
            let avg = recent_loss / recent_n.max(1) as f64;
            recent_loss = 0.0;
            recent_n = 0;
            writeln!(
                csv,
                "{:.2},{},{},{:.4},{:.4},{:.4}",
                train_s,
                step,
                model.layers[0].fan_out,
                avg,
                vl,
                va
            )
            .map_err(|e| e.to_string())?;
            let _ = csv.flush();
            // Plateau growth: fires when validation has stopped improving.
            if let (Some(p), Some(grow_to)) = (plateau.as_mut(), spec.grow_to) {
                if model.layers[0].fan_out < grow_to && p.observe(train_s, vl) {
                    let reason = format!("val plateau {:.0}s", p.patience_s);
                    loop {
                        grow_once(&mut model, &mut grow_rng, data, threads, &mut csv, train_s, &reason)?;
                        growths += 1;
                        if !spec.jump || model.layers[0].fan_out >= grow_to {
                            break;
                        }
                    }
                    first_growth_s.get_or_insert(train_s);
                    p.reset(train_s);
                }
            }
            // From the moment the check finished, not from the previous deadline: a
            // slow step (or a growth inside the check) used to leave the next check
            // already due, firing it again immediately.
            next_val = train_s + VAL_EVERY_S;
        }
    }

    let wall_s = wall0.elapsed().as_secs_f64();
    let (te_loss, te_acc) = eval_test(&model, data, 10_000, threads);
    // Save the checkpoint before writing `# final`: the sweep treats `# final` as
    // "this run is done", so a failed save after it would be skipped forever.
    let ckpt = format!("{stem}-final.bin");
    if save_ckpt {
        model.save(&ckpt).map_err(|e| format!("checkpoint {ckpt}: {e}"))?;
    }
    writeln!(
        csv,
        "# final steps={} train_s={:.2} wall_s={:.2} hidden={} params={} test10k_loss={:.4} test10k_acc={:.4} growths={}",
        step,
        train_s,
        wall_s,
        model.layers[0].fan_out,
        model.n_params(),
        te_loss,
        te_acc,
        growths
    )
    .map_err(|e| e.to_string())?;
    let _ = csv.flush();
    println!(
        "arm={} seed={} steps={} train_s={:.1} wall={:.1}s h={} growths={} | test10k: loss={:.4} acc={:.4}{}",
        spec.name,
        seed,
        step,
        train_s,
        wall_s,
        model.layers[0].fan_out,
        growths,
        te_loss,
        te_acc,
        if save_ckpt { format!(" | checkpoint {ckpt}") } else { String::new() }
    );
    Ok(RunResult {
        arm: spec.name.to_string(),
        seed,
        steps: step,
        hidden: model.layers[0].fan_out,
        params: model.n_params(),
        test_loss: te_loss,
        test_acc: te_acc,
        train_s,
        wall_s,
        growths,
        first_growth_s,
    })
}

/// Steps/s at a given width, synthetic data. For sizing the time budget.
pub fn probe(threads: usize) {
    for h in [64usize, 512] {
        let mut rng = Rng::new(1);
        let mut model = Mlp::new(&mut rng, &[784, h, 10]);
        let mut adam = Adam::new(LR);
        let x: Vec<f32> = (0..BATCH * 784).map(|_| rng.f32()).collect();
        let y: Vec<u32> = (0..BATCH).map(|_| (rng.f32() * 10.0) as u32).collect();
        // warmup
        for _ in 0..3 {
            let mut tape = Tape::new(threads);
            let mut ps = Vec::new();
            let xv = tape.leaf(x.clone(), BATCH, 784);
            let logits = model.forward(&mut tape, xv, &mut ps);
            let lv = tape.softmax_ce(logits, &y);
            tape.backward(lv);
        }
        let t0 = Instant::now();
        let steps = 30;
        for _ in 0..steps {
            let mut tape = Tape::new(threads);
            let mut ps = Vec::new();
            let xv = tape.leaf(x.clone(), BATCH, 784);
            let logits = model.forward(&mut tape, xv, &mut ps);
            let lv = tape.softmax_ce(logits, &y);
            tape.backward(lv);
            adam.step();
            for (l, &(wv, bv)) in model.layers.iter_mut().zip(&ps) {
                adam.update(&mut l.w, tape.grad(wv), &mut l.mw, &mut l.vw);
                adam.update(&mut l.b, tape.grad(bv), &mut l.mb, &mut l.vb);
            }
        }
        let dt = t0.elapsed().as_secs_f64() / steps as f64;
        println!("h={:>4}: {:.1} ms/step ({:.0} steps/s), threads={}", h, dt * 1e3, 1.0 / dt, threads);
    }
}
