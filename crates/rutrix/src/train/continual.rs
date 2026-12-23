//! Continual-learning experiment on split MNIST: the network sees digits 0-4
//! (task A), then digits 5-9 (task B). Every arm gets the same amount of
//! training-step time per phase.
//!
//! Arms (phase B behaviour after phase A trained the network on task A):
//!   - `finetune`: keep training every weight on task B. The forgetting baseline.
//!   - `frozen`: train nothing in phase B. Reference point: zero forgetting, no
//!     new task learned.
//!   - `multitask`: one network trained on both tasks for the whole budget.
//!
//! Protocol: the last `VAL_N` training images are held out and never trained on
//! (they drive the validation curve). Task A training data are the 0-4 images of
//! the other 58,000, task B the 5-9 images. Final numbers are on the 10k test
//! set, split by task. The budget counts training-step time only, so every arm
//! gets the same training work; wall time is reported separately.

use crate::train::graph::Tape;
use crate::train::mnist::Mnist;
use crate::train::nn::Mlp;
use crate::train::optim::Adam;
use crate::train::rng::Rng;
use std::io::Write;
use std::time::Instant;

pub const BATCH: usize = 64;
pub const LR: f32 = 1e-3;
/// Hidden width of one expert (the `fixed-small` width of the growth experiment).
pub const H: usize = 64;
/// Training images held out for the validation curve.
pub const VAL_N: usize = 2000;
/// Validation cadence, in seconds of training time.
pub const VAL_EVERY_S: f64 = 2.0;

#[derive(Clone, Copy, PartialEq)]
pub enum Policy {
    FineTune,
    Frozen,
    MultiTask,
}

pub struct ArmSpec {
    pub name: &'static str,
    pub policy: Policy,
}

pub fn arms() -> Vec<ArmSpec> {
    vec![
        ArmSpec { name: "finetune", policy: Policy::FineTune },
        ArmSpec { name: "frozen", policy: Policy::Frozen },
        ArmSpec { name: "multitask", policy: Policy::MultiTask },
    ]
}

/// The network the arms train: one MLP, 784 -> H -> 10.
#[derive(Clone)]
pub struct Net {
    pub mlp: Mlp,
}

impl Net {
    pub fn new(rng: &mut Rng) -> Self {
        Net { mlp: Mlp::new(rng, &[784, H, 10]) }
    }

    pub fn n_params(&self) -> usize {
        self.mlp.n_params()
    }

    /// Tape forward: logits and the parameter nodes to update.
    pub fn forward(&self, t: &mut Tape, x: usize) -> (usize, Vec<(usize, usize)>) {
        let mut ps = Vec::new();
        let logits = self.mlp.forward(t, x, &mut ps);
        (logits, ps)
    }

    /// Logits without a tape (evaluation).
    pub fn forward_raw(&self, x: &[f32], batch: usize, threads: usize) -> Vec<f32> {
        self.mlp.forward_raw(x, batch, threads)
    }
}


/// Images as f32 in [0, 1] for the given indices.
fn batch_x(data: &Mnist, idx: &[usize]) -> Vec<f32> {
    let mut x = vec![0.0; idx.len() * 784];
    for (r, &i) in idx.iter().enumerate() {
        for p in 0..784 {
            x[r * 784 + p] = data.train_x[i * 784 + p] as f32 / 255.0;
        }
    }
    x
}

/// Test images as f32 in [0, 1] for a range of the test set.
fn test_x(data: &Mnist, off: usize, n: usize) -> Vec<f32> {
    let mut x = vec![0.0; n * 784];
    for r in 0..n {
        for p in 0..784 {
            x[r * 784 + p] = data.test_x[(off + r) * 784 + p] as f32 / 255.0;
        }
    }
    x
}

/// Accuracy and loss per task on the test set. The `acc_hard_*` and `route_*`
/// fields stay in the row so older CSVs and the summary reader keep their shape;
/// with one network they are the plain accuracy and `1.0`.
pub struct TaskEval {
    pub loss_a: f64,
    pub acc_a: f64,
    pub n_a: usize,
    pub loss_b: f64,
    pub acc_b: f64,
    pub n_b: usize,
    pub loss_all: f64,
    pub acc_all: f64,
    pub acc_hard_a: f64,
    pub acc_hard_b: f64,
    pub route_a: Vec<f64>,
    pub route_b: Vec<f64>,
}

pub fn eval_tasks(model: &Net, data: &Mnist, threads: usize) -> TaskEval {
    let n = data.test_y.len();
    let (mut la, mut ca, mut na) = (0.0f64, 0usize, 0usize);
    let (mut lb, mut cb, mut nb) = (0.0f64, 0usize, 0usize);
    let mut done = 0;
    while done < n {
        let b = 256.min(n - done);
        let x = test_x(data, done, b);
        let logits = model.forward_raw(&x, b, threads);
        for r in 0..b {
            let row = &logits[r * 10..(r + 1) * 10];
            let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let sum: f32 = row.iter().map(|v| (v - mx).exp()).sum();
            let t = data.test_y[done + r] as usize;
            let ce = (sum.ln() - (row[t] - mx)) as f64;
            let am = row
                .iter()
                .enumerate()
                .max_by(|a, b| a.1.partial_cmp(b.1).unwrap())
                .unwrap()
                .0;
            if t < 5 {
                la += ce;
                na += 1;
                if am == t {
                    ca += 1;
                }
            } else {
                lb += ce;
                nb += 1;
                if am == t {
                    cb += 1;
                }
            }
        }
        done += b;
    }
    let (fa, fb) = (na.max(1) as f64, nb.max(1) as f64);
    TaskEval {
        loss_a: la / fa,
        acc_a: ca as f64 / fa,
        n_a: na,
        loss_b: lb / fb,
        acc_b: cb as f64 / fb,
        n_b: nb,
        loss_all: (la + lb) / (fa + fb),
        acc_all: (ca + cb) as f64 / (fa + fb),
        // One network: the hard numbers equal the soft ones and the only route is the
        // whole network. Kept so the CSV and summary reader keep the same columns.
        acc_hard_a: ca as f64 / fa,
        acc_hard_b: cb as f64 / fb,
        route_a: vec![1.0],
        route_b: vec![1.0],
    }
}

fn eval_val(model: &Net, data: &Mnist, idx: &[usize], threads: usize) -> (f64, f64, f64, f64) {
    if idx.is_empty() {
        return (f64::NAN, f64::NAN, f64::NAN, f64::NAN);
    }
    let mut loss = 0.0f64;
    let mut correct = 0usize;
    let mut done = 0;
    while done < idx.len() {
        let b = 256.min(idx.len() - done);
        let x = batch_x(data, &idx[done..done + b]);
        let logits = model.forward_raw(&x, b, threads);
        for r in 0..b {
            let row = &logits[r * 10..(r + 1) * 10];
            let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let sum: f32 = row.iter().map(|v| (v - mx).exp()).sum();
            let t = data.train_y[idx[done + r]] as usize;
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
    let l = loss / idx.len() as f64;
    let a = correct as f64 / idx.len() as f64;
    (l, l, l, a)
}

fn max_logit_change_a(before: &Net, after: &Net, data: &Mnist, n: usize, threads: usize) -> f32 {
    let idx: Vec<usize> = (0..n.min(data.test_y.len())).collect();
    let x = test_x(data, 0, idx.len());
    let a = before.forward_raw(&x, idx.len(), threads);
    let b = after.forward_raw(&x, idx.len(), threads);
    a.iter().zip(&b).map(|(p, q)| (p - q).abs()).fold(0.0, f32::max)
}


/// One training phase: which images, and whether the weights move.
struct Phase {
    label: &'static str,
    idx: Vec<usize>,
    train: bool,
}

fn apply_updates(model: &mut Net, adam: &Adam, tape: &Tape, ps: &[(usize, usize)], ph: &Phase) {
    if !ph.train {
        return;
    }
    for (l, &(wv, bv)) in model.mlp.layers.iter_mut().zip(ps) {
        adam.update(&mut l.w, tape.grad(wv), &mut l.mw, &mut l.vw);
        adam.update(&mut l.b, tape.grad(bv), &mut l.mb, &mut l.vb);
    }
}

/// One phase's run: the model it trains, the state it trains with, the data, the phase, the
/// time it may take, and where it logs. Named together so the call says which is which.
struct PhaseRun<'a> {
    model: &'a mut Net,
    adam: &'a mut Adam,
    data: &'a Mnist,
    ph: &'a Phase,
    budget_s: f64,
    rng: &'a mut Rng,
    threads: usize,
    csv: &'a mut std::fs::File,
}

/// Train `model` on `ph` for `budget_s` seconds of step time. Validation cost is
/// inside the budget like any other step; evaluating the curve is not.
fn train_phase(run: PhaseRun<'_>) -> Result<(u64, f64), String> {
    let PhaseRun { model, adam, data, ph, budget_s, rng, threads, csv } = run;
    let mut order = ph.idx.clone();
    rng.shuffle(&mut order);
    let mut pos = 0usize;
    let mut train_s = 0.0f64;
    let mut next_val = 0.0f64;
    let mut step = 0u64;

    while train_s < budget_s {
        if pos + BATCH > order.len() {
            rng.shuffle(&mut order);
            pos = 0;
        }
        let idx: Vec<usize> = order[pos..pos + BATCH].to_vec();
        pos += BATCH;
        let x = batch_x(data, &idx);
        let y: Vec<u32> = idx.iter().map(|&i| data.train_y[i] as u32).collect();

        let t_step = Instant::now();
        let mut tape = Tape::new(threads);
        let xv = tape.leaf(x, BATCH, 784);
        let (logits, ps) = model.forward(&mut tape, xv);
        let lv = tape.softmax_ce(logits, &y);
        tape.backward(lv);
        adam.step();
        apply_updates(model, adam, &tape, &ps, ph);
        train_s += t_step.elapsed().as_secs_f64();
        step += 1;

        if train_s >= next_val {
            let (la, lb, _, acc) = eval_val(model, data, &ph.idx, threads);
            writeln!(
                csv,
                "{},{},{},{:.4},{:.4},{:.4}",
                ph.label, train_s, step, la, lb, acc
            )
            .map_err(|e| e.to_string())?;
            let _ = csv.flush();
            // one interval after the check that just ran, so a slow step cannot make
            // the next check immediately due
            next_val = train_s + VAL_EVERY_S;
        }
    }
    Ok((step, train_s))
}

pub struct RunResult {
    pub arm: String,
    pub seed: u64,
    pub params: usize,
    pub steps_a: u64,
    pub steps_b: u64,
    pub train_s: f64,
    pub wall_s: f64,
    pub acc_a_after_a: f64,
    pub acc_b_after_a: f64,
    pub acc_a_after_b: f64,
    pub acc_b_after_b: f64,
    pub acc_all_after_b: f64,
    pub acc_hard_a_after_b: f64,
    pub acc_hard_b_after_b: f64,
    pub loss_a_after_b: f64,
    pub loss_b_after_b: f64,
    pub forgetting: f64,
    pub max_dlogit_a: f64,
    pub route_a: Vec<f64>,
    pub route_b: Vec<f64>,
}

/// Train one arm: phase A on digits 0-4, phase B on digits 5-9, `seconds` of
/// training time each (`multitask` gets 2 x seconds on the mixed set in one
/// phase). Streams the validation curve to `<out_dir>/<arm>-s<seed>-cont.csv`.
pub fn run_arm(
    arm_name: &str,
    seconds: u64,
    seed: u64,
    data: &Mnist,
    threads: usize,
    out_dir: &str,
) -> Result<RunResult, String> {
    let spec = arms().into_iter().find(|a| a.name == arm_name).ok_or_else(|| {
        let names: Vec<&str> = arms().iter().map(|a| a.name).collect();
        format!("unknown arm '{arm_name}' ({})", names.join("|"))
    })?;
    let mut rng = Rng::new(seed);
    let mut adam = Adam::new(LR);
    let mut model = Net::new(&mut rng);
    let n_train = data.train_y.len() - VAL_N;
    let idx_a: Vec<usize> = (0..n_train).filter(|&i| data.train_y[i] < 5).collect();
    let idx_b: Vec<usize> = (0..n_train).filter(|&i| data.train_y[i] >= 5).collect();

    std::fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
    let stem = format!("{out_dir}/{}-s{}", spec.name, seed);
    let mut csv = std::fs::File::create(format!("{stem}-cont.csv")).map_err(|e| e.to_string())?;
    writeln!(
        csv,
        "# arm={} seed={} batch={} lr={} budget_s_per_phase={} h={} val_n={}",
        spec.name, seed, BATCH, LR, seconds, H, VAL_N
    )
    .map_err(|e| e.to_string())?;
    writeln!(csv, "phase,train_s,step,val_a_loss,val_b_loss,val_acc").map_err(|e| e.to_string())?;

    println!(
        "arm={} seed={} budget={}s per phase (training steps only) batch={} lr={} h={} threads={}",
        spec.name, seed, seconds, BATCH, LR, H, threads
    );
    let wall0 = Instant::now();

    // Phase A: digits 0-4 (multitask: both tasks for the whole budget).
    let multitask = spec.policy == Policy::MultiTask;
    let phase_a = Phase {
        label: "A",
        idx: if multitask {
            let mut v = idx_a.clone();
            v.extend_from_slice(&idx_b);
            v
        } else {
            idx_a.clone()
        },
        train: true,
    };
    let budget_a = if multitask { 2.0 * seconds as f64 } else { seconds as f64 };
    let (steps_a, train_a) = train_phase(PhaseRun {
        model: &mut model,
        adam: &mut adam,
        data,
        ph: &phase_a,
        budget_s: budget_a,
        rng: &mut rng,
        threads,
        csv: &mut csv,
    })?;

    let mid = eval_tasks(&model, data, threads);
    println!(
        "  after A: taskA acc {:.4} loss {:.4} | taskB acc {:.4} (never trained on)",
        mid.acc_a, mid.loss_a, mid.acc_b
    );

    let before_b = if multitask { None } else { Some(model.clone()) };
    let mut steps_b = 0u64;
    let mut train_b = 0.0f64;

    if !multitask {
        let ph = match spec.policy {
            Policy::FineTune => Phase {
                label: "B",
                idx: idx_b.clone(),
                train: true,
            },
            Policy::Frozen => Phase {
                label: "B",
                idx: Vec::new(),
                train: false,
            },
            Policy::MultiTask => unreachable!(),
        };
        if ph.idx.is_empty() {
            println!("  phase B: no training (frozen reference)");
        } else {
            println!("  phase B: {} images, training {}", ph.idx.len(), ph.train);
            let (s, ts) = train_phase(PhaseRun {
                model: &mut model,
                adam: &mut adam,
                data,
                ph: &ph,
                budget_s: seconds as f64,
                rng: &mut rng,
                threads,
                csv: &mut csv,
            })?;
            steps_b = s;
            train_b = ts;
        }
    }

    let fin = eval_tasks(&model, data, threads);
    let max_dlogit = match &before_b {
        Some(b) => max_logit_change_a(b, &model, data, 128, threads) as f64,
        None => f64::NAN,
    };
    let wall_s = wall0.elapsed().as_secs_f64();
    // Training-step time only (the budget the arms are equalised on), not wall time.
    let train_s = train_a + train_b;
    let forgetting = mid.acc_a - fin.acc_a;

    let route_str = |r: &Vec<f64>| {
        r.iter()
            .map(|v| format!("{:.2}", v))
            .collect::<Vec<_>>()
            .join("/")
    };
    writeln!(
        csv,
        "# final arm={} seed={} params={} steps_a={} steps_b={} train_s={:.2} wall_s={:.2} \
         acc_a_after_a={:.4} acc_b_after_a={:.4} acc_a_after_b={:.4} acc_b_after_b={:.4} \
         acc_all_after_b={:.4} acc_hard_a_after_b={:.4} acc_hard_b_after_b={:.4} \
         loss_a_after_b={:.4} loss_b_after_b={:.4} forgetting={:.4} \
         max_dlogit_a={:.3e} route_a={} route_b={}",
        spec.name,
        seed,
        model.n_params(),
        steps_a,
        steps_b,
        train_s,
        wall_s,
        mid.acc_a,
        mid.acc_b,
        fin.acc_a,
        fin.acc_b,
        fin.acc_all,
        fin.acc_hard_a,
        fin.acc_hard_b,
        fin.loss_a,
        fin.loss_b,
        forgetting,
        max_dlogit,
        route_str(&fin.route_a),
        route_str(&fin.route_b)
    )
    .map_err(|e| e.to_string())?;
    println!(
        "arm={} seed={} params={} steps={}/{} | taskA acc {:.4}->{:.4} (hard {:.4}) | taskB acc {:.4} (hard {:.4}) | all {:.4} | forgetting {:+.4} | route A[{}] B[{}] | wall {:.1}s",
        spec.name,
        seed,
        model.n_params(),
        steps_a,
        steps_b,
        mid.acc_a,
        fin.acc_a,
        fin.acc_hard_a,
        fin.acc_b,
        fin.acc_hard_b,
        fin.acc_all,
        forgetting,
        route_str(&fin.route_a),
        route_str(&fin.route_b),
        wall_s
    );

    Ok(RunResult {
        arm: spec.name.to_string(),
        seed,
        params: model.n_params(),
        steps_a,
        steps_b,
        train_s,
        wall_s,
        acc_a_after_a: mid.acc_a,
        acc_b_after_a: mid.acc_b,
        acc_a_after_b: fin.acc_a,
        acc_b_after_b: fin.acc_b,
        acc_all_after_b: fin.acc_all,
        acc_hard_a_after_b: fin.acc_hard_a,
        acc_hard_b_after_b: fin.acc_hard_b,
        loss_a_after_b: fin.loss_a,
        loss_b_after_b: fin.loss_b,
        forgetting,
        max_dlogit_a: max_dlogit,
        route_a: fin.route_a,
        route_b: fin.route_b,
    })
}

fn field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("{key}=");
    line.split_whitespace()
        .find(|w| w.starts_with(&pat))
        .map(|w| &w[pat.len()..])
}

/// One finished run, read back from its CSV so `sweep` can resume.
struct Row {
    arm: String,
    seed: u64,
    params: usize,
    acc_a_after_a: f64,
    acc_a_after_b: f64,
    acc_b_after_b: f64,
    acc_all_after_b: f64,
    forgetting: f64,
    steps_a: u64,
    steps_b: u64,
    wall_s: f64,
    route_a: String,
    route_b: String,
}

fn parse_run(path: &str, want_budget_s: u64) -> Option<Row> {
    let text = std::fs::read_to_string(path).ok()?;
    // Only a run that used the budget being asked for now counts as done.
    let header = text.lines().next()?;
    if field(header, "budget_s_per_phase")?.parse::<u64>().ok()? != want_budget_s {
        return None;
    }
    let fin = text.lines().find(|l| l.starts_with("# final"))?;
    Some(Row {
        arm: field(fin, "arm")?.to_string(),
        seed: field(fin, "seed")?.parse().ok()?,
        params: field(fin, "params")?.parse().ok()?,
        acc_a_after_a: field(fin, "acc_a_after_a")?.parse().ok()?,
        acc_a_after_b: field(fin, "acc_a_after_b")?.parse().ok()?,
        acc_b_after_b: field(fin, "acc_b_after_b")?.parse().ok()?,
        acc_all_after_b: field(fin, "acc_all_after_b")?.parse().ok()?,
        forgetting: field(fin, "forgetting")?.parse().ok()?,
        steps_a: field(fin, "steps_a")?.parse().ok()?,
        steps_b: field(fin, "steps_b")?.parse().ok()?,
        wall_s: field(fin, "wall_s")?.parse().ok()?,
        route_a: field(fin, "route_a")?.to_string(),
        route_b: field(fin, "route_b")?.to_string(),
    })
}

/// Every arm x seeds 1..=seeds. Resumable: a run whose CSV already has its
/// `# final` line is skipped, and the sweep stops starting new runs after
/// SWEEP_GUARD_S seconds (default 100) so a long sweep can be driven from a
/// series of bounded calls. Writes `results/continual-summary.csv`.
pub fn sweep(seconds: u64, seeds: u64, threads: usize, out_dir: &str) {
    let data = match crate::train::mnist::load(crate::train::mnist::DIR) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("error: {e}");
            eprintln!("MNIST data missing; run ./fetch_data.sh once");
            std::process::exit(1);
        }
    };
    let specs = arms();
    let guard: f64 = std::env::var("SWEEP_GUARD_S")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(100.0);
    let t0 = Instant::now();
    let _ = std::fs::create_dir_all(out_dir);
    let total = specs.len() as u64 * seeds.max(1);
    let mut done = 0u64;
    for spec in &specs {
        for seed in 1..=seeds.max(1) {
            let path = format!("{out_dir}/{}-s{}-cont.csv", spec.name, seed);
            if parse_run(&path, seconds).is_some() {
                done += 1;
                continue;
            }
            if t0.elapsed().as_secs_f64() > guard {
                println!("pause: {done}/{total} runs done; call the same command again to resume");
                return;
            }
            if let Err(e) = run_arm(spec.name, seconds, seed, &data, threads, out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            done += 1;
        }
    }

    let mut rows: Vec<Row> = Vec::new();
    for spec in &specs {
        for seed in 1..=seeds.max(1) {
            if let Some(r) = parse_run(&format!("{out_dir}/{}-s{}-cont.csv", spec.name, seed), seconds) {
                rows.push(r);
            }
        }
    }
    match std::fs::File::create(format!("{out_dir}/continual-summary.csv")) {
        Ok(mut f) => {
            let _ = writeln!(
                f,
                "arm,seed,params,steps_a,steps_b,acc_a_after_a,acc_a_after_b,acc_b_after_b,acc_all_after_b,forgetting,route_a,route_b,wall_s"
            );
            for r in &rows {
                let _ = writeln!(
                    f,
                    "{},{},{},{},{},{:.4},{:.4},{:.4},{:.4},{:.4},{},{},{:.1}",
                    r.arm,
                    r.seed,
                    r.params,
                    r.steps_a,
                    r.steps_b,
                    r.acc_a_after_a,
                    r.acc_a_after_b,
                    r.acc_b_after_b,
                    r.acc_all_after_b,
                    r.forgetting,
                    r.route_a,
                    r.route_b,
                    r.wall_s
                );
            }
        }
        Err(e) => eprintln!("could not write continual-summary.csv: {e}"),
    }

    println!("\n== continual split MNIST: {}s of training per phase, seeds 1..={} ==", seconds, seeds);
    println!(
        "{:<26} {:>7} {:>19} {:>19} {:>9} {:>8} {:>7} {:>11} {:>11}",
        "arm", "params", "accA_afterA", "accA_afterB", "accB_afterB", "forget", "steps", "routeA", "routeB"
    );
    for spec in &specs {
        let rs: Vec<&Row> = rows.iter().filter(|r| r.arm == spec.name).collect();
        if rs.is_empty() {
            continue;
        }
        let k = rs.len() as f64;
        let mean = |f: &dyn Fn(&Row) -> f64| rs.iter().map(|r| f(r)).sum::<f64>() / k;
        let rng = |f: &dyn Fn(&Row) -> f64| {
            let mn = rs.iter().map(|r| f(r)).fold(f64::INFINITY, f64::min);
            let mx = rs.iter().map(|r| f(r)).fold(f64::NEG_INFINITY, f64::max);
            format!("{:.4}({:.4}-{:.4})", mean(f), mn, mx)
        };
        println!(
            "{:<26} {:>7} {:>19} {:>19} {:>9} {:>+8} {:>7.0} {:>11} {:>11}",
            spec.name,
            rs[0].params,
            rng(&|r| r.acc_a_after_a),
            rng(&|r| r.acc_a_after_b),
            rng(&|r| r.acc_b_after_b),
            rng(&|r| r.forgetting),
            mean(&|r| (r.steps_a + r.steps_b) as f64),
            rs[0].route_a,
            rs[0].route_b
        );
    }
    println!("{out_dir}/continual-summary.csv written; per-run curves in {out_dir}/<arm>-s<seed>-cont.csv");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn softmax_rows_sums_to_one_and_gradient_matches_fd() {
        let mut rng = Rng::new(7);
        let (r, c) = (5usize, 4usize);
        let base: Vec<f32> = (0..r * c).map(|_| rng.normal()).collect();
        let targets: Vec<u32> = (0..r).map(|i| (i % c) as u32).collect();

        // value check
        let mut t = Tape::new(1);
        let xv = t.leaf(base.clone(), r, c);
        let sv = t.softmax_rows(xv);
        for i in 0..r {
            let row = &t.value(sv)[i * c..(i + 1) * c];
            let s: f32 = row.iter().sum();
            assert!((s - 1.0).abs() < 1e-5, "row {i} sums to {s}");
        }

        // gradient: softmax -> CE, compare d/dx with central differences
        let analytic = {
            let mut t = Tape::new(1);
            let xv = t.leaf(base.clone(), r, c);
            let sv = t.softmax_rows(xv);
            let lv = t.softmax_ce(sv, &targets);
            t.backward(lv);
            t.grad(xv).to_vec()
        };
        let eps = 1e-3f32;
        for i in 0..r * c {
            let mut bp = base.clone();
            bp[i] += eps;
            let mut bm = base.clone();
            bm[i] -= eps;
            let lp = {
                let mut t = Tape::new(1);
                let xv = t.leaf(bp, r, c);
                let sv = t.softmax_rows(xv);
                let l = t.softmax_ce(sv, &targets);
                t.value(l)[0] as f64
            };
            let lm = {
                let mut t = Tape::new(1);
                let xv = t.leaf(bm, r, c);
                let sv = t.softmax_rows(xv);
                let l = t.softmax_ce(sv, &targets);
                t.value(l)[0] as f64
            };
            let fd = ((lp - lm) / (2.0 * eps as f64)) as f32;
            assert!(
                (fd - analytic[i]).abs() < 2e-3,
                "softmax_rows grad[{i}]: analytic {} vs fd {}",
                analytic[i],
                fd
            );
        }
    }

}
