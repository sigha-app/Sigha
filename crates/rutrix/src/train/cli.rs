//! The training CLI: `cargo run --release -- train <cmd>`.

use crate::gemm;
use crate::train::graph::Tape;
use crate::train::nn::Mlp;
use crate::train::optim::Adam;
use crate::train::lm as lm_model;
use crate::train::{cascade, continual, data, grow, mnist, rng::Rng, spawn};
use std::io::Write;

fn usage() {
    println!(
        "rutrix train - dependency-free Rust training engine + network-growth experiment

usage:
  cargo run --release -- train selfcheck        kernel + autograd + growth-preservation checks
  cargo run --release -- train probe            steps/s at hidden=64 and 512 (sizes the budget)
  cargo run --release -- train grow <arm> [secs] [seed]
                                                train one arm for <secs> of training time (default 90)
                                                arm = fixed-small | fixed-large | grow |
                                                      grow-plateau | grow-plateau-jump
                                                writes results/<arm>-s<seed>.csv and -final.bin
  cargo run --release -- train sweep [secs] [seeds]
                                                every arm x seeds 1..=seeds (default 90s, 3 seeds),
                                                writes results/summary.csv and prints the table
  cargo run --release -- train continual <arm> [secs] [seed]
                                                continual learning on split MNIST (digits 0-4, then
                                                5-9), <secs> of training per phase (default 20)
                                                arm = finetune | frozen | multitask
                                                writes results/<arm>-s<seed>-cont.csv
  cargo run --release -- train continual-sweep [secs] [seeds]
                                                every continual arm x seeds (default 20s, 3 seeds),
                                                resumable, writes results/continual-summary.csv
  cargo run --release -- train cascade [secs] [seed]
                                                cascade experiment: small net (h=64) answers when
                                                its max softmax >= threshold, grown large net
                                                (h=512) otherwise; sweeps the thresholds on the
                                                10k test set and writes results/cascade-s<seed>.csv
  cargo run --release -- train cascade-sweep [secs] [seeds]
                                                every seed (default 30s budget, 3 seeds),
                                                resumable, writes results/cascade-summary.csv
  cargo run --release -- train cascade-full [secs] [seed]
                                                full-budget cascade: the small net (h=64) and the
                                                large net (h=512) each train <secs> from scratch,
                                                then the same confidence grid routes between them
                                                (isolates router quality from the budget split)
                                                writes results/cascade-full-s<seed>.csv
  cargo run --release -- train cascade-full-sweep [secs] [seeds]
                                                every seed (default 30s per net, 3 seeds),
                                                resumable, writes results/cascade-full-summary.csv
  cargo run --release -- train spawn <arm> [secs] [seed]
                                                spawn-on-full: when the training loss stops
                                                falling the net spawns a child from itself and
                                                the child trains on the rest of the budget
                                                arm = spawn-replace | spawn-ensemble | spawn-ens4
                                                writes results/spawn/<arm>-s<seed>.csv
  cargo run --release -- train spawn-sweep [secs] [seeds]
                                                the spawn arms plus the growth arms re-run on this
                                                machine at the same budget (default 45s, 3 seeds),
                                                resumable, writes results/spawn/spawn-summary.csv
  cargo run --release -- train lm <corpus> [steps]
                                                a byte-level language model (256-byte vocabulary,
                                                d=128, 4 heads, ctx=128, 2 blocks), <steps> of
                                                training (default 200, or TOTAL when
                                                SCHEDULE=cosine names one); prints val loss, tokens/s,
                                                peak RSS and saves the checkpoint to $SAVE
                                                (default results/rutrix.bin). RESUME=<path> continues
                                                from a saved checkpoint, optimizer state and step
                                                count included, so a long run is one curve; a
                                                resumed run must give the step it ends at.
                                                VAL_ALT=1 also evaluates the same weights on a
                                                second slice of the held-out part, so a step's
                                                move can be read against the slice-to-slice
                                                spread. The corpus is a plain text file and is
                                                not in the tree: data/corpus.txt
  cargo run --release -- train lm-gen <checkpoint> <prompt> <tokens> [temperature]
                                                samples <tokens> bytes from a saved checkpoint after
                                                <prompt> (a file, cut to its last ctx bytes), greedy at
                                                temperature 0 (default) and otherwise from the
                                                tempered distribution; writes $GEN_OUT
                                                (default results/generated.txt)
  cargo run --release -- train lm-eval <checkpoint> <file> [windows]
                                                the loss of a saved checkpoint on one text file,
                                                sampled as <windows> windows spread over it
                                                (default 32, BATCH rows each), so a validation
                                                number can be attributed to the book it came from
  D=n HEADS=n CTX=n BLOCKS=n cargo run ...      the model: width, heads, window, blocks
                                                (defaults 128, 4, 128, 2; a value of 0 is
                                                refused, because a shape of zero is not a
                                                smaller model - it is a run nobody meant)
  SCHEDULE=cosine WARMUP=n TOTAL=n cargo run ... a learning-rate schedule, off by default.
                                                `constant` (the default) never moves the
                                                rate; `cosine` ramps it up over WARMUP steps
                                                (default 0) and decays it to zero at TOTAL
                                                (default: the step count; a run that gives no
                                                step count ends at TOTAL). Any other value is
                                                refused. WARMUP >= TOTAL means the ramp is the
                                                whole run; TOTAL below the step count means the
                                                rate is zero for the rest of it; TOTAL=0 is
                                                refused. WARMUP and TOTAL are ignored without
                                                SCHEDULE=cosine, and the run says so
  BATCH=n cargo run ...                         rows per window in `train lm` and `train lm-eval`
                                                (default 32; a value below 1 is read as 1,
                                                because a window of zero rows is a NaN loss).
                                                A BATCH and CTX whose window does not fit in
                                                the training split is refused before the run
  VAL_BATCHES=n cargo run ...                   the validation set: the number of windows the
                                                `train lm` mean is taken over (default 128; a
                                                value below 1 is read as 1). The windows are
                                                placed by a stride that depends on the count, so
                                                a different count is a different set and its
                                                number is not comparable with the default one.
                                                A count the held-out part cannot hold as disjoint
                                                windows is refused
  THREADS=n cargo run ...                       matmul threads (default 1 here; the bench uses 2)
  RUTRIX_RESULTS=<dir> cargo run ...            write CSVs somewhere other than results/

growth policies:
  grow                doubles at 25/50/75% of the budget (milestone 1 schedule)
  grow-plateau        doubles when held-out validation loss stops improving for 2s
  grow-plateau-jump   the same trigger, but jumps 64 -> 512 in one event
  (validation = the last 2000 training images, never trained on; final numbers
   are on the 10k test set; the budget counts training-step time only)

spawn-on-full trigger: the training loss only (mean batch loss over 0.5s of training
time, plateau patience 2s, min_delta 1e-4). Validation loss is logged, never used.

continual arms (phase A = digits 0-4, phase B = digits 5-9, equal budget each):
  finetune                   keep training every weight on B (forgetting baseline)
  frozen                     no phase-B training (zero-forgetting reference)
  multitask                  one network on both tasks for the whole budget (upper bound)

data: run ./fetch_data.sh once (downloads MNIST into data/mnist/)."
    );
}

fn selfcheck(threads: usize) {
    let mut ok = true;

    // 1. GEMM vs f64 reference
    let mut rng = Rng::new(42);
    let (m, k, n) = (37, 131, 100);
    let a: Vec<f32> = (0..m * k).map(|_| rng.normal()).collect();
    let b: Vec<f32> = (0..k * n).map(|_| rng.normal()).collect();
    let r = gemm::reference_f64(&a, &b, m, k, n);
    let mut c = vec![0.0; m * n];
    if gemm::avx2_available() {
        gemm::sgemm_blocked_avx2(&a, &b, &mut c, m, k, n, threads);
    } else {
        gemm::sgemm_blocked_scalar(&a, &b, &mut c, m, k, n, threads);
    }
    let err = gemm::max_rel_err(&c, &r);
    let pass = err < 1e-4;
    ok &= pass;
    println!("gemm 37x131x100 vs f64: rel.err {:.2e} ... {}", err, if pass { "ok" } else { "FAIL" });

    // 2. Growth preservation, noiseless (must be exact) and with the noise
    //    used by the experiment (measured, must be small).
    let mut rng = Rng::new(3);
    let mut mlp = Mlp::new(&mut rng, &[5, 8, 3]);
    let x: Vec<f32> = (0..32 * 5).map(|_| rng.normal()).collect();
    let before = mlp.forward_raw(&x, 32, threads);
    mlp.widen_hidden(0, &mut rng, 0.0);
    let after = mlp.forward_raw(&x, 32, threads);
    let d0 = before.iter().zip(&after).map(|(u, v)| (u - v).abs()).fold(0.0f32, f32::max);
    let pass = d0 < 1e-4;
    ok &= pass;
    println!(
        "widen 8->16, noise=0: max|dlogit| {:.2e} ... {}",
        d0,
        if pass { "ok (exact)" } else { "FAIL" }
    );

    let mut rng = Rng::new(4);
    let mut mlp = Mlp::new(&mut rng, &[5, 8, 3]);
    let x: Vec<f32> = (0..32 * 5).map(|_| rng.normal()).collect();
    let before = mlp.forward_raw(&x, 32, threads);
    mlp.widen_hidden(0, &mut rng, grow::GROW_NOISE);
    let after = mlp.forward_raw(&x, 32, threads);
    let d1 = before.iter().zip(&after).map(|(u, v)| (u - v).abs()).fold(0.0f32, f32::max);
    let pass = d1 < 0.1;
    ok &= pass;
    println!(
        "widen 8->16, noise={}: max|dlogit| {:.2e} ... {}",
        grow::GROW_NOISE,
        d1,
        if pass { "ok (small)" } else { "FAIL" }
    );

    // 3. Plateau detector on a synthetic curve: improving, then flat.
    let mut p = grow::Plateau::new(2.0, 1e-4);
    let mut fired_at = None;
    for i in 0..=80 {
        let t = i as f64 * 0.1;
        // drops until t=3.0, then flat
        let val = if t <= 3.0 { 2.0 - 0.3 * t } else { 1.1 };
        if p.observe(t, val) {
            fired_at = Some(t);
            break;
        }
    }
    let pass = matches!(fired_at, Some(t) if (4.9..=5.3).contains(&t));
    ok &= pass;
    println!(
        "plateau detector (flat after 3.0s, patience 2s): fired at {:?} ... {}",
        fired_at,
        if pass { "ok" } else { "FAIL" }
    );

    // 4. MNIST mini-train if data is present: loss must drop.
    match mnist::load(mnist::DIR) {
        Ok(data) => {
            let mut rng = Rng::new(11);
            let mut model = Mlp::new(&mut rng, &[784, 32, 10]);
            let mut adam = Adam::new(grow::LR);
            let mut first = 0.0f64;
            let mut last = 0.0f64;
            for step in 0..40 {
                let mut x = vec![0.0; grow::BATCH * 784];
                let mut y = vec![0u32; grow::BATCH];
                for r in 0..grow::BATCH {
                    let i = step * grow::BATCH + r;
                    for p in 0..784 {
                        x[r * 784 + p] = data.train_x[i * 784 + p] as f32 / 255.0;
                    }
                    y[r] = data.train_y[i] as u32;
                }
                let mut tape = Tape::new(threads);
                let mut ps = Vec::new();
                let xv = tape.leaf(x, grow::BATCH, 784);
                let logits = model.forward(&mut tape, xv, &mut ps);
                let lv = tape.softmax_ce(logits, &y);
                let loss = tape.value(lv)[0] as f64;
                if step == 0 {
                    first = loss;
                }
                last = loss;
                tape.backward(lv);
                adam.step();
                for (l, &(wv, bv)) in model.layers.iter_mut().zip(&ps) {
                    adam.update(&mut l.w, tape.grad(wv), &mut l.mw, &mut l.vw);
                    adam.update(&mut l.b, tape.grad(bv), &mut l.mb, &mut l.vb);
                }
            }
            let pass = last < first * 0.9;
            ok &= pass;
            println!(
                "mnist mini-train (40 steps): loss {:.4} -> {:.4} ... {}",
                first,
                last,
                if pass { "ok" } else { "FAIL" }
            );
        }
        Err(_) => println!("mnist mini-train: skipped (no data; run ./fetch_data.sh)"),
    }

    println!("{}", if ok { "all checks passed" } else { "SOME CHECKS FAILED" });
    if !ok {
        std::process::exit(1);
    }
}

fn load_mnist() -> mnist::Mnist {
    mnist::load(mnist::DIR).unwrap_or_else(|e| {
        eprintln!("error: {e}");
        eprintln!("MNIST data missing in {}; run ./fetch_data.sh once", mnist::DIR);
        std::process::exit(1);
    })
}

/// One numeric argument: the default when absent, an error when present and
/// unparsable. `unwrap_or(default)` used to hide a typo, so `sweep 90 3` followed
/// by `sweep abc 3` silently reused the 90 s data under a different label.
fn num_arg(args: &[String], at: usize, default: u64, name: &str) -> u64 {
    match args.get(at) {
        None => default,
        Some(raw) => match raw.parse::<u64>() {
            Ok(v) if v > 0 => v,
            Ok(_) => {
                eprintln!("error: {name} must be at least 1 (got {raw:?})");
                std::process::exit(2);
            }
            Err(_) => {
                eprintln!("error: {name} must be a whole number (got {raw:?})");
                std::process::exit(2);
            }
        },
    }
}

/// One finished run, as read back from its CSV. Parsing the CSV (instead of
/// holding results in memory) is what lets `sweep` resume across calls.
struct Row {
    arm: String,
    seed: u64,
    steps: u64,
    hidden: usize,
    params: usize,
    loss: f64,
    acc: f64,
    train_s: f64,
    wall_s: f64,
    growths: usize,
    first_growth_s: Option<f64>,
}

fn field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("{key}=");
    line.split_whitespace()
        .find(|w| w.starts_with(&pat))
        .map(|w| &w[pat.len()..])
}

fn parse_run(path: &str, want_budget_s: u64) -> Option<Row> {
    let text = std::fs::read_to_string(path).ok()?;
    // A run counts as done only if it ran the budget being asked for now. Without
    // this, `sweep 90 3` then `sweep 20 3` reported 90 s of training under a 20 s
    // label and never re-ran anything.
    let header = text.lines().next()?;
    if field(header, "budget_s")?.parse::<u64>().ok()? != want_budget_s {
        return None;
    }
    let final_line = text.lines().find(|l| l.starts_with("# final"))?;
    let first_growth_s = text
        .lines()
        .find(|l| l.starts_with("# growth t="))
        .and_then(|l| field(l, "t"))
        .and_then(|v| v.trim_end_matches('s').parse::<f64>().ok());
    Some(Row {
        arm: field(&text, "arm")?.to_string(),
        seed: field(&text, "seed")?.parse().ok()?,
        steps: field(final_line, "steps")?.parse().ok()?,
        hidden: field(final_line, "hidden")?.parse().ok()?,
        params: field(final_line, "params")?.parse().ok()?,
        loss: field(final_line, "test10k_loss")?.parse().ok()?,
        acc: field(final_line, "test10k_acc")?.parse().ok()?,
        train_s: field(final_line, "train_s")?.parse().ok()?,
        wall_s: field(final_line, "wall_s")?.parse().ok()?,
        growths: field(final_line, "growths")?.parse().ok()?,
        first_growth_s,
    })
}

/// Every arm x seeds 1..=seeds, one budget each. Resumable: a run whose CSV
/// already has its `# final` line is skipped, and the sweep stops starting new
/// runs after SWEEP_GUARD_S seconds (default 100) so a long sweep can be driven
/// from a series of bounded calls. When every run is done it writes
/// results/summary.csv and prints the comparison table.
fn sweep(seconds: u64, seeds: u64, threads: usize) {
    let data = load_mnist();
    let specs = grow::arms();
    let guard: f64 = std::env::var("SWEEP_GUARD_S")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(100.0);
    let t0 = std::time::Instant::now();
    let _ = std::fs::create_dir_all("results");

    let total = specs.len() as u64 * seeds.max(1);
    let mut done = 0u64;
    for spec in &specs {
        for seed in 1..=seeds.max(1) {
            let path = format!("results/{}-s{}.csv", spec.name, seed);
            if parse_run(&path, seconds).is_some() {
                done += 1;
                continue;
            }
            if t0.elapsed().as_secs_f64() > guard {
                println!(
                    "pause: {done}/{total} runs done; call the same command again to resume"
                );
                return;
            }
            if let Err(e) = grow::run_arm(spec.name, seconds, seed, &data, threads, "results", false) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            done += 1;
        }
    }

    let mut rows: Vec<Row> = Vec::new();
    for spec in &specs {
        for seed in 1..=seeds.max(1) {
            if let Some(r) = parse_run(&format!("results/{}-s{}.csv", spec.name, seed), seconds) {
                rows.push(r);
            }
        }
    }
    match std::fs::File::create("results/summary.csv") {
        Ok(mut f) => {
            let _ = writeln!(
                f,
                "arm,seed,steps,hidden_final,params,test10k_loss,test10k_acc,train_s,wall_s,growths,first_growth_s"
            );
            for r in &rows {
                let _ = writeln!(
                    f,
                    "{},{},{},{},{},{:.4},{:.4},{:.2},{:.2},{},{}",
                    r.arm,
                    r.seed,
                    r.steps,
                    r.hidden,
                    r.params,
                    r.loss,
                    r.acc,
                    r.train_s,
                    r.wall_s,
                    r.growths,
                    r.first_growth_s.map(|v| format!("{v:.2}")).unwrap_or_default()
                );
            }
        }
        Err(e) => eprintln!("could not write results/summary.csv: {e}"),
    }

    println!("\n== sweep: {}s of training time per run, seeds 1..={} ==", seconds, seeds);
    println!(
        "{:<18} {:>7} {:>9} {:>9} {:>9} {:>9} {:>8} {:>6} {:>7}",
        "arm", "params", "acc_mean", "acc_min", "acc_max", "loss_mean", "steps", "growth", "wall_s"
    );
    for spec in &specs {
        let rs: Vec<&Row> = rows.iter().filter(|r| r.arm == spec.name).collect();
        if rs.is_empty() {
            continue;
        }
        let k = rs.len() as f64;
        let acc_mean = rs.iter().map(|r| r.acc).sum::<f64>() / k;
        let acc_min = rs.iter().map(|r| r.acc).fold(f64::INFINITY, f64::min);
        let acc_max = rs.iter().map(|r| r.acc).fold(f64::NEG_INFINITY, f64::max);
        let loss_mean = rs.iter().map(|r| r.loss).sum::<f64>() / k;
        let steps = rs.iter().map(|r| r.steps as f64).sum::<f64>() / k;
        let wall = rs.iter().map(|r| r.wall_s).sum::<f64>() / k;
        let growth = rs.iter().map(|r| r.growths as f64).sum::<f64>() / k;
        println!(
            "{:<18} {:>7} {:>9.4} {:>9.4} {:>9.4} {:>9.4} {:>8.0} {:>6.1} {:>7.1}",
            spec.name,
            rs[0].params,
            acc_mean,
            acc_min,
            acc_max,
            loss_mean,
            steps,
            growth,
            wall
        );
    }
    println!("results/summary.csv written; per-run curves in results/<arm>-s<seed>.csv");
}

/// Entry point for `cargo run --release -- train <args...>`.
pub fn run(args: &[String]) {
    let threads: usize = std::env::var("THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    // Where runs write their CSVs. RUTRIX_RESULTS=<dir> re-runs an experiment
    // into its own folder without touching the CSVs already in results/.
    let out: String = std::env::var("RUTRIX_RESULTS").unwrap_or_else(|_| "results".to_string());
    let spawn_out = format!("{out}/spawn");
    match args.first().map(String::as_str) {
        Some("selfcheck") => selfcheck(threads),
        Some("lm") => lm(&args[1..], threads, &out),
        Some("lm-gen") => lm_gen(&args[1..]),
        Some("passk") => passk(&args[1..]),
        Some("tokenize") => tokenize(&args[1..]),
        Some("bpemerge") => bpemerge(&args[1..]),
        Some("lm-eval") => lm_eval(&args[1..]),
        Some("probe") => grow::probe(threads),
        Some("grow") => {
            let arm = args.get(1).map(String::as_str).unwrap_or("grow");
            let seconds = num_arg(args, 2, 90, "secs");
            let seed = num_arg(args, 3, 1, "seed");
            let data = load_mnist();
            if let Err(e) = grow::run_arm(arm, seconds, seed, &data, threads, &out, true) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        Some("continual") => {
            let arm = args.get(1).map(String::as_str).unwrap_or("finetune");
            let seconds = num_arg(args, 2, 20, "secs");
            let seed = num_arg(args, 3, 1, "seed");
            let data = load_mnist();
            if let Err(e) = continual::run_arm(arm, seconds, seed, &data, threads, &out) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        Some("continual-sweep") => {
            let seconds = num_arg(args, 1, 20, "secs");
            let seeds = num_arg(args, 2, 3, "seeds");
            continual::sweep(seconds, seeds, threads, &out);
        }
        Some("cascade") => {
            let seconds = num_arg(args, 1, 30, "secs");
            let seed = num_arg(args, 2, 1, "seed");
            let data = load_mnist();
            if let Err(e) = cascade::run_seed(seconds, seed, &data, threads, &out) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        Some("cascade-sweep") => {
            let seconds = num_arg(args, 1, 30, "secs");
            let seeds = num_arg(args, 2, 3, "seeds");
            cascade::sweep(seconds, seeds, threads, &out);
        }
        Some("cascade-full") => {
            let seconds = num_arg(args, 1, 30, "secs");
            let seed = num_arg(args, 2, 1, "seed");
            let data = load_mnist();
            if let Err(e) = cascade::run_seed_full(seconds, seed, &data, threads, &out) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        Some("cascade-full-sweep") => {
            let seconds = num_arg(args, 1, 30, "secs");
            let seeds = num_arg(args, 2, 3, "seeds");
            cascade::sweep_full(seconds, seeds, threads, &out);
        }
        Some("spawn") => {
            let arm = args.get(1).map(String::as_str).unwrap_or("spawn-replace");
            let seconds = num_arg(args, 2, 45, "secs");
            let seed = num_arg(args, 3, 1, "seed");
            let data = load_mnist();
            if let Err(e) = spawn::run_arm(arm, seconds, seed, &data, threads, &spawn_out) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        Some("spawn-sweep") => {
            let seconds = num_arg(args, 1, 45, "secs");
            let seeds = num_arg(args, 2, 3, "seeds");
            spawn::sweep(seconds, seeds, threads, &spawn_out);
        }
        Some("sweep") => {
            let seconds = num_arg(args, 1, 90, "secs");
            let seeds = num_arg(args, 2, 3, "seeds");
            sweep(seconds, seeds, threads);
        }
        _ => usage(),
    }
}

/// A model shape read from the environment, refused when it is zero.
///
/// Zero is not a small model. `D=0` is a row of no columns and dies inside the tape with a
/// message about an embedding table; `BLOCKS=0` is a model with nothing in it that trains,
/// prints a loss and writes a checkpoint with `heads = 0` in it, which `lm-eval` then reads
/// and scores; `CTX=0` is a window of no tokens and dies with a message about a softmax
/// batch. None of those is the configuration anybody meant, and a floor would hide it - the
/// run stops and names the variable and its value.
fn env_shape(name: &str, default: usize) -> usize {
    let value = std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default);
    if value == 0 {
        eprintln!("error: {name}=0 is not a model shape; set {name} to a positive number");
        std::process::exit(1);
    }
    value
}

/// A count read from the environment, floored at one.
///
/// A divisor of zero is not a small run. `BATCH=0` makes a window one row and the mean
/// inside `eval` a `0.0 / 0.0`, which prints as NaN and reads like a loss; `VAL_BATCHES=0`
/// makes the validation mean a division by an empty vector. The value is floored, and the
/// floor says so on stderr: a value that moved in silence is a value the user still
/// thinks is theirs.
fn env_count(name: &str, default: usize) -> usize {
    match std::env::var(name).ok().and_then(|v| v.parse::<usize>().ok()) {
        Some(0) => {
            eprintln!("{name}=0 divides by zero; reading it as 1");
            1
        }
        Some(v) => v,
        None => default,
    }
}

/// Peak resident memory of this process, in MiB, from `/proc/self/status`.
fn peak_rss_mib() -> f64 {
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                let kb: f64 = rest.split_whitespace().next().and_then(|v| v.parse().ok()).unwrap_or(0.0);
                return kb / 1024.0;
            }
        }
    }
    0.0
}

/// `train lm <corpus> [steps]`: a byte-level language model, trained and measured.
///
/// The numbers it prints are the deliverable: the validation loss, the tokens a second
/// the step actually consumed, and the peak resident memory of the process. The corpus
/// is a plain text file and the vocabulary is 256 bytes, so a run is reproducible from
/// the file and the seed alone.
/// The order the batches are drawn in: a seeded shuffle of the start positions, built once
/// and indexed by the step. `Rng::f32` returns [0,1), so `as usize` of it is always zero and
/// a hand-rolled Fisher-Yates written that way is a rotation by one, not a shuffle - the
/// stream walked the corpus in order and the seed decided nothing. This is a function and
/// not a block inside `lm` so the test can call the thing the run calls.
fn batch_order(n: usize, seed: u64) -> Vec<usize> {
    let mut order: Vec<usize> = (0..n).collect();
    let mut shuffle = Rng::new(seed ^ 0x9E37_79B9_7F4A_7C15);
    shuffle.shuffle(&mut order);
    order
}

pub fn lm(args: &[String], threads: usize, out: &str) {
    let corpus_path = args
        .first()
        .cloned()
        .unwrap_or_else(|| "data/corpus.txt".to_string());
    let steps_arg = args.get(1);
    let steps: usize = steps_arg.and_then(|v| v.parse().ok()).unwrap_or(200);
    let d = env_shape("D", 128);
    let heads = env_shape("HEADS", 4);
    let ctx = env_shape("CTX", 128);
    let batch = env_count("BATCH", 32);
    let blocks = env_shape("BLOCKS", 2);
    let lr: f32 = std::env::var("LR").ok().and_then(|v| v.parse().ok()).unwrap_or(3e-4);
    let seed: u64 = std::env::var("SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
    let eval_every: usize = std::env::var("EVAL_EVERY").ok().and_then(|v| v.parse().ok()).unwrap_or(50);
    // The validation set is PINNED at 128 windows: the windows are placed by a stride that
    // depends on the count, so 4 windows and 128 windows read different places in the corpus
    // and their numbers were never comparable with each other. 128 always reads the same 128
    // places, which is what makes one number comparable with another; `VAL_BATCHES` is for a
    // deliberate experiment with a different set, and a number measured with it belongs to
    // that set and not to this one.
    let val_batches = env_count("VAL_BATCHES", 128);

    // The schedule is opt-in: SCHEDULE=cosine decays the rate to zero over TOTAL steps
    // after WARMUP steps of linear ramp. The default is the constant rate every earlier
    // number was measured with, so nothing already measured changes meaning.
    // What each value of the three variables means, including the shapes nobody meant:
    //
    //   SCHEDULE unset or `constant`  the rate never moves. Every number measured before
    //                                 this patch was measured here.
    //   SCHEDULE anything else        refused, because a schedule nobody named is the
    //                                 constant one wearing its name.
    //   WARMUP=0                      no ramp: the cosine starts at the full rate.
    //   WARMUP >= TOTAL               the ramp is the whole run and the rate never decays;
    //                                 at step `s` it is `lr * (s + 1) / WARMUP`, so a warmup
    //                                 longer than the run reaches a fraction of `lr` and stops.
    //   TOTAL < steps                 the rate reaches zero at TOTAL and stays there: the rest
    //                                 of the run trains at 0 and the loss stops moving.
    //   TOTAL=0                       refused. The first step would train at the full rate and
    //                                 every step after it at zero, which is a run nobody meant.
    //   WARMUP/TOTAL without cosine   ignored, and the run says so: they schedule a rate that
    //                                 is not being scheduled.
    let schedule = std::env::var("SCHEDULE").unwrap_or_else(|_| "constant".to_string());
    if schedule != "constant" && schedule != "cosine" {
        eprintln!("error: SCHEDULE={schedule} is not a schedule; the two are `constant` (the default) and `cosine`");
        std::process::exit(1);
    }
    let warmup: usize = std::env::var("WARMUP").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    let total: usize = std::env::var("TOTAL").ok().and_then(|v| v.parse().ok()).unwrap_or(steps.max(1));
    if schedule == "cosine" && total == 0 {
        eprintln!("error: TOTAL=0 is not a schedule length; the first step would train at the full rate and every step after it at zero. Set TOTAL to the step the decay reaches zero at");
        std::process::exit(1);
    }
    if schedule != "cosine" && (std::env::var("WARMUP").is_ok() || std::env::var("TOTAL").is_ok()) {
        eprintln!("note: WARMUP and TOTAL only apply to SCHEDULE=cosine; the rate is constant");
    }
    // The run ends where the schedule ends. `TOTAL` is the length the cosine decays over,
    // so a run that names it and no step count runs to it: `SCHEDULE=cosine TOTAL=1000`
    // with no step count used to stop at the default 200, so the last 800 steps trained at
    // a rate of zero, the loss stopped moving, and the checkpoint was saved as a 200-step
    // run of a schedule that was never given its length. A step count given on the command
    // line still wins, and then a TOTAL below it keeps the documented meaning: the rate
    // reaches zero at TOTAL and the rest of the run trains at zero.
    let steps = if schedule == "cosine" && steps_arg.is_none() { total } else { steps };

    // The rule this function follows, and every command that reads a file should: read and
    // check every setting first, then open the file. A configuration that cannot work has to
    // be said in the first second and not after 54 MB has been read and split - the corpus
    // was opened before `SCHEDULE` was even read until 21 December.
    let ids = std::env::var("IDS").map(|v| v == "1").unwrap_or(false);
    let vocab_env: usize = std::env::var("VOCAB").ok().and_then(|v| v.parse().ok()).unwrap_or(512);
    let corpus = match if ids {
        data::Corpus::load_ids(&corpus_path, 5, vocab_env)
    } else {
        data::Corpus::load(&corpus_path, 5)
    } {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: cannot read {corpus_path}: {e}");
            std::process::exit(1);
        }
    };
    let base_lr = lr;
    let rate = |step: usize| -> f32 {
        if schedule == "cosine" {
            if step < warmup {
                base_lr * (step + 1) as f32 / warmup as f32
            } else {
                let t = (step - warmup) as f32 / (total.saturating_sub(warmup).max(1)) as f32;
                base_lr * 0.5 * (1.0 + (std::f32::consts::PI * t.min(1.0)).cos())
            }
        } else {
            base_lr
        }
    };
    let mut rng = Rng::new(seed);
    // A resumed run continues the same trajectory: weights, Adam's moments and both
    // step counts come back from the checkpoint, so the curve across several runs is
    // one curve and not three restarts stitched together.
    let resume = std::env::var("RESUME").ok();
    if resume.is_some() && attn_raw_from_env() {
        eprintln!(
            "error: the checkpoint does not record the attention form; ATTN=raw cannot be applied to a resumed model"
        );
        std::process::exit(1);
    }
    let rope_flag = rope_from_env();
    let (mut model, mut state, mut step, mut adam) = match &resume {
        Some(path) => match lm_model::Lm::load_full(path, rope_flag) {
            Ok((model, state, step, adam_t)) => {
                let mut adam = Adam::new(lr);
                adam.set_t(adam_t);
                println!("resumed {path} at step {step}");
                (model, state, step, adam)
            }
            Err(e) => {
                eprintln!("error: cannot resume {path}: {e}");
                std::process::exit(1);
            }
        },
        None => {
            let rope = rope_from_env();
            let mut model =
                lm_model::Lm::with_position(&mut rng, corpus.vocab(), d, heads, ctx, blocks, rope);
            if attn_raw_from_env() {
                for b in model.blocks.iter_mut() {
                    b.attn.normalize = false;
                }
            }
            let state: Vec<(Vec<f32>, Vec<f32>)> = model
                .params_mut()
                .iter()
                .map(|p| (vec![0.0; p.len()], vec![0.0; p.len()]))
                .collect();
            (model, state, 0usize, Adam::new(lr))
        }
    };

    // A resumed run has to say where it ends: the step count defaults to 200, and a
    // checkpoint at or past 200 resumed with no step count runs no steps at all, prints
    // `done: steps=200 (ran 0)`, exits 0 and saves the checkpoint back. A run that did
    // nothing is not a run that succeeded, and the number it needs is the checkpoint's own.
    if resume.is_some() && steps_arg.is_none() {
        eprintln!(
            "error: a resumed run needs the step it ends at, as the second argument (this checkpoint is at step {step}); without it the run's length is the default and the run can end where it started"
        );
        std::process::exit(1);
    }

    let rows = batch * ctx;
    // A step draws a window of `rows` bytes and the byte that follows each of them, and it
    // places that window inside the training split: a BATCH and CTX whose window does not
    // fit there cannot produce one batch. The placement was a subtraction that wrapped - a
    // panic in a debug build ("attempt to subtract with overflow"), and in a release build
    // a start past the end of the split, a batch of `None`, a `break` out of the loop, and a
    // run that trained nothing, printed `done`, and saved a checkpoint. The validation check
    // below is not this check: that one says whether the held-out part can hold the
    // validation set, and this says whether the training part can hold one step.
    if corpus.train_len() < rows + 2 {
        eprintln!(
            "error: one step reads BATCH*CTX = {rows} bytes of the training split plus the byte each window predicts, and the split has {}; lower BATCH or CTX, or use a longer corpus",
            corpus.train_len()
        );
        std::process::exit(1);
    }
    // The validation set is `val_batches` windows spread over the held-out part, not
    // the same window repeated: a mean over one window is a mean over 160 bytes.
    // A set is only a set if its windows are disjoint: the stride places them, so a count
    // whose stride falls below one window reads the same bytes twice and the number is not
    // the one the count claims. The split has to hold `count` windows and the span they end
    // on, or the run says which of the two numbers is too small.
    let span = batch + ctx + 1;
    if corpus.val_len() < val_batches * span + span {
        eprintln!(
            "error: VAL_BATCHES={val_batches} disjoint windows of {span} bytes need {} bytes of held-out text and the split has {}; lower VAL_BATCHES or use a longer corpus",
            val_batches * span + span,
            corpus.val_len()
        );
        std::process::exit(1);
    }
    let val = corpus.val_windows(batch, ctx, val_batches, 0);
    let mixed = corpus.mixed_windows(batch, ctx, val_batches);
    // The same question asked of the training part. `loss` in the eval line is one batch, and
    // a mean of the last few batches belongs to one invocation and resets on every resume;
    // neither can say whether the run is learning. This is a fixed set of windows from the
    // training region, evaluated the way the validation set is, so its number is the model's
    // and not the call's. It reads the model and nothing else: the checkpoint after 40 steps
    // is byte-identical with and without the eval running, which is the test that says this
    // is logging and not a change to the training path.
    let probe: Vec<(Vec<u32>, Vec<u32>)> = {
        let span = batch + ctx + 1;
        let usable = corpus.train_len().saturating_sub(span);
        let stride = (usable / val_batches.max(1)).max(1);
        (0..val_batches)
            .filter_map(|k| corpus.batch(k * stride, batch, ctx))
            .collect()
    };
    let probe_loss = |model: &lm_model::Lm| -> f64 {
        if probe.is_empty() {
            return f64::NAN;
        }
        probe.iter().map(|(x, y)| model.eval(x, y, batch, threads)).sum::<f64>() / probe.len() as f64
    };
    // A second validation slice, taken from a different offset in the held-out part:
    // two numbers on the same weights say how much of a step-to-step move is the
    // batch and how much is the model.
    let alt: Option<Vec<(Vec<u32>, Vec<u32>)>> = if std::env::var("VAL_ALT").is_ok() {
        // The same number of windows, starting half way through the held-out part: two
        // means over disjoint text, on the same weights. The second half has to hold the
        // set on its own, or the slice is a set that overlaps itself and the number is not
        // the one the count claims.
        let half = corpus.val_len() / 2;
        if corpus.val_len() < half + val_batches * span + span {
            eprintln!(
                "error: VAL_ALT=1 needs {val_batches} disjoint windows of {span} bytes in the second half of the split, which has {}; lower VAL_BATCHES or use a longer corpus",
                corpus.val_len() - half
            );
            std::process::exit(1);
        }
        Some(corpus.val_windows(batch, ctx, val_batches, half))
    } else {
        None
    };
    let val_loss = |model: &lm_model::Lm| -> f64 {
        let sum: f64 = val.iter().map(|(x, y)| model.eval(x, y, batch, threads)).sum();
        sum / val.len() as f64
    };
    let mixed_loss = |model: &lm_model::Lm| -> f64 {
        let sum: f64 = mixed.iter().map(|(x, y)| model.eval(x, y, batch, threads)).sum();
        sum / mixed.len() as f64
    };

    println!(
        "rutrix: corpus={corpus_path} bytes={} train={} val={} vocab={} d={d} heads={heads} ctx={ctx} blocks={blocks} batch={batch} lr={lr} seed={seed} threads={threads} commit={}",
        corpus.train_len() + corpus.val_len(),
        corpus.train_len(),
        corpus.val_len(),
        corpus.vocab(),
        crate::TRAINER_COMMIT
    );
    println!(
        "rutrix: params={} step_tokens={rows} val_windows={val_batches} (the validation set is these {val_batches} windows and no others)",
        model.n_params()
    );

    let save_to = std::env::var("SAVE").unwrap_or_else(|_| format!("{out}/rutrix.bin"));
    if let Some(dir) = std::path::Path::new(&save_to).parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    // A long run is many chunks now, so the checkpoint is written as it goes and a
    // chunk that is cut off still leaves every completed 50 steps behind it.
    let save_every: usize =
        std::env::var("SAVE_EVERY").ok().and_then(|v| v.parse().ok()).unwrap_or(50);
    // The batch order is a function of the step, not of a stream that restarts: a
    // permutation of the start positions is built once from the seed, and step k takes
    // `order[(k * batch) % n]`. Resuming from a checkpoint therefore continues the same
    // order, so a run cut at any point gives the same loss at the same step however many
    // times it was stopped. Before this, every resume restarted the sampler at the top of
    // its stream and the batches after a resume were not the batches that would have been
    // drawn by a run that was never cut.
    let span = corpus.train_len().saturating_sub(rows + 2).max(1);
    let order_n = span.min(1 << 20);
    let order = batch_order(order_n, seed);
    // `CLIP=<norm>` is off unless it is set, and unset is the path this loop took before
    // the option existed: no arithmetic, no log field, the same step.
    let clip: Option<f32> = std::env::var("CLIP")
        .ok()
        .and_then(|v| v.trim().parse::<f32>().ok())
        .filter(|c| *c > 0.0);
    let started = std::time::Instant::now();
    eprintln!("debug: step {step}, steps {steps}, order_n {order_n}, batch {batch}, ctx {ctx}, train {}", corpus.train_len());
    let first_step = step;
    let mut tokens = 0usize;
    let mut last = 0.0f64;
    while step < steps {
        let start = order[(step.wrapping_mul(batch)) % order_n];
        let Some((x, y)) = corpus.batch(start, batch, ctx) else {
            // A batch that does not fit is not a quiet end of the run: it says the sampler
            // asked for a start the split cannot serve, which is a defect, not a finish.
            eprintln!(
                "error: step {step} asked for a batch at start {start} with batch {batch} and ctx {ctx}, and the training split has {} tokens; the sampler's range is {order_n}",
                corpus.train_len()
            );
            std::process::exit(3);
        };
        adam.set_lr(rate(step));
        let (loss, grad_norm) = model.step_clipped(
            &mut adam,
            &mut state,
            lm_model::Step { x: &x, y: &y, batch, threads, clip },
        );
        last = loss;
        tokens += rows;
        step += 1;
        if save_every > 0 && step % save_every == 0 && step < steps {
            match model.save_full(&save_to, &state, step, adam.t()) {
                Ok(()) => println!(
                    "checkpoint {save_to} at step {step} commit {}",
                    crate::TRAINER_COMMIT
                ),
                Err(e) => eprintln!("error: cannot save {save_to}: {e}"),
            }
        }
        if eval_every > 0 && step % eval_every == 0 {
            let secs = started.elapsed().as_secs_f64();
            // The norm is the one before clipping, and it is printed only when a clip is
            // set: a log line that grows a field is a line every reader has to re-learn.
            let clipped = match clip {
                Some(c) => format!(" grad-norm {grad_norm:.3} clip {c:.3}"),
                None => String::new(),
            };
            println!(
                "step {step:>6} loss {last:.4} train-pos {:.4} val-pos {:.4} val-mixed {:.4} lr {:.2e} tokens/s {:.0}{clipped}",
                probe_loss(&model),
                val_loss(&model),
                mixed_loss(&model),
                adam.lr(),
                tokens as f64 / secs
            );
        }
    }
    let secs = started.elapsed().as_secs_f64();
    // The forward's five phases, accumulated over the run: where the time a step spends in the
    // model actually goes. Printed before `done:` so the line that ends the run is still the
    // last line, and only when something was counted, so a run of zero steps prints nothing.
    let ph = crate::train::lm::phases_ms();
    let counted: f64 = ph.iter().sum();
    if counted > 0.0 {
        println!(
            "phases: emb={:.1} norm={:.1} attn={:.1} mlp={:.1} head={:.1} ms of {:.1} ms in forwards ({:.0}% of wall)",
            ph[0],
            ph[1],
            ph[2],
            ph[3],
            ph[4],
            counted,
            100.0 * counted / (secs * 1e3)
        );
    }
    println!(
        "done: steps={step} (ran {}) tokens={tokens} wall={secs:.1}s tokens/s={:.0} train_loss={last:.4} val-pos={:.4} val-mixed={:.4} peak_rss={:.0}MiB",
        step - first_step,
        tokens as f64 / secs,
        val_loss(&model),
        mixed_loss(&model),
        peak_rss_mib()
    );
    if let Some(alt) = &alt {
        let sum: f64 = alt.iter().map(|(x, y)| model.eval(x, y, batch, threads)).sum();
        println!("val on the other slice: {:.4}", sum / alt.len() as f64);
    }
    match model.save_full(&save_to, &state, step, adam.t()) {
        Ok(()) => println!("saved {save_to}"),
        Err(e) => eprintln!("error: cannot save {save_to}: {e}"),
    }
}

/// `train lm-eval <checkpoint> <file> [windows]`: the loss of a saved model on one text
/// file, so a number can be attributed to the book it came from and not only to the
/// whole concatenation.
/// Whether the model is built with the rotation instead of the learned positional table.
///
/// `POS=rope` is the switch, and it is read in one place so a run cannot end up with a
/// rotation in the model and a table in the checkpoint it resumes from.
fn rope_from_env() -> bool {
    std::env::var("POS").map(|v| v == "rope").unwrap_or(false)
}

/// Whether the run asks for the unnormalized attention experiment (`ATTN=raw`).
///
/// The checkpoint format does not record which form a file was written with - it has no
/// field for it - so this flag only means anything for a model built in this process. A
/// resumed run would silently continue with the normalized layer, and an eval would
/// print a loss for a different model, so both refuse instead.
fn attn_raw_from_env() -> bool {
    std::env::var("ATTN").map(|v| v == "raw").unwrap_or(false)
}

/// The rows `ATTN_CAPTURE` collected, as percentiles: the tail is the point.
fn print_attn_stats() {
    let rows = crate::train::nn::attn_rows().lock().unwrap().clone();
    if rows.is_empty() {
        println!("attn: no rows captured");
        return;
    }
    let pct = |v: &mut Vec<f64>, p: f64| -> f64 {
        v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        let i = ((v.len() as f64 - 1.0) * p).round() as usize;
        v[i]
    };
    let mut ratios: Vec<f64> = rows.iter().map(|(r, _)| *r).filter(|r| r.is_finite()).collect();
    let mut tops: Vec<f64> = rows.iter().map(|(_, t)| *t).filter(|t| t.is_finite()).collect();
    let n = rows.len();
    let med = |v: &mut Vec<f64>| pct(v, 0.5);
    let med_exp = med(&mut ratios).exp();
    println!("attn rows={n} (scores rows over every head and layer, causal entries only)");
    println!(
        "max-median gap (nats): p10={:.2} p50={:.2} p90={:.2} p99={:.2} max={:.2} mean={:.2}  [exp(p50)={:.1}]",
        pct(&mut ratios, 0.10),
        med(&mut ratios),
        pct(&mut ratios, 0.90),
        pct(&mut ratios, 0.99),
        *ratios.last().unwrap_or(&f64::NAN),
        ratios.iter().sum::<f64>() / ratios.len().max(1) as f64,
        med_exp
    );
    println!(
        "top-weight share: p10={:.4} p50={:.4} p90={:.4} p99={:.4} max={:.4} mean={:.4}",
        pct(&mut tops, 0.10),
        med(&mut tops),
        pct(&mut tops, 0.90),
        pct(&mut tops, 0.99),
        *tops.last().unwrap_or(&f64::NAN),
        tops.iter().sum::<f64>() / tops.len().max(1) as f64
    );
}

pub fn lm_eval(args: &[String]) {
    let checkpoint = args.first().cloned().unwrap_or_else(|| "results/lm-base.bin".to_string());
    let file = args.get(1).cloned().unwrap_or_else(|| "data/corpus-big.txt".to_string());
    // Zero windows is a mean over nothing, which prints as NaN and reads like a loss:
    // the count is floored at one, in the stride and in the loop together.
    let windows: usize = args.get(2).and_then(|v| v.parse().ok()).unwrap_or(32).max(1);
    let batch = env_count("BATCH", 32);
    if attn_raw_from_env() {
        eprintln!(
            "note: the checkpoint does not record the attention form, so this evaluates the normalized model"
        );
    }
    let model = match lm_model::Lm::load_any(&checkpoint, rope_from_env()) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: cannot load {checkpoint}: {e}");
            std::process::exit(1);
        }
    };
    // Reads the whole file: the largest this takes is the text `lm-eval` scores, a corpus of
    // tens of megabytes.
    let bytes = match std::fs::read(&file) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error: cannot read {file}: {e}");
            std::process::exit(1);
        }
    };
    let ctx = model.ctx;
    let span = batch + ctx + 1;
    if bytes.len() <= span * 2 {
        eprintln!("error: {file} is too short for one window");
        std::process::exit(1);
    }
    if bytes.len() < windows * span + span {
        eprintln!(
            "error: {file} holds {} bytes, and {windows} disjoint windows of {span} bytes need {}; lower the window count or use a longer file",
            bytes.len(),
            windows * span + span
        );
        std::process::exit(1);
    }
    let stride = (bytes.len() - span) / windows;
    let mut sum = 0.0f64;
    let mut counted = 0usize;
    for k in 0..windows {
        let start = k * stride;
        let mut x = Vec::with_capacity(batch * ctx);
        let mut y = Vec::with_capacity(batch * ctx);
        for i in 0..batch {
            for t in 0..ctx {
                x.push(bytes[start + i + t] as u32);
                y.push(bytes[start + i + t + 1] as u32);
            }
        }
        sum += model.eval(&x, &y, batch, 1);
        counted += 1;
    }
    println!(
        "lm-eval: {} bytes={} val_windows={counted} val={:.4}",
        file,
        bytes.len(),
        sum / counted as f64
    );
    if std::env::var("ATTN_CAPTURE").is_ok() {
        print_attn_stats();
    }
}

/// `train bpemerge <text> <out.hex> <count>`: learn the merge table on our own corpus.
///
/// A byte-level BPE, written here rather than borrowed: count the adjacent pairs over the
/// whitespace-separated words weighted by their frequency, take the most frequent, merge
/// it everywhere, repeat. The output is the same hex format `train tokenize` reads, so a
/// learned table and a borrowed one are the same kind of object and can be compared on
/// the same held-out text.
pub fn bpemerge(args: &[String]) {
    let in_path = args.first().cloned().unwrap_or_else(|| "data/corpus-big.txt".to_string());
    let out_path = args.get(1).cloned().unwrap_or_else(|| "data/new/ours.hex".to_string());
    let count: usize = args.get(2).and_then(|v| v.parse().ok()).unwrap_or(1800);
    // Reads the whole input: the largest this takes is a corpus of tens of megabytes.
    let data = std::fs::read(&in_path).expect("bpemerge: cannot read the input");
    // word -> frequency, each word a vector of symbols
    let mut freq: std::collections::HashMap<Vec<u8>, u64> = std::collections::HashMap::new();
    let mut cur: Vec<u8> = Vec::new();
    for &b in &data {
        if b == b' ' || b == b'\n' || b == b'\r' || b == b'\t' {
            if !cur.is_empty() {
                *freq.entry(std::mem::take(&mut cur)).or_insert(0) += 1;
            }
        } else {
            cur.push(b);
        }
    }
    if !cur.is_empty() {
        *freq.entry(cur).or_insert(0) += 1;
    }
    // The distinct-word list is capped: the tail of singletons costs the whole loop and
    // moves no pair count that matters. Sorted by frequency, so the cap keeps the words
    // the corpus is actually made of.
    let cap: usize = std::env::var("BPE_WORDS").ok().and_then(|v| v.parse().ok()).unwrap_or(40_000);
    let mut by_freq: Vec<(&Vec<u8>, &u64)> = freq.iter().collect();
    by_freq.sort_by(|a, b| b.1.cmp(a.1));
    by_freq.truncate(cap);
    let covered: u64 = by_freq.iter().map(|(_, f)| **f).sum();
    let total: u64 = freq.values().sum();
    let mut words: Vec<(Vec<u32>, u64)> =
        by_freq.iter().map(|(w, f)| (w.iter().map(|b| *b as u32).collect(), **f)).collect();
    let mut symbols: Vec<Vec<u8>> = (0..256u32).map(|b| vec![b as u8]).collect();
    let mut merges: Vec<(u32, u32)> = Vec::new();
    for next_id in 256u32..256 + count as u32 {
        let mut pairs: std::collections::HashMap<(u32, u32), u64> = std::collections::HashMap::new();
        for (w, f) in &words {
            for i in 0..w.len().saturating_sub(1) {
                *pairs.entry((w[i], w[i + 1])).or_insert(0) += *f;
            }
        }
        let Some((best, best_count)) = pairs.iter().max_by_key(|(_, c)| **c).map(|(p, c)| (*p, *c)) else {
            break;
        };
        if best_count < 2 {
            break;
        }
        let mut merged = symbols[best.0 as usize].clone();
        merged.extend_from_slice(&symbols[best.1 as usize]);
        symbols.push(merged);
        let new_id = next_id;
        merges.push(best);
        for (w, _) in words.iter_mut() {
            let mut out: Vec<u32> = Vec::with_capacity(w.len());
            let mut i = 0usize;
            while i < w.len() {
                if i + 1 < w.len() && w[i] == best.0 && w[i + 1] == best.1 {
                    out.push(new_id);
                    i += 2;
                } else {
                    out.push(w[i]);
                    i += 1;
                }
            }
            *w = out;
        }
    }
    let mut text = String::new();
    for (a, b) in &merges {
        let mut bytes = symbols[*a as usize].clone();
        bytes.extend_from_slice(&symbols[*b as usize]);
        text.push_str(&bytes.iter().map(|x| format!("{x:02x}")).collect::<String>());
        text.push('\n');
    }
    std::fs::write(&out_path, &text).expect("bpemerge: cannot write the output");
    println!(
        "bpemerge: words={} of {} distinct ({:.2} of the tokens) merges={} out={out_path} (learned on {in_path}, {} bytes)",
        words.len(),
        freq.len(),
        covered as f64 / total.max(1) as f64,
        merges.len(),
        data.len()
    );
}

/// `train tokenize <merges.hex> <names.txt> <in> <out>`: longest-match over the merge
/// table and the name table, bytes below 256, written as a `u32` stream. Longest match
/// and not rank-ordered BPE: measured on held-out books the two give the same tokens
/// per word (1.67 against 1.67), so the cheaper scan is what the corpus is built with.
pub fn tokenize(args: &[String]) {
    let merges_path = args.first().cloned().unwrap_or_else(|| "data/new/merges.hex".to_string());
    let names_path = args.get(1).cloned().unwrap_or_else(|| "data/new/names.txt".to_string());
    let in_path = args.get(2).cloned().unwrap_or_else(|| "data/corpus-big.txt".to_string());
    let out_path = args.get(3).cloned().unwrap_or_else(|| "data/new/tokens.ids".to_string());
    let mut table: std::collections::HashMap<Vec<u8>, u32> = std::collections::HashMap::new();
    let mut next: u32 = 256;
    let merges = std::fs::read_to_string(&merges_path).unwrap_or_default();
    for line in merges.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let bytes: Vec<u8> = (0..line.len() / 2)
            .filter_map(|i| u8::from_str_radix(&line[i * 2..i * 2 + 2], 16).ok())
            .collect();
        if let std::collections::hash_map::Entry::Vacant(slot) = table.entry(bytes) {
            slot.insert(next);
            next += 1;
        }
    }
    let names = std::fs::read_to_string(&names_path).unwrap_or_default();
    for name in names.lines() {
        let name = name.trim();
        if !name.is_empty() {
            // A name whose bytes a merge already spells takes that merge's id and does
            // not extend the vocabulary. Counting it anyway is what made this binary
            // report 2756 for a table and a names file whose run says 2726, and an id
            // shifted by one is a different token to the model that was trained on it.
            if let std::collections::hash_map::Entry::Vacant(slot) = table.entry(name.as_bytes().to_vec()) {
                slot.insert(next);
                next += 1;
            }
        }
    }
    let max_len = table.keys().map(|k| k.len()).max().unwrap_or(1);
    // Reads the whole input: the largest this takes is `corpus-big.txt`, 54,893,549 bytes.
    let data = std::fs::read(&in_path).expect("tokenize: cannot read the input");
    let mut out: Vec<u32> = Vec::with_capacity(data.len() / 2);
    let mut i = 0usize;
    while i < data.len() {
        let mut taken = 0usize;
        let mut id = data[i] as u32;
        let hi = max_len.min(data.len() - i);
        for len in (2..=hi).rev() {
            if let Some(hit) = table.get(&data[i..i + len]) {
                taken = len;
                id = *hit;
                break;
            }
        }
        out.push(id);
        i += taken.max(1);
    }
    let mut bytes = Vec::with_capacity(out.len() * 4);
    for t in &out {
        bytes.extend_from_slice(&t.to_le_bytes());
    }
    std::fs::write(&out_path, &bytes).expect("tokenize: cannot write the output");
    println!(
        "tokenize: merges={} names={} vocab={next} in={} bytes out={} tokens ({} bytes/token) -> {out_path}",
        merges.lines().filter(|l| !l.trim().is_empty()).count(),
        names.lines().filter(|l| !l.trim().is_empty()).count(),
        data.len(),
        out.len(),
        data.len() as f64 / out.len().max(1) as f64
    );
}

/// `train passk <checkpoint> <goals.tsv> <samples> <tokens> [temperature]`: for each goal,
/// sample `samples` continuations and write one `script 1` file per sample, so a shell
/// loop can hand each of them to `burhan-script` and count the closes.
pub fn passk(args: &[String]) {
    let checkpoint = args.first().cloned().unwrap_or_else(|| "results/rutrix.bin".to_string());
    let goals_path = args.get(1).cloned().unwrap_or_else(|| "/tmp/goals100.tsv".to_string());
    let samples: usize = args.get(2).and_then(|v| v.parse().ok()).unwrap_or(100);
    let tokens: usize = args.get(3).and_then(|v| v.parse().ok()).unwrap_or(40);
    let temperature: f32 = args.get(4).and_then(|v| v.parse().ok()).unwrap_or(0.8);
    let out = std::env::var("PASSK_OUT").unwrap_or_else(|_| "/tmp/passk".to_string());
    let model = match lm_model::Lm::load_full(&checkpoint, false)
        .map(|(model, _, _, _)| model)
        .or_else(|_| lm_model::Lm::load_full(&checkpoint, true).map(|(model, _, _, _)| model))
        .or_else(|_| lm_model::Lm::load_with(&checkpoint, false))
    {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: cannot load {checkpoint}: {e}");
            std::process::exit(1);
        }
    };
    let goals = match std::fs::read_to_string(&goals_path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: cannot read {goals_path}: {e}");
            std::process::exit(1);
        }
    };
    let _ = std::fs::create_dir_all(&out);
    let seed: u64 = std::env::var("PASSK_SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(11);
    let mut rng = Rng::new(seed);
    let mut written = 0usize;
    let mut with_steps = 0usize;
    let mut goals_used = 0usize;
    for (gi, line) in goals.lines().enumerate() {
        let Some((name, goal)) = line.split_once('\t') else { continue };
        goals_used += 1;
        let prompt = format!("=== {name}\ngoal: {goal}\n> ");
        for si in 0..samples {
            let ids: Vec<u32> = prompt.as_bytes().iter().map(|&b| b as u32).collect();
            let raw = model.generate(&ids, tokens, temperature, &mut rng);
            // The corpus this path trains is a byte corpus - `Corpus::new` fixes the
            // vocabulary at 256 - so an id is a byte here.
            let bytes: Vec<u8> = raw.iter().map(|&i| i as u8).collect();
            let text = String::from_utf8_lossy(&bytes).to_string();
            let mut steps: Vec<String> = Vec::new();
            for l in text.split('\n') {
                if let Some(t) = l.strip_prefix("> ") {
                    if !t.trim().is_empty() {
                        steps.push(t.trim().to_string());
                    }
                }
            }
            if !steps.is_empty() {
                with_steps += 1;
            }
            let body = format!(
                "script 1\ngoal: {goal}\nsteps:\n{}\n",
                steps.iter().map(|s| format!("  {s}")).collect::<Vec<_>>().join("\n")
            );
            let path = format!("{out}/g{gi}_s{si}.proofs");
            if std::fs::write(&path, body).is_err() {
                eprintln!("error: cannot write {path}");
            }
            written += 1;
        }
    }
    println!("passk: goals={goals_used} samples_each={samples} files={written} with_at_least_one_step={with_steps} temperature={temperature} tokens={tokens} out={out}");
}

/// `train lm-gen <checkpoint> <prompt-file> <tokens> [temperature]`: sample from a saved
/// model and write the bytes to a file.
pub fn lm_gen(args: &[String]) {
    let checkpoint = args.first().cloned().unwrap_or_else(|| "results/rutrix.bin".to_string());
    let prompt_path = args.get(1).cloned().unwrap_or_else(|| "data/corpus.txt".to_string());
    let tokens: usize = args.get(2).and_then(|v| v.parse().ok()).unwrap_or(200);
    let temperature: f32 = args.get(3).and_then(|v| v.parse().ok()).unwrap_or(0.0);
    let out_path = std::env::var("GEN_OUT").unwrap_or_else(|_| "results/generated.txt".to_string());

    let started = std::time::Instant::now();
    // A resume checkpoint carries Adam's moments as well as the weights; generation wants
    // the weights, and `load_any` picks the form from the magic word.
    if attn_raw_from_env() {
        eprintln!(
            "note: the checkpoint does not record the attention form, so this generates with the normalized model"
        );
    }
    let model = match lm_model::Lm::load_any(&checkpoint, rope_from_env()) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("error: cannot load {checkpoint}: {e}");
            std::process::exit(1);
        }
    };
    let load_secs = started.elapsed().as_secs_f64();
    // Reads the whole prompt file, which is a prompt: kilobytes.
    let prompt = match std::fs::read(&prompt_path) {
        Ok(mut bytes) => {
            // The window holds the bytes the model reads last, so a prompt longer than
            // `ctx` keeps its end and not its start: `truncate` kept the head, and a
            // 200-byte prompt was continued from the file's first 128 bytes instead of
            // from the sentence it ends with - the same model, a different text.
            if bytes.len() > model.ctx {
                bytes.drain(..bytes.len() - model.ctx);
            }
            bytes
        }
        Err(e) => {
            eprintln!("error: cannot read {prompt_path}: {e}");
            std::process::exit(1);
        }
    };
    let mut rng = Rng::new(7);
    let gen_started = std::time::Instant::now();
    let ids: Vec<u32> = prompt.iter().map(|&b| b as u32).collect();
    let raw = model.generate(&ids, tokens, temperature, &mut rng);
    // A byte checkpoint, and `Lm::load_any` reads a vocabulary of at most 256.
    let text: Vec<u8> = raw.iter().map(|&i| i as u8).collect();
    let gen_secs = gen_started.elapsed().as_secs_f64();
    if let Some(dir) = std::path::Path::new(&out_path).parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    if let Err(e) = std::fs::write(&out_path, &text) {
        eprintln!("error: cannot write {out_path}: {e}");
        std::process::exit(1);
    }
    println!(
        "lm-gen: load={load_secs:.3}s generate={gen_secs:.1}s tokens={tokens} tokens/s={:.1} temperature={temperature} peak_rss={:.0}MiB out={out_path}",
        tokens as f64 / gen_secs,
        peak_rss_mib()
    );
}

#[cfg(test)]
mod batch_order_tests {
    /// This calls `batch_order`, which is the function `lm` calls, so it cannot stay green
    /// while the run builds its order another way.
    #[test]
    fn the_batch_order_is_a_shuffle_and_the_seed_moves_it() {
        use super::batch_order;
        let build = |seed: u64| batch_order(512, seed);
        let a = build(1);
        let rotation: Vec<usize> = (0..512).map(|i| (i + 1) % 512).collect();
        assert_ne!(a, rotation, "the order is a rotation by one, not a shuffle");
        let moved = (0..512).filter(|i| a[*i] != *i).count();
        assert!(moved > 400, "only {moved} of 512 positions moved");
        assert_ne!(a, build(2), "two seeds gave the same order");
    }
}
