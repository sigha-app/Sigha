//! Cascade experiment: a small net answers when it is confident, a large net
//! answers otherwise.
//!
//! The large net comes from the small one by function-preserving growth
//! (Net2WiderNet-style neuron splitting, see [`crate::train::nn`]): three
//! splits take h=64 to h=512, so both nets share one training run instead of
//! two independent ones.
//!
//! Arms, each with the same total training budget B (training-step time only,
//! the same accounting as the growth and continual experiments):
//!   small        h=64 for B                       (always-small baseline)
//!   large-fresh  h=512 from scratch for B         (always-large baseline)
//!   cascade      h=64 for B/2, grow to 512, h=512 for B/2
//!
//! The cascade is scored on the 10k test set for a fixed grid of confidence
//! thresholds on the *cascade's own* small net's max softmax (the net that would
//! answer at inference time, not the separate always-small baseline, which is a
//! different model on a different budget); nothing is tuned on the test set.
//! Two grid points are the cascade's own baselines: 0.0 sends every sample to
//! the small net, 1.01 sends every sample to the large net.
//!
//! Cost is reported two ways: analytic forward FLOPs per sample (one
//! multiply-add counted as 2 FLOPs, biases and ReLUs ignored) and measured time
//! per sample on the same test images, at batch 256 (throughput) and batch 1
//! (latency). An oracle row routes to the large net exactly when the small net
//! is wrong; it is an upper bound, not something available at inference.

use crate::train::graph::Tape;
use crate::train::grow::{BATCH, GROW_NOISE, LR, VAL_N};
use crate::train::mnist::Mnist;
use crate::train::nn::Mlp;
use crate::train::optim::Adam;
use crate::train::rng::Rng;
use std::io::Write;
use std::time::Instant;

pub const IN: usize = 784;
pub const OUT: usize = 10;
pub const H_SMALL: usize = 64;
pub const H_LARGE: usize = 512;
/// Confidence grid on the small net's max softmax.
pub const THRESHOLDS: [f32; 9] = [0.0, 0.50, 0.70, 0.80, 0.90, 0.95, 0.99, 0.999, 1.01];
/// Share of the training budget the cascade gives the small net.
pub const SPLIT: f64 = 0.5;
pub const EVAL_BATCH: usize = 256;

/// Forward FLOPs per sample for one [784, h, 10] MLP.
pub fn mlp_flops(h: usize) -> f64 {
    2.0 * ((IN * h + h * OUT) as f64)
}

/// Forward FLOPs per sample for a cascade that sends `frac_large` of the
/// samples through the large net (every sample goes through the small net).
pub fn cascade_flops(frac_large: f64) -> f64 {
    mlp_flops(H_SMALL) + frac_large * mlp_flops(H_LARGE)
}

/// The routing rule: true = the small net answers.
pub fn small_answers(conf: f32, threshold: f32) -> bool {
    conf >= threshold
}

/// Accuracy of a routed mixture from per-sample correctness and routing.
pub fn routed_accuracy(small_correct: &[bool], large_correct: &[bool], answer: &[bool]) -> f64 {
    assert_eq!(small_correct.len(), large_correct.len());
    assert_eq!(small_correct.len(), answer.len());
    let mut c = 0usize;
    for i in 0..answer.len() {
        let ok = if answer[i] { small_correct[i] } else { large_correct[i] };
        if ok {
            c += 1;
        }
    }
    c as f64 / answer.len().max(1) as f64
}

/// Train `model` for `seconds` of training-step time. Returns (steps, train_s).
fn train_seconds(
    model: &mut Mlp,
    data: &Mnist,
    seconds: f64,
    seed: u64,
    threads: usize,
) -> (u64, f64) {
    let mut adam = Adam::new(LR);
    let mut rng = Rng::new(seed);
    let n_train = data.train_y.len() - VAL_N;
    let mut order: Vec<usize> = (0..n_train).collect();
    rng.shuffle(&mut order);
    let mut pos = 0usize;
    let mut train_s = 0.0f64;
    let mut steps = 0u64;
    while train_s < seconds {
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
        tape.backward(loss_v);
        adam.step();
        for (l, &(wv, bv)) in model.layers.iter_mut().zip(&ps) {
            adam.update(&mut l.w, tape.grad(wv), &mut l.mw, &mut l.vw);
            adam.update(&mut l.b, tape.grad(bv), &mut l.mb, &mut l.vb);
        }
        train_s += t_step.elapsed().as_secs_f64();
        steps += 1;
    }
    (steps, train_s)
}

/// Logits for the first `n` images of `xs`, in batches of `EVAL_BATCH`.
fn logits_all(model: &Mlp, xs: &[u8], n: usize, threads: usize) -> Vec<f32> {
    let mut out = Vec::with_capacity(n * OUT);
    let mut off = 0usize;
    while off < n {
        let b = EVAL_BATCH.min(n - off);
        let mut x = vec![0.0; b * IN];
        for r in 0..b {
            for p in 0..IN {
                x[r * IN + p] = xs[(off + r) * IN + p] as f32 / 255.0;
            }
        }
        out.extend_from_slice(&model.forward_raw(&x, b, threads));
        off += b;
    }
    out
}

/// (max softmax, argmax, cross-entropy) for one row of logits.
fn row_stats(logits: &[f32], label: u8) -> (f32, usize, f64) {
    let mut mx = f32::NEG_INFINITY;
    let mut am = 0usize;
    for (j, &v) in logits.iter().enumerate() {
        if v > mx {
            mx = v;
            am = j;
        }
    }
    let sum: f32 = logits.iter().map(|v| (v - mx).exp()).sum();
    let conf = 1.0 / sum;
    let loss = (sum.ln() - (logits[label as usize] - mx)) as f64;
    (conf, am, loss)
}

/// Seconds to run `model` over the images at `idx`, in batches of `batch`.
fn time_forward(model: &Mlp, xs: &[u8], idx: &[usize], batch: usize, threads: usize) -> f64 {
    let t0 = Instant::now();
    let mut off = 0usize;
    while off < idx.len() {
        let b = batch.min(idx.len() - off);
        let mut x = vec![0.0; b * IN];
        for r in 0..b {
            let i = idx[off + r];
            for p in 0..IN {
                x[r * IN + p] = xs[i * IN + p] as f32 / 255.0;
            }
        }
        let out = model.forward_raw(&x, b, threads);
        std::hint::black_box(&out);
        off += b;
    }
    t0.elapsed().as_secs_f64()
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

/// One threshold's routed result: (threshold, fraction sent to the large net,
/// accuracy of the mixture). `conf` must be the max softmax of the net that would
/// actually route at inference time: for the half-budget cascade that is the
/// cascade's own small net. Routing on any other model's confidence scores a
/// policy nobody can deploy.
pub fn routed_rows(
    conf: &[f32],
    small_correct: &[bool],
    large_correct: &[bool],
    thresholds: &[f32],
) -> Vec<(f32, f64, f64)> {
    assert_eq!(conf.len(), small_correct.len());
    assert_eq!(conf.len(), large_correct.len());
    let n = conf.len();
    thresholds
        .iter()
        .map(|&t| {
            let answer: Vec<bool> = conf.iter().map(|&c| small_answers(c, t)).collect();
            let frac = answer.iter().filter(|&&a| !a).count() as f64 / n.max(1) as f64;
            (t, frac, routed_accuracy(small_correct, large_correct, &answer))
        })
        .collect()
}

pub struct ThresholdRow {
    pub threshold: f32,
    pub frac_large: f64,
    pub acc: f64,
    pub flops: f64,
    pub us_b256: f64,
    pub us_b1: f64,
}

/// One seed: train the three arms, sweep the thresholds, write
/// `results/cascade-s<seed>.csv`, print the table.
pub fn run_seed(
    seconds: u64,
    seed: u64,
    data: &Mnist,
    threads: usize,
    out_dir: &str,
) -> Result<(), String> {
    let budget = seconds as f64;
    std::fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
    let n = data.test_y.len().min(10_000);
    let all_idx: Vec<usize> = (0..n).collect();

    // always-small baseline
    let mut r_small = Rng::new(seed * 2 + 1);
    let mut small_arm = Mlp::new(&mut r_small, &[IN, H_SMALL, OUT]);
    let (s_steps, s_train_s) = train_seconds(&mut small_arm, data, budget, seed, threads);

    // always-large baseline, from scratch, same budget
    let mut r_large = Rng::new(seed * 2 + 2);
    let mut large_arm = Mlp::new(&mut r_large, &[IN, H_LARGE, OUT]);
    let (l_steps, l_train_s) = train_seconds(&mut large_arm, data, budget, seed, threads);

    // cascade: the same small net as the small arm (same init, same data order)
    // for SPLIT of the budget, grown to h=512, then trained for the rest.
    let mut r_cas = Rng::new(seed * 2 + 1);
    let mut cas = Mlp::new(&mut r_cas, &[IN, H_SMALL, OUT]);
    let (c_s_steps, c_s_train_s) = train_seconds(&mut cas, data, budget * SPLIT, seed, threads);
    let cas_small = cas.clone();
    let mut r_grow = Rng::new(seed * 2 + 3);
    let mut grow_err = 0.0f32;
    let mut splits = 0usize;
    while cas.layers[0].fan_out < H_LARGE {
        let before = cas.clone();
        cas.widen_hidden(0, &mut r_grow, GROW_NOISE);
        let d = max_logit_change(&before, &cas, data, threads);
        grow_err = grow_err.max(d);
        splits += 1;
        println!(
            "  grow: h -> {} (split {splits}), max|dlogit|={:.2e} on 128 images",
            cas.layers[0].fan_out, d
        );
    }
    let (c_l_steps, c_l_train_s) = train_seconds(
        &mut cas,
        data,
        budget * (1.0 - SPLIT),
        seed.wrapping_add(1000),
        threads,
    );
    let grown = cas;

    // Scores on the test set.
    let s_logits = logits_all(&small_arm, &data.test_x, n, threads);
    let l_logits = logits_all(&large_arm, &data.test_x, n, threads);
    let cs_logits = logits_all(&cas_small, &data.test_x, n, threads);
    let cg_logits = logits_all(&grown, &data.test_x, n, threads);

    let mut s_correct = vec![false; n];
    let mut l_correct = vec![false; n];
    let mut cs_correct = vec![false; n];
    let mut cg_correct = vec![false; n];
    // The router is the cascade's own h=64 net: this is the model that sees the
    // sample first at inference time.
    let mut conf = vec![0.0f32; n];
    let mut s_loss = 0.0f64;
    let mut l_loss = 0.0f64;
    let mut cs_loss = 0.0f64;
    let mut cg_loss = 0.0f64;
    for i in 0..n {
        let y = data.test_y[i];
        let (_, am, lo) = row_stats(&s_logits[i * OUT..(i + 1) * OUT], y);
        s_correct[i] = am == y as usize;
        s_loss += lo;
        let (_, am, lo) = row_stats(&l_logits[i * OUT..(i + 1) * OUT], y);
        l_correct[i] = am == y as usize;
        l_loss += lo;
        let (c, am, lo) = row_stats(&cs_logits[i * OUT..(i + 1) * OUT], y);
        conf[i] = c;
        cs_correct[i] = am == y as usize;
        cs_loss += lo;
        let (_, am, lo) = row_stats(&cg_logits[i * OUT..(i + 1) * OUT], y);
        cg_correct[i] = am == y as usize;
        cg_loss += lo;
    }
    let s_acc = s_correct.iter().filter(|&&c| c).count() as f64 / n as f64;
    let l_acc = l_correct.iter().filter(|&&c| c).count() as f64 / n as f64;
    let cs_acc = cs_correct.iter().filter(|&&c| c).count() as f64 / n as f64;
    let cg_acc = cg_correct.iter().filter(|&&c| c).count() as f64 / n as f64;

    // Measured cost of each net over the whole test set.
    let s_t256 = time_forward(&small_arm, &data.test_x, &all_idx, EVAL_BATCH, threads);
    let l_t256 = time_forward(&large_arm, &data.test_x, &all_idx, EVAL_BATCH, threads);
    let cs_t256 = time_forward(&cas_small, &data.test_x, &all_idx, EVAL_BATCH, threads);
    let cs_t1 = time_forward(&cas_small, &data.test_x, &all_idx, 1, threads);
    let s_us = s_t256 / n as f64 * 1e6;
    let l_us = l_t256 / n as f64 * 1e6;
    let cs_us = cs_t256 / n as f64 * 1e6;
    let cs_us1 = cs_t1 / n as f64 * 1e6;

    // Threshold sweep.
    let mut rows: Vec<ThresholdRow> = Vec::new();
    for (t, frac, acc) in routed_rows(&conf, &cs_correct, &cg_correct, &THRESHOLDS) {
        let answer: Vec<bool> = conf.iter().map(|&c| small_answers(c, t)).collect();
        let idx_large: Vec<usize> = (0..n).filter(|&i| !answer[i]).collect();
        let sub256 = time_forward(&grown, &data.test_x, &idx_large, EVAL_BATCH, threads);
        let sub1 = time_forward(&grown, &data.test_x, &idx_large, 1, threads);
        rows.push(ThresholdRow {
            threshold: t,
            frac_large: frac,
            acc,
            flops: cascade_flops(frac),
            us_b256: (cs_t256 + sub256) / n as f64 * 1e6,
            us_b1: (cs_t1 + sub1) / n as f64 * 1e6,
        });
    }
    let oracle_answer: Vec<bool> = (0..n).map(|i| cs_correct[i]).collect();
    let oracle_acc = routed_accuracy(&cs_correct, &cg_correct, &oracle_answer);
    let oracle_frac = 1.0 - cs_acc;

    // CSV.
    let s_loss_mean = s_loss / n as f64;
    let l_loss_mean = l_loss / n as f64;
    let cs_loss_mean = cs_loss / n as f64;
    let cg_loss_mean = cg_loss / n as f64;
    let f_small = mlp_flops(H_SMALL);
    let f_large = mlp_flops(H_LARGE);
    let path = format!("{out_dir}/cascade-s{seed}.csv");
    let mut f = std::fs::File::create(&path).map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# cascade seed={seed} budget_s={budget} split={SPLIT} batch={BATCH} lr={LR} noise={GROW_NOISE} val_n={VAL_N} threads={threads}"
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# small arm h={H_SMALL} steps={s_steps} train_s={s_train_s:.2} acc={s_acc:.4} loss={s_loss_mean:.4} flops={f_small:.0} us_b256={s_us:.2}",
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# large arm h={H_LARGE} steps={l_steps} train_s={l_train_s:.2} acc={l_acc:.4} loss={l_loss_mean:.4} flops={f_large:.0} us_b256={l_us:.2}",
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# cascade small_steps={c_s_steps} small_train_s={c_s_train_s:.2} splits={splits} grow_max_dlogit={grow_err:.3e} large_steps={c_l_steps} large_train_s={c_l_train_s:.2} small_acc={cs_acc:.4} small_loss={cs_loss_mean:.4} large_acc={cg_acc:.4} large_loss={cg_loss_mean:.4} us_b256={cs_us:.2} us_b1={cs_us1:.2}",
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# oracle acc={oracle_acc:.4} frac_large={oracle_frac:.4} flops={:.0}",
        cascade_flops(oracle_frac)
    )
    .map_err(|e| e.to_string())?;
    writeln!(f, "threshold,frac_large,acc,flops_per_sample,us_b256,us_b1").map_err(|e| e.to_string())?;
    for r in &rows {
        writeln!(
            f,
            "{:.3},{:.4},{:.4},{:.0},{:.2},{:.2}",
            r.threshold, r.frac_large, r.acc, r.flops, r.us_b256, r.us_b1
        )
        .map_err(|e| e.to_string())?;
    }
    writeln!(f, "# final seed={seed} budget_s={budget}").map_err(|e| e.to_string())?;

    // Table.
    println!(
        "\n== cascade seed={seed}: budget {budget:.0}s per arm (cascade {:.0}s small + {:.0}s large), threads={threads} ==",
        budget * SPLIT,
        budget * (1.0 - SPLIT)
    );
    println!(
        "  small        h={H_SMALL:<3} steps={s_steps:<6} acc={s_acc:.4}  FLOPs/sample={:.0}  {s_us:.1} us/sample (b256)",
        mlp_flops(H_SMALL)
    );
    println!(
        "  large-fresh  h={H_LARGE:<3} steps={l_steps:<6} acc={l_acc:.4}  FLOPs/sample={:.0}  {l_us:.1} us/sample (b256)",
        mlp_flops(H_LARGE)
    );
    println!(
        "  cascade      small acc={cs_acc:.4} (h={H_SMALL}, {c_s_steps} steps) -> {splits} splits (max|dlogit|={grow_err:.2e}) -> large acc={cg_acc:.4} ({c_l_steps} steps)"
    );
    println!(
        "\n  {:>9} {:>10} {:>8} {:>14} {:>8} {:>12} {:>12}",
        "threshold", "frac_large", "acc", "FLOPs/sample", "vs large", "us/sample", "us/latency"
    );
    for r in &rows {
        println!(
            "  {:>9.3} {:>9.1}% {:>8.4} {:>14.0} {:>7.2}x {:>12.1} {:>12.1}",
            r.threshold,
            r.frac_large * 100.0,
            r.acc,
            r.flops,
            mlp_flops(H_LARGE) / r.flops,
            r.us_b256,
            r.us_b1
        );
    }
    println!(
        "  {:>9} {:>9.1}% {:>8.4} {:>14.0} {:>7.2}x  (oracle: route iff small is wrong)",
        "oracle",
        oracle_frac * 100.0,
        oracle_acc,
        cascade_flops(oracle_frac),
        mlp_flops(H_LARGE) / cascade_flops(oracle_frac)
    );
    println!("  csv: {path}");
    Ok(())
}

struct SeedCsv {
    small_acc: f64,
    small_us: f64,
    large_acc: f64,
    large_us: f64,
    cas_small_acc: f64,
    cas_large_acc: f64,
    cas_us: f64,
    oracle_acc: f64,
    oracle_frac: f64,
    /// threshold, frac_large, acc, flops, us_b256, us_b1
    rows: Vec<(f32, f64, f64, f64, f64, f64)>,
}

fn field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("{key}=");
    line.split_whitespace()
        .find(|w| w.starts_with(&pat))
        .map(|w| &w[pat.len()..])
}

fn num(line: &str, key: &str) -> Option<f64> {
    field(line, key)?.trim_end_matches('%').parse().ok()
}

fn parse_seed(path: &str, want_budget_s: u64) -> Option<SeedCsv> {
    let text = std::fs::read_to_string(path).ok()?;
    // Only a seed that ran the budget being asked for now counts as done.
    let header = text.lines().next()?;
    if field(header, "budget_s")?.parse::<u64>().ok()? != want_budget_s {
        return None;
    }
    if !text.lines().any(|l| l.starts_with("# final")) {
        return None;
    }
    let small = text.lines().find(|l| l.starts_with("# small arm"))?;
    let large = text.lines().find(|l| l.starts_with("# large arm"))?;
    let cas = text.lines().find(|l| l.starts_with("# cascade small_steps"))?;
    let oracle = text.lines().find(|l| l.starts_with("# oracle"))?;
    let mut rows = Vec::new();
    let mut in_rows = false;
    for l in text.lines() {
        if l.starts_with("threshold,") {
            in_rows = true;
            continue;
        }
        if in_rows {
            if l.starts_with('#') || l.trim().is_empty() {
                in_rows = false;
                continue;
            }
            let p: Vec<&str> = l.split(',').collect();
            if p.len() != 6 {
                return None;
            }
            rows.push((
                p[0].parse().ok()?,
                p[1].parse().ok()?,
                p[2].parse().ok()?,
                p[3].parse().ok()?,
                p[4].parse().ok()?,
                p[5].parse().ok()?,
            ));
        }
    }
    if rows.is_empty() {
        return None;
    }
    Some(SeedCsv {
        small_acc: num(small, "acc")?,
        small_us: num(small, "us_b256")?,
        large_acc: num(large, "acc")?,
        large_us: num(large, "us_b256")?,
        cas_small_acc: num(cas, "small_acc")?,
        cas_large_acc: num(cas, "large_acc")?,
        cas_us: num(cas, "us_b256")?,
        oracle_acc: num(oracle, "acc")?,
        oracle_frac: num(oracle, "frac_large")?,
        rows,
    })
}

/// Every seed 1..=seeds, then the aggregated table and
/// `results/cascade-summary.csv`. A seed whose CSV already has its `# final`
/// line is skipped, so the sweep can be driven from a series of bounded calls.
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
    for seed in 1..=seeds {
        let path = format!("{out_dir}/cascade-s{seed}.csv");
        if parse_seed(&path, seconds).is_some() {
            println!("seed {seed}: already done ({path})");
            continue;
        }
        println!("seed {seed}: training");
        if let Err(e) = run_seed(seconds, seed, &data, threads, out_dir) {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
    }

    let mut runs: Vec<SeedCsv> = Vec::new();
    for seed in 1..=seeds {
        match parse_seed(&format!("{out_dir}/cascade-s{seed}.csv"), seconds) {
            Some(r) => runs.push(r),
            None => {
                println!("pause: seed {seed} missing; call the same command again to resume");
                return;
            }
        }
    }
    let k = runs.len() as f64;

    // Aggregated CSV.
    let mut out = String::new();
    out.push_str("threshold,frac_large,acc_mean,acc_min,acc_max,flops_per_sample,speedup_vs_large,us_b256_mean,us_b1_mean\n");
    for j in 0..runs[0].rows.len() {
        let t = runs[0].rows[j].0;
        let fr = runs.iter().map(|r| r.rows[j].1).sum::<f64>() / k;
        let acc = runs.iter().map(|r| r.rows[j].2).sum::<f64>() / k;
        let amin = runs.iter().map(|r| r.rows[j].2).fold(f64::INFINITY, f64::min);
        let amax = runs.iter().map(|r| r.rows[j].2).fold(f64::NEG_INFINITY, f64::max);
        let fl = runs.iter().map(|r| r.rows[j].3).sum::<f64>() / k;
        let us = runs.iter().map(|r| r.rows[j].4).sum::<f64>() / k;
        let us1 = runs.iter().map(|r| r.rows[j].5).sum::<f64>() / k;
        out.push_str(&format!(
            "{t:.3},{fr:.4},{acc:.4},{amin:.4},{amax:.4},{fl:.0},{:.3},{us:.2},{us1:.2}\n",
            mlp_flops(H_LARGE) / fl
        ));
    }
    let small_acc = runs.iter().map(|r| r.small_acc).sum::<f64>() / k;
    let large_acc = runs.iter().map(|r| r.large_acc).sum::<f64>() / k;
    let cas_small_acc = runs.iter().map(|r| r.cas_small_acc).sum::<f64>() / k;
    let cas_large_acc = runs.iter().map(|r| r.cas_large_acc).sum::<f64>() / k;
    let cas_us = runs.iter().map(|r| r.cas_us).sum::<f64>() / k;
    let small_us = runs.iter().map(|r| r.small_us).sum::<f64>() / k;
    let large_us = runs.iter().map(|r| r.large_us).sum::<f64>() / k;
    let oracle_acc = runs.iter().map(|r| r.oracle_acc).sum::<f64>() / k;
    let oracle_frac = runs.iter().map(|r| r.oracle_frac).sum::<f64>() / k;
    if let Err(e) = std::fs::write(format!("{out_dir}/cascade-summary.csv"), &out) {
        eprintln!("error: writing {out_dir}/cascade-summary.csv: {e}");
        std::process::exit(1);
    }

    println!(
        "\n== cascade: {seconds}s budget per arm, seeds 1..={seeds}, threads={threads} =="
    );
    println!("baselines, each trained for the whole budget:");
    println!(
        "  always-small  h={H_SMALL:<3} acc={small_acc:.4}  FLOPs/sample={:.0}  {small_us:.1} us/sample",
        mlp_flops(H_SMALL)
    );
    println!(
        "  always-large  h={H_LARGE:<3} acc={large_acc:.4}  FLOPs/sample={:.0}  {large_us:.1} us/sample",
        mlp_flops(H_LARGE)
    );
    println!(
        "cascade, {:.0}s small then {:.0}s grown-large (its own endpoints: {cas_small_acc:.4} at {cas_us:.1} us/sample and {cas_large_acc:.4}):",
        seconds as f64 * SPLIT,
        seconds as f64 * (1.0 - SPLIT)
    );
    println!(
        "  {:>9} {:>10} {:>8} {:>8} {:>8} {:>14} {:>8} {:>10}",
        "threshold", "frac_large", "acc_mean", "acc_min", "acc_max", "FLOPs/sample", "vs large", "us/sample"
    );
    for j in 0..runs[0].rows.len() {
        let t = runs[0].rows[j].0;
        let fr = runs.iter().map(|r| r.rows[j].1).sum::<f64>() / k;
        let acc = runs.iter().map(|r| r.rows[j].2).sum::<f64>() / k;
        let amin = runs.iter().map(|r| r.rows[j].2).fold(f64::INFINITY, f64::min);
        let amax = runs.iter().map(|r| r.rows[j].2).fold(f64::NEG_INFINITY, f64::max);
        let fl = runs.iter().map(|r| r.rows[j].3).sum::<f64>() / k;
        let us = runs.iter().map(|r| r.rows[j].4).sum::<f64>() / k;
        println!(
            "  {t:>9.3} {:>9.1}% {acc:>8.4} {amin:>8.4} {amax:>8.4} {fl:>14.0} {:>7.2}x {us:>10.1}",
            fr * 100.0,
            mlp_flops(H_LARGE) / fl
        );
    }
    println!(
        "  {:>9} {:>9.1}% {oracle_acc:>8.4} {:>8} {:>8} {:>14.0} {:>7.2}x",
        "oracle",
        oracle_frac * 100.0,
        "",
        "",
        cascade_flops(oracle_frac),
        mlp_flops(H_LARGE) / cascade_flops(oracle_frac)
    );
    println!("{out_dir}/cascade-summary.csv written; per-seed curves in {out_dir}/cascade-s<seed>.csv");
}

// ---------------------------------------------------------------------------
// Full-budget cascade (`cascade-full`).
//
// The first cascade gives one budget B to the pair (B/2 for the small net, then
// B/2 for the grown large net), so its large net is only half-trained. This
// variant gives each net its own complete budget: the small net trains B from
// scratch, the large net trains B from scratch, and the same confidence grid
// routes between them. Any accuracy difference against the earlier cascade then
// comes from the budget split, not from the router, and the router itself is
// judged against the best nets this budget can produce.
// ---------------------------------------------------------------------------

/// Accuracy over the rows where `mask` is true (NaN when the mask is empty).
pub fn acc_on(correct: &[bool], mask: &[bool]) -> f64 {
    assert_eq!(correct.len(), mask.len());
    let mut c = 0usize;
    let mut k = 0usize;
    for i in 0..correct.len() {
        if mask[i] {
            k += 1;
            if correct[i] {
                c += 1;
            }
        }
    }
    if k == 0 {
        f64::NAN
    } else {
        c as f64 / k as f64
    }
}

pub struct FullRow {
    pub threshold: f32,
    pub frac_large: f64,
    pub acc: f64,
    /// Accuracy of the small net on the samples it keeps.
    pub acc_small: f64,
    /// Accuracy of the large net on the samples it takes over.
    pub acc_large: f64,
    pub flops: f64,
    pub us_b256: f64,
    pub us_b1: f64,
}

/// One seed of the full-budget cascade: train both nets for the whole budget,
/// sweep the thresholds on the 10k test set, write
/// `results/cascade-full-s<seed>.csv`, print the table.
pub fn run_seed_full(
    seconds: u64,
    seed: u64,
    data: &Mnist,
    threads: usize,
    out_dir: &str,
) -> Result<(), String> {
    let budget = seconds as f64;
    std::fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
    let n = data.test_y.len().min(10_000);
    let all_idx: Vec<usize> = (0..n).collect();

    // small net, its own full budget (same init and seed as the cascade's small arm)
    let mut r_small = Rng::new(seed * 2 + 1);
    let mut small = Mlp::new(&mut r_small, &[IN, H_SMALL, OUT]);
    let (s_steps, s_train_s) = train_seconds(&mut small, data, budget, seed, threads);

    // large net, from scratch, its own full budget
    let mut r_large = Rng::new(seed * 2 + 2);
    let mut large = Mlp::new(&mut r_large, &[IN, H_LARGE, OUT]);
    let (l_steps, l_train_s) = train_seconds(&mut large, data, budget, seed, threads);

    let s_logits = logits_all(&small, &data.test_x, n, threads);
    let l_logits = logits_all(&large, &data.test_x, n, threads);

    let mut s_correct = vec![false; n];
    let mut l_correct = vec![false; n];
    let mut conf = vec![0.0f32; n];
    let mut s_loss = 0.0f64;
    let mut l_loss = 0.0f64;
    for i in 0..n {
        let y = data.test_y[i];
        let (c, am, lo) = row_stats(&s_logits[i * OUT..(i + 1) * OUT], y);
        conf[i] = c;
        s_correct[i] = am == y as usize;
        s_loss += lo;
        let (_, am, lo) = row_stats(&l_logits[i * OUT..(i + 1) * OUT], y);
        l_correct[i] = am == y as usize;
        l_loss += lo;
    }
    let s_acc = s_correct.iter().filter(|&&c| c).count() as f64 / n as f64;
    let l_acc = l_correct.iter().filter(|&&c| c).count() as f64 / n as f64;

    // Measured cost of each net over the whole test set.
    let s_t256 = time_forward(&small, &data.test_x, &all_idx, EVAL_BATCH, threads);
    let s_t1 = time_forward(&small, &data.test_x, &all_idx, 1, threads);
    let l_t256 = time_forward(&large, &data.test_x, &all_idx, EVAL_BATCH, threads);
    let s_us = s_t256 / n as f64 * 1e6;
    let s_us1 = s_t1 / n as f64 * 1e6;
    let l_us = l_t256 / n as f64 * 1e6;

    let mut rows: Vec<FullRow> = Vec::new();
    for &t in THRESHOLDS.iter() {
        let answer: Vec<bool> = conf.iter().map(|&c| small_answers(c, t)).collect();
        let take: Vec<bool> = answer.iter().map(|&a| !a).collect();
        let idx_large: Vec<usize> = (0..n).filter(|&i| take[i]).collect();
        let frac = idx_large.len() as f64 / n as f64;
        let acc = routed_accuracy(&s_correct, &l_correct, &answer);
        let sub256 = time_forward(&large, &data.test_x, &idx_large, EVAL_BATCH, threads);
        let sub1 = time_forward(&large, &data.test_x, &idx_large, 1, threads);
        rows.push(FullRow {
            threshold: t,
            frac_large: frac,
            acc,
            acc_small: acc_on(&s_correct, &answer),
            acc_large: acc_on(&l_correct, &take),
            flops: cascade_flops(frac),
            us_b256: (s_t256 + sub256) / n as f64 * 1e6,
            us_b1: s_us1 + sub1 / n as f64 * 1e6,
        });
    }
    let oracle_answer: Vec<bool> = s_correct.clone();
    let oracle_acc = routed_accuracy(&s_correct, &l_correct, &oracle_answer);
    let oracle_frac = 1.0 - s_acc;

    let path = format!("{out_dir}/cascade-full-s{seed}.csv");
    let mut f = std::fs::File::create(&path).map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# cascade-full seed={seed} budget_per_net_s={budget} batch={BATCH} lr={LR} val_n={VAL_N} threads={threads}"
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# small h={H_SMALL} steps={s_steps} train_s={s_train_s:.2} acc={s_acc:.4} loss={:.4} flops={:.0} us_b256={s_us:.2}",
        s_loss / n as f64,
        mlp_flops(H_SMALL)
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# large h={H_LARGE} steps={l_steps} train_s={l_train_s:.2} acc={l_acc:.4} loss={:.4} flops={:.0} us_b256={l_us:.2}",
        l_loss / n as f64,
        mlp_flops(H_LARGE)
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        f,
        "# oracle acc={oracle_acc:.4} frac_large={oracle_frac:.4} flops={:.0}",
        cascade_flops(oracle_frac)
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        f,
        "threshold,frac_large,acc,acc_small_on_accepted,acc_large_on_rejected,flops_per_sample,us_b256,us_b1"
    )
    .map_err(|e| e.to_string())?;
    for r in &rows {
        writeln!(
            f,
            "{:.3},{:.4},{:.4},{:.4},{:.4},{:.0},{:.2},{:.2}",
            r.threshold, r.frac_large, r.acc, r.acc_small, r.acc_large, r.flops, r.us_b256, r.us_b1
        )
        .map_err(|e| e.to_string())?;
    }
    writeln!(f, "# final seed={seed} budget_per_net_s={budget}").map_err(|e| e.to_string())?;

    println!(
        "\n== cascade-full seed={seed}: {budget:.0}s per net (each net its own full budget), threads={threads} =="
    );
    println!(
        "  small  h={H_SMALL:<3} steps={s_steps:<6} acc={s_acc:.4}  FLOPs/sample={:.0}  {s_us:.1} us/sample",
        mlp_flops(H_SMALL)
    );
    println!(
        "  large  h={H_LARGE:<3} steps={l_steps:<6} acc={l_acc:.4}  FLOPs/sample={:.0}  {l_us:.1} us/sample",
        mlp_flops(H_LARGE)
    );
    println!(
        "\n  {:>9} {:>10} {:>8} {:>10} {:>10} {:>14} {:>8} {:>11}",
        "threshold", "frac_large", "acc", "small@keep", "large@take", "FLOPs/sample", "vs large", "us/sample"
    );
    for r in &rows {
        println!(
            "  {:>9.3} {:>9.1}% {:>8.4} {:>10.4} {:>10.4} {:>14.0} {:>7.2}x {:>11.1}",
            r.threshold,
            r.frac_large * 100.0,
            r.acc,
            r.acc_small,
            r.acc_large,
            r.flops,
            mlp_flops(H_LARGE) / r.flops,
            r.us_b256
        );
    }
    println!(
        "  {:>9} {:>9.1}% {:>8.4}  (oracle: route iff the small net is wrong)",
        "oracle",
        oracle_frac * 100.0,
        oracle_acc
    );
    println!("  csv: {path}");
    Ok(())
}

/// One row of a seed sweep: threshold, frac_large, acc, acc_small, acc_large, flops,
/// us_b256, us_b1. A record with eight fields, so it is a tuple behind a name.
type SeedRow = (f32, f64, f64, f64, f64, f64, f64, f64);

struct FullSeedCsv {
    small_acc: f64,
    small_us: f64,
    large_acc: f64,
    large_us: f64,
    oracle_acc: f64,
    oracle_frac: f64,
    /// threshold, frac_large, acc, acc_small, acc_large, flops, us_b256, us_b1
    rows: Vec<SeedRow>,
}

fn parse_full(path: &str, want_budget_s: u64) -> Option<FullSeedCsv> {
    let text = std::fs::read_to_string(path).ok()?;
    let header = text.lines().next()?;
    if field(header, "budget_per_net_s")?.parse::<u64>().ok()? != want_budget_s {
        return None;
    }
    if !text.lines().any(|l| l.starts_with("# final")) {
        return None;
    }
    let small = text.lines().find(|l| l.starts_with("# small"))?;
    let large = text.lines().find(|l| l.starts_with("# large"))?;
    let oracle = text.lines().find(|l| l.starts_with("# oracle"))?;
    let mut rows = Vec::new();
    let mut in_rows = false;
    for l in text.lines() {
        if l.starts_with("threshold,") {
            in_rows = true;
            continue;
        }
        if in_rows {
            if l.starts_with('#') || l.trim().is_empty() {
                in_rows = false;
                continue;
            }
            let p: Vec<&str> = l.split(',').collect();
            if p.len() != 8 {
                return None;
            }
            rows.push((
                p[0].parse().ok()?,
                p[1].parse().ok()?,
                p[2].parse().ok()?,
                p[3].parse().ok()?,
                p[4].parse().ok()?,
                p[5].parse().ok()?,
                p[6].parse().ok()?,
                p[7].parse().ok()?,
            ));
        }
    }
    if rows.is_empty() {
        return None;
    }
    Some(FullSeedCsv {
        small_acc: num(small, "acc")?,
        small_us: num(small, "us_b256")?,
        large_acc: num(large, "acc")?,
        large_us: num(large, "us_b256")?,
        oracle_acc: num(oracle, "acc")?,
        oracle_frac: num(oracle, "frac_large")?,
        rows,
    })
}

/// Every seed 1..=seeds of the full-budget cascade, then the aggregated table
/// and `results/cascade-full-summary.csv`. A seed whose CSV already has its
/// `# final` line is skipped, so the sweep can be driven from bounded calls.
pub fn sweep_full(seconds: u64, seeds: u64, threads: usize, out_dir: &str) {
    let data = crate::train::mnist::load(crate::train::mnist::DIR).unwrap_or_else(|e| {
        eprintln!("error: {e}");
        eprintln!(
            "MNIST data missing in {}; run ./fetch_data.sh once",
            crate::train::mnist::DIR
        );
        std::process::exit(1);
    });
    let seeds = seeds.max(1);
    for seed in 1..=seeds {
        let path = format!("{out_dir}/cascade-full-s{seed}.csv");
        if parse_full(&path, seconds).is_some() {
            println!("seed {seed}: already done ({path})");
            continue;
        }
        println!("seed {seed}: training");
        if let Err(e) = run_seed_full(seconds, seed, &data, threads, out_dir) {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
    }

    let mut runs: Vec<FullSeedCsv> = Vec::new();
    for seed in 1..=seeds {
        match parse_full(&format!("{out_dir}/cascade-full-s{seed}.csv"), seconds) {
            Some(r) => runs.push(r),
            None => {
                println!("pause: seed {seed} missing; call the same command again to resume");
                return;
            }
        }
    }
    let k = runs.len() as f64;
    let mut out = String::new();
    out.push_str("threshold,frac_large,acc_mean,acc_min,acc_max,acc_small_on_accepted_mean,acc_large_on_rejected_mean,flops_per_sample,speedup_vs_large,us_b256_mean,us_b1_mean\n");
    for j in 0..runs[0].rows.len() {
        let t = runs[0].rows[j].0;
        let fr = runs.iter().map(|r| r.rows[j].1).sum::<f64>() / k;
        let acc = runs.iter().map(|r| r.rows[j].2).sum::<f64>() / k;
        let amin = runs.iter().map(|r| r.rows[j].2).fold(f64::INFINITY, f64::min);
        let amax = runs.iter().map(|r| r.rows[j].2).fold(f64::NEG_INFINITY, f64::max);
        let asm = runs.iter().map(|r| r.rows[j].3).sum::<f64>() / k;
        let alg = runs.iter().map(|r| r.rows[j].4).sum::<f64>() / k;
        let fl = runs.iter().map(|r| r.rows[j].5).sum::<f64>() / k;
        let us = runs.iter().map(|r| r.rows[j].6).sum::<f64>() / k;
        let us1 = runs.iter().map(|r| r.rows[j].7).sum::<f64>() / k;
        out.push_str(&format!(
            "{t:.3},{fr:.4},{acc:.4},{amin:.4},{amax:.4},{asm:.4},{alg:.4},{fl:.0},{:.3},{us:.2},{us1:.2}\n",
            mlp_flops(H_LARGE) / fl
        ));
    }
    let small_acc = runs.iter().map(|r| r.small_acc).sum::<f64>() / k;
    let large_acc = runs.iter().map(|r| r.large_acc).sum::<f64>() / k;
    let small_us = runs.iter().map(|r| r.small_us).sum::<f64>() / k;
    let large_us = runs.iter().map(|r| r.large_us).sum::<f64>() / k;
    let oracle_acc = runs.iter().map(|r| r.oracle_acc).sum::<f64>() / k;
    let oracle_frac = runs.iter().map(|r| r.oracle_frac).sum::<f64>() / k;
    if let Err(e) = std::fs::write(format!("{out_dir}/cascade-full-summary.csv"), &out) {
        eprintln!("error: writing {out_dir}/cascade-full-summary.csv: {e}");
        std::process::exit(1);
    }

    println!("\n== cascade-full: {seconds}s per net (each net its own full budget), seeds 1..={seeds}, threads={threads} ==");
    println!(
        "  always-small  h={H_SMALL:<3} acc={small_acc:.4}  FLOPs/sample={:.0}  {small_us:.1} us/sample",
        mlp_flops(H_SMALL)
    );
    println!(
        "  always-large  h={H_LARGE:<3} acc={large_acc:.4}  FLOPs/sample={:.0}  {large_us:.1} us/sample",
        mlp_flops(H_LARGE)
    );
    println!(
        "  {:>9} {:>10} {:>8} {:>8} {:>8} {:>10} {:>10} {:>14} {:>8} {:>10}",
        "threshold", "frac_large", "acc_mean", "acc_min", "acc_max", "small@keep", "large@take", "FLOPs/sample", "vs large", "us/sample"
    );
    for j in 0..runs[0].rows.len() {
        let t = runs[0].rows[j].0;
        let fr = runs.iter().map(|r| r.rows[j].1).sum::<f64>() / k;
        let acc = runs.iter().map(|r| r.rows[j].2).sum::<f64>() / k;
        let amin = runs.iter().map(|r| r.rows[j].2).fold(f64::INFINITY, f64::min);
        let amax = runs.iter().map(|r| r.rows[j].2).fold(f64::NEG_INFINITY, f64::max);
        let asm = runs.iter().map(|r| r.rows[j].3).sum::<f64>() / k;
        let alg = runs.iter().map(|r| r.rows[j].4).sum::<f64>() / k;
        let fl = runs.iter().map(|r| r.rows[j].5).sum::<f64>() / k;
        let us = runs.iter().map(|r| r.rows[j].6).sum::<f64>() / k;
        println!(
            "  {t:>9.3} {:>9.1}% {acc:>8.4} {amin:>8.4} {amax:>8.4} {asm:>10.4} {alg:>10.4} {fl:>14.0} {:>7.2}x {us:>10.1}",
            fr * 100.0,
            mlp_flops(H_LARGE) / fl
        );
    }
    println!(
        "  {:>9} {:>9.1}% {oracle_acc:>8.4} {:>8} {:>8} {:>10} {:>10} {:>14.0} {:>7.2}x",
        "oracle",
        oracle_frac * 100.0,
        "",
        "",
        "",
        "",
        cascade_flops(oracle_frac),
        mlp_flops(H_LARGE) / cascade_flops(oracle_frac)
    );
    println!("{out_dir}/cascade-full-summary.csv written; per-seed curves in {out_dir}/cascade-full-s<seed>.csv");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flops_follow_the_widths() {
        // 784*64 + 64*10 = 50,816 MACs, 101,632 FLOPs
        assert!((mlp_flops(64) - 101_632.0).abs() < 1e-6);
        assert!((mlp_flops(512) - 813_056.0).abs() < 1e-6);
        // nothing routed: exactly the small net
        assert!((cascade_flops(0.0) - mlp_flops(64)).abs() < 1e-9);
        // everything routed: small + large
        assert!((cascade_flops(1.0) - (mlp_flops(64) + mlp_flops(512))).abs() < 1e-6);
        // half routed
        assert!((cascade_flops(0.5) - (mlp_flops(64) + 0.5 * mlp_flops(512))).abs() < 1e-6);
    }

    #[test]
    fn routing_threshold_boundaries() {
        assert!(small_answers(0.9, 0.9)); // >= passes
        assert!(!small_answers(0.8999, 0.9));
        // threshold 0 sends everything to the small net, 1.01 to the large net
        assert!(small_answers(0.0, 0.0));
        assert!(!small_answers(1.0, 1.01));
    }

    #[test]
    fn routed_accuracy_picks_the_right_net() {
        let s = [true, true, false, false];
        let l = [false, false, true, true];
        // all small: 2/4
        assert!((routed_accuracy(&s, &l, &[true, true, true, true]) - 0.5).abs() < 1e-12);
        // all large: 2/4
        assert!((routed_accuracy(&s, &l, &[false, false, false, false]) - 0.5).abs() < 1e-12);
        // oracle routing: 4/4
        assert!((routed_accuracy(&s, &l, &s) - 1.0).abs() < 1e-12);
        // opposite of oracle: 0/4
        let anti: Vec<bool> = s.iter().map(|c| !c).collect();
        assert!((routed_accuracy(&s, &l, &anti) - 0.0).abs() < 1e-12);
    }

    #[test]
    fn row_stats_matches_a_hand_computed_softmax() {
        let logits = [2.0f32, 1.0, 0.0];
        let (conf, am, loss) = row_stats(&logits, 0);
        let e: Vec<f32> = logits.iter().map(|v| (v - 2.0).exp()).collect();
        let sum: f32 = e.iter().sum();
        assert_eq!(am, 0);
        assert!((conf - 1.0 / sum).abs() < 1e-6);
        // loss = ln(sum) - (logit[label] - max) with max = 2 and label 0
        assert!((loss - (sum.ln() as f64)).abs() < 1e-6);
    }
}

#[cfg(test)]
mod policy_tests {
    use super::*;

    #[test]
    fn the_sweep_routes_on_the_confidence_it_is_given() {
        // Two samples: the small net is right on both, the large net wrong on both.
        let small = [true, true];
        let large = [false, false];
        // A confident router (the cascade's own small net) keeps both.
        let confident = [0.95f32, 0.99];
        let rows = routed_rows(&confident, &small, &large, &[0.0, 0.9, 1.01]);
        assert_eq!(rows[0].1, 0.0, "threshold 0 sends everything to the small net");
        assert_eq!(rows[0].2, 1.0);
        assert_eq!(rows[1].1, 0.0, "both samples clear 0.9");
        assert_eq!(rows[1].2, 1.0);
        assert_eq!(rows[2].1, 1.0, "threshold 1.01 sends everything to the large net");
        assert_eq!(rows[2].2, 0.0, "and the large net is wrong on both");
        // An unsure router sends everything to the large net at the same threshold,
        // which is the whole point: the number depends on whose confidence routes.
        let unsure = [0.10f32, 0.20];
        let rows = routed_rows(&unsure, &small, &large, &[0.9]);
        assert_eq!(rows[0].1, 1.0);
        assert_eq!(rows[0].2, 0.0);
    }

    #[test]
    fn routed_rows_matches_a_hand_counted_mixture() {
        let small = [true, false, true, false];
        let large = [true, true, false, false];
        let conf = [0.99f32, 0.10, 0.95, 0.10];
        let rows = routed_rows(&conf, &small, &large, &[0.9]);
        // sample 0 small (right), 1 large (right), 2 small (right), 3 large (wrong)
        assert_eq!(rows[0].1, 0.5);
        assert_eq!(rows[0].2, 0.75);
    }

    #[test]
    #[should_panic(expected = "assertion")]
    fn routed_rows_refuses_mismatched_lengths() {
        let _ = routed_rows(&[0.5], &[true, false], &[true, true], &[0.9]);
    }
}
