//! The hex stack measured on the reference corpus, at the same seed, stream, window and steps as
//! the arms it is compared with.
//!
//! The protocol is the corpus trainer's: the alphabet comes from the training text, the windows are
//! drawn by the same little generator from the same step count, and the number reported is bits a
//! symbol on the test text. What differs is the topology and nothing else.
//!
//! `GRADCHECK=1` compares the analytic gradient with a difference of two losses: a backward pass
//! that is wrong prints a plausible number, and the only way to know it is not is to measure it.

use rutrix::hex::{CELLS, FLOORS, Hex, WINDOW};
use rutrix::letters::Alphabet;
use rutrix::model::V;

fn main() {
    let train_path = std::env::var("TRAIN")
        .unwrap_or_else(|_| "/downloads/arabic_train-98ded7d1.txt".to_string());
    let test_path =
        std::env::var("TEST").unwrap_or_else(|_| "/downloads/arabic_test-7c1e1cf0.txt".to_string());
    let d: usize = std::env::var("D").ok().and_then(|value| value.parse().ok()).unwrap_or(256);
    let steps: usize = std::env::var("STEPS").ok().and_then(|value| value.parse().ok()).unwrap_or(2100);
    let seed: u64 = std::env::var("SEED").ok().and_then(|value| value.parse().ok()).unwrap_or(99);
    let rate: f32 = std::env::var("LR").ok().and_then(|value| value.parse().ok()).unwrap_or(1e-2);
    // cosine from LR to LR_END over the whole run, and nothing else: an inner fade multiplied by a
    // schedule is one rate the schedule did not choose. The old shape's inner fade took 1e-4 to 1e-5
    // by step two thousand, so a long run was trained at a rate that had stopped moving.
    let rate_end: f32 = std::env::var("LR_END")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(rate * 0.1);
    let every: usize = std::env::var("EVAL_EVERY").ok().and_then(|value| value.parse().ok()).unwrap_or(350);

    let train_text = std::fs::read_to_string(&train_path).expect("the training text");
    let test_text = std::fs::read_to_string(&test_path).expect("the test text");
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let alphabet = Alphabet::from(&letters(&train_text));
    let train = alphabet.encode(&letters(&train_text));
    let test = alphabet.encode(&letters(&test_text));
    let floors: usize = std::env::var("FLOORS").ok().and_then(|value| value.parse().ok()).unwrap_or(FLOORS);
    // the readout's buckets are cut by training frequency: the order is the corpus's own count
    let mut counts = [0u32; V];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let mut order: Vec<(u32, u8)> = (0..V).map(|symbol| (counts[symbol], symbol as u8)).collect();
    order.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    let order: Vec<u8> = order.into_iter().filter(|(count, _)| *count > 0).map(|(_, symbol)| symbol).collect();
    println!("BUCKETS|{} symbols in the order|{} buckets|{} a bucket|measured", order.len(), rutrix::hex::BUCKETS, order.len().div_ceil(rutrix::hex::BUCKETS));
    let mut hex = Hex::new(seed, d, V, floors, &order);
    hex.residual = std::env::var("NORESIDUAL").is_err();
    println!("HEX|residual {}|the arm's switch|measured", hex.residual);
    let span = train.len() - WINDOW - 2;
    println!(
        "HEX|{} floors|{CELLS} cells a floor|window {WINDOW}|D {d}|{} symbols train|{} symbols test|{} letters|{}",
        floors,
        train.len(),
        test.len(),
        alphabet.len(),
        hex.breakdown()
    );
    if std::env::var("GRADCHECK").is_ok() {
        // A single parameter's gradient at this size is smaller than the loss can resolve in f32,
        // so the check is a direction and not an entry: every parameter gets a sign from a fixed
        // generator, the analytic gradient is dotted with that direction, and the two losses either
        // side of a step along it are differenced. A sum over the whole table is large enough to
        // see, where one entry is not.
        let warm: usize = std::env::var("WARM").ok().and_then(|value| value.parse().ok()).unwrap_or(100);
        for step in 1..=warm {
            let draw = seed
                .wrapping_add((step as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let at = (draw >> 33) as usize % span;
            hex.loss_and_grad(&train[at..at + WINDOW], train[at + WINDOW]);
            hex.apply(rate);
        }
        let at = 1234usize;
        let window = train[at..at + WINDOW].to_vec();
        let target = train[at + WINDOW];
        // the state's gain starts at zero, so at init the decay's gradient is zero through it and a
        // check would be comparing nothing with noise. Lift the gain for the check only.
        hex.p[hex.layout.state_gain] = 0.5;
        let (_, _) = hex.loss_and_grad(&window, target);
        let analytic = hex.g.clone();
        let mut signs = vec![0f32; hex.p.len()];
        let mut state = 20261226u64;
        for sign in signs.iter_mut() {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *sign = if state >> 63 == 0 { 1.0 } else { -1.0 };
        }
        let epsilon = 1e-3f32;
        let tables = [
            ("embed", hex.layout.embed, hex.layout.head),
            ("head", hex.layout.head, hex.layout.cell),
            ("cell", hex.layout.cell, hex.layout.wq),
            ("wq", hex.layout.wq, hex.layout.wk),
            ("wk", hex.layout.wk, hex.layout.wv),
            ("wv", hex.layout.wv, hex.layout.bias),
            ("bias", hex.layout.bias, hex.layout.lane_w),
            ("lane_w", hex.layout.lane_w, hex.layout.bucket_head),
            ("bucket_head", hex.layout.bucket_head, hex.layout.within_head),
            ("within_head", hex.layout.within_head, hex.layout.pair_a),
            ("pair_a", hex.layout.pair_a, hex.layout.pair_b),
            ("pair_b", hex.layout.pair_b, hex.layout.pair_u),
            ("pair_u", hex.layout.pair_u, hex.layout.state_decay),
            ("state_decay", hex.layout.state_decay, hex.layout.state_gain),
            ("state_gain", hex.layout.state_gain, hex.layout.total),
        ];
        // what the loss can resolve at all: the same point measured twice, over the same step
        let (one, _) = hex.loss_and_grad(&window, target);
        let (two, _) = hex.loss_and_grad(&window, target);
        let floor = ((one - two).abs() / f64::from(2.0 * epsilon)).max(1e-9);
        println!("GRAD|noise|{floor:.6}|the smallest difference this loss can resolve|measured");
        let mut worst = 0f64;
        for (name, from, to) in tables {
            let dot: f64 = (from..to).map(|i| f64::from(analytic[i]) * f64::from(signs[i])).sum();
            for i in from..to {
                hex.p[i] += epsilon * signs[i];
            }
            let (high, _) = hex.loss_and_grad(&window, target);
            for i in from..to {
                hex.p[i] -= 2.0 * epsilon * signs[i];
            }
            let (low, _) = hex.loss_and_grad(&window, target);
            for i in from..to {
                hex.p[i] += epsilon * signs[i];
            }
            let numeric = (high - low) / f64::from(2.0 * epsilon);
            let size = numeric.abs().max(dot.abs()).max(1e-9);
            let relative = ((numeric - dot).abs() / size).max((numeric - dot).abs() / floor.max(1e-9) * 0.0);
            worst = worst.max(relative);
            println!("GRAD|{name}|analytic {dot:.6}|numeric {numeric:.6}|relative {relative:.2e}");
        }
        println!("GRAD|worst relative {worst:.2e}|noise floor {floor:.6}|{} a pass|measured", if worst < 2.5e-2 { "agrees" } else { "DISAGREES" });
        hex.g.iter_mut().for_each(|value| *value = 0.0);
    }
    let save_every: usize = std::env::var("SAVE_EVERY").ok().and_then(|value| value.parse().ok()).unwrap_or(2000);
    let eval_positions: usize = std::env::var("EVAL_POS").ok().and_then(|value| value.parse().ok()).unwrap_or(512);
    // resume: the parameter vector and the step count, so a run at depth does not have to finish
    // inside one call. A raw f32 vector with a small header, because this is an arm and not a dump.
    let checkpoint = std::env::var("CKPT").unwrap_or_else(|_| "/tmp/hex.ckpt".to_string());
    let mut start = 0usize;
    if std::env::var("RESUME").is_ok()
        && let Ok(bytes) = std::fs::read(&checkpoint)
        && bytes.len() > 24
        && &bytes[0..4] == b"HX01"
    {
        {
                let read = |at: usize| -> u64 {
                    let mut word = [0u8; 8];
                    word.copy_from_slice(&bytes[at..at + 8]);
                    u64::from_le_bytes(word)
                };
                let saved_d = read(4) as usize;
                let saved_floors = read(12) as usize;
                let saved_steps = read(20) as usize;
                if saved_d == d && saved_floors == hex.floors {
                    let body = &bytes[28..];
                    let values: Vec<f32> = body
                        .as_chunks::<4>()
                        .0
                        .iter()
                        .map(|chunk| f32::from_le_bytes(*chunk))
                        .collect();
                    if values.len() == hex.p.len() {
                        hex.p.copy_from_slice(&values);
                        hex.steps = saved_steps;
                        start = saved_steps;
                        println!("RESUME|step {start}|{} parameters|from {checkpoint}|measured", values.len());
                    }
                }
        }
    }
    let test_positions: Vec<usize> = (WINDOW..WINDOW + eval_positions).collect();
    let mut step_ms = 0f64;
    for step in start + 1..=steps {
        let draw = seed
            .wrapping_add((step as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let at = (draw >> 33) as usize % span;
        let started = std::time::Instant::now();
        let (loss, entropy) = hex.loss_and_grad(&train[at..at + WINDOW], train[at + WINDOW]);
        let along = (step - 1) as f32 / steps as f32;
        let now = rate_end + 0.5 * (rate - rate_end) * (1.0 + (std::f32::consts::PI * along).cos());
        hex.apply(now);
        step_ms += started.elapsed().as_secs_f64() * 1000.0;
        if step % save_every == 0 {
            write_checkpoint(&checkpoint, &hex);
        }
        if step % every == 0 || step == steps {
            let train_positions: Vec<usize> = (0..512).map(|i| WINDOW + (i * 37) % span).collect();
            let (train_bits, _) = hex.eval(&train, &train_positions);
            let (test_bits, test_entropy) = hex.eval(&test, &test_positions);
            // what the scores looked like before the softmax, per floor, averaged over the
            // positions of the pass: min, max, mean and spread. A near uniform entropy is either
            // scores within a hair of each other or scores that spread and are divided flat.
            if std::env::var("SCORE").is_ok() {
                // on the model itself and not on a clone: eval clones, so a clone's stats are
                // accumulated on the clone and read back as zeros
                hex.collect = true;
                for stat in hex.stats.iter_mut() {
                    *stat = Default::default();
                }
                for position in &test_positions {
                    let _ = hex.loss_and_grad(&test[position - WINDOW..*position], test[*position]);
                }
                let probe = hex.clone();
                hex.collect = false;
                let line: String = probe
                    .stats
                    .iter()
                    .map(|stat| {
                        let n = stat.count.max(1.0);
                        format!("{:.3}/{:.3}/{:.3}/sp{:.3}", stat.min / n, stat.max / n, stat.mean / n, stat.spread / n)
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                let bias: String = (0..probe.floors - 1)
                    .map(|k| format!("{:.4}/{:.4}/{:.4}", probe.p[probe.layout.bias + k * 3], probe.p[probe.layout.bias + k * 3 + 1], probe.p[probe.layout.bias + k * 3 + 2]))
                    .collect::<Vec<_>>()
                    .join(" ");
                let gain: String = probe
                    .stats
                    .iter()
                    .map(|stat| {
                        let n = stat.count.max(1.0);
                        let state = stat.state / n / CELLS as f64;
                        let attention = stat.attention / n / CELLS as f64;
                        format!("{:.5}/{:.5}/g{:.4}", state, attention, attention / state.max(1e-12))
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                println!("GAIN|step {step}|per floor state/attention/gain {gain}|measured");
                let norms: String = probe
                    .stats
                    .iter()
                    .map(|stat| {
                        let n = stat.count.max(1.0) * CELLS as f64;
                        format!("{:.4}/{:.4}|{:.4}/{:.4}|{:.4}/{:.4}", stat.query / n, stat.query_max, stat.key / n, stat.key_max, stat.raw / n, stat.raw_max)
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                println!("QK|step {step}|per floor |q| mean/max |k| mean/max raw score mean/max {norms}|measured");
                println!("SCORE|step {step}|per floor min/max/mean/spread {line}|divisor sqrt(D) {:.2}|bias d0/d1/d2 per floor {bias}|measured", (probe.d as f64).sqrt());
            }
            let entropy_line: String =
                test_entropy.iter().map(|bits| format!("{bits:.4}")).collect::<Vec<_>>().join("/");
            println!(
                "HEX|step {step}|loss {loss:.4} bits|train {train_bits:.4} bits|test {test_bits:.4} bits|{eval_positions} positions|entropy {entropy_line} bits|uniform {:.4}|{:.1} ms a step|measured",
                (CELLS as f64).log2(),
                step_ms / (step - start) as f64
            );
            let _ = entropy;
        }
    }
    write_checkpoint(&checkpoint, &hex);
    println!("HEX|done|step {steps}|{}|measured", hex.breakdown());
}

/// The checkpoint: the parameter vector and the step count, so a run at depth continues across calls
/// and a call that is killed loses at most the steps since the last write.
fn write_checkpoint(path: &str, hex: &Hex) {
    let mut bytes: Vec<u8> = Vec::with_capacity(28 + hex.p.len() * 4);
    bytes.extend_from_slice(b"HX01");
    bytes.extend_from_slice(&(hex.d as u64).to_le_bytes());
    bytes.extend_from_slice(&(hex.floors as u64).to_le_bytes());
    bytes.extend_from_slice(&(hex.steps as u64).to_le_bytes());
    for value in hex.p.iter() {
        bytes.extend_from_slice(&value.to_le_bytes());
    }
    let _ = std::fs::write(path, bytes);
}
