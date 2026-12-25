//! Attention along the feature axis of a table row: the weights run over the columns of one row,
//! which are the symbols, not over the positions that came before it.
//!
//! The row is the set of symbols that followed a pair in training, a bit each. A layer reweights
//! those bits with a distribution over the row's own axis, and the next layer reweights what the
//! last one left. Depth is the number of reweightings, and the baseline is the same row read with
//! no reweighting at all.
//!
//! Run: `cargo run --release --example table_axis -- <steps>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;
use std::time::Instant;

use rutrix::letters::Alphabet;

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let steps: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(3000);
    // 0: the row as a set, a bit a symbol. 1: the row as the counts it holds.
    let counted = args.get(2).map(|a| a == "counts").unwrap_or(false);

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let vocab = alphabet.len();
    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let total: f64 = train.len() as f64;
    let unigram: Vec<f64> = counts.iter().map(|count| f64::from(*count) / total).collect();

    // one row per pair of symbols: which symbols followed it, and how often
    let mut rows: HashMap<u64, Vec<u32>> = HashMap::new();
    for position in 2..train.len() {
        rows.entry(fold(&train[position - 2..position])).or_insert_with(|| vec![0; vocab])
            [usize::from(train[position])] += 1;
    }
    let empty = vec![0u32; vocab];
    let held: Vec<(u64, u8)> =
        (2..test.len()).map(|position| (fold(&test[position - 2..position]), test[position])).collect();

    // the baseline: the row read as counts, smoothed with the unigram, no reweighting
    let mut plain = 0f64;
    for (key, target) in &held {
        let row = rows.get(key).unwrap_or(&empty);
        let sum: u32 = row.iter().sum();
        plain -= ((f64::from(row[usize::from(*target)]) + unigram[usize::from(*target)])
            / (f64::from(sum) + 1.0))
            .log2();
    }
    println!(
        "BASELINE|the table read with no reweighting|{} positions|{:.4} bits a character|exact: it is the counts",
        held.len(),
        plain / held.len() as f64
    );

    // the same rows, reweighted along their own axis, depth by depth
    for depth in [3usize, 4] {
        let mut bias = vec![0f32; depth * vocab];
        let (mut first, mut second) = (vec![0f32; bias.len()], vec![0f32; bias.len()]);
        let mut state = 0x243f_6a88_85a3_08d3u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let batch = 8usize;
        let started = Instant::now();
        let mut best = (f64::INFINITY, 0usize);
        for step in 1..=steps {
            let progress = step as f32 / steps as f32;
            let warm = (step as f32 / 200.0).min(1.0);
            let schedule = 0.1 + 0.9 * 0.5 * (1.0 + (std::f32::consts::PI * progress).cos());
            let lr = 5e-2 * warm * schedule;
            let mut gradient = vec![0f32; bias.len()];
            for _ in 0..batch {
                let position = 2 + (next() as usize) % (train.len() - 3);
                let key = fold(&train[position - 2..position]);
                let target = usize::from(train[position]);
                let row = rows.get(&key).unwrap_or(&empty);
                // the row as a distribution, reweighted one layer at a time
                let mut weight = vec![0f32; vocab];
                let mut mass = 0f32;
                for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                    if row[symbol] > 0 {
                        mass += if counted { row[symbol] as f32 } else { 1.0 };
                    }
                }
                if mass == 0.0 {
                    continue;
                }
                for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                    weight[symbol] = if row[symbol] > 0 {
                        if counted { row[symbol] as f32 / mass } else { 1.0 / mass }
                    } else {
                        0.0
                    };
                }
                for layer in 0..depth {
                    let mut scores = vec![0f32; vocab];
                    let mut top = f32::NEG_INFINITY;
                    for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                        scores[symbol] = if row[symbol] > 0 {
                            bias[layer * vocab + symbol] + (weight[symbol] + 1e-9).ln()
                        } else {
                            f32::NEG_INFINITY
                        };
                        top = top.max(scores[symbol]);
                    }
                    let mut sum = 0f32;
                    for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                        if scores[symbol] > f32::NEG_INFINITY {
                            scores[symbol] = (scores[symbol] - top).exp();
                            sum += scores[symbol];
                        } else {
                            scores[symbol] = 0.0;
                        }
                    }
                    for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                        weight[symbol] = if row[symbol] > 0 { scores[symbol] / sum } else { 0.0 };
                    }
                }
                let mut probability = weight[target];
                if probability <= 0.0 {
                    probability = 1e-6 * unigram[target] as f32;
                }
                // the gradient of the negative log of that probability, layer by layer
                let mut carried = vec![0f32; vocab];
                for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                    carried[symbol] = if symbol == target { -1.0 / probability } else { 0.0 };
                }
                for layer in (0..depth).rev() {
                    let mut through = vec![0f32; vocab];
                    let mut dot = 0f32;
                    for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                        dot += carried[symbol] * weight[symbol];
                    }
                    for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                        through[symbol] = weight[symbol] * (carried[symbol] - dot);
                        gradient[layer * vocab + symbol] += through[symbol] / batch as f32;
                    }
                    carried = through;
                }
            }
            // Adam, no clipping, with the decay the other arms now use
            let (b1, b2, eps, decay) = (0.9f32, 0.999f32, 1e-8f32, 0.1f32);
            let c1 = 1.0 - b1.powi(step as i32);
            let c2 = 1.0 - b2.powi(step as i32);
            for at in 0..bias.len() {
                first[at] = b1 * first[at] + (1.0 - b1) * gradient[at];
                second[at] = b2 * second[at] + (1.0 - b2) * gradient[at] * gradient[at];
                bias[at] -= lr * ((first[at] / c1) / ((second[at] / c2).sqrt() + eps)
                    + decay * bias[at]);
            }
            if step % 500 == 0 || step == steps {
                let mut nll = 0f64;
                for (key, target) in &held {
                    let row = rows.get(key).unwrap_or(&empty);
                    let mut weight = vec![0f32; vocab];
                    let mut mass = 0f32;
                    for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                        if row[symbol] > 0 {
                            mass += if counted { row[symbol] as f32 } else { 1.0 };
                        }
                    }
                    if mass == 0.0 {
                        nll -= unigram[usize::from(*target)].max(1e-12).log2();
                        continue;
                    }
                    for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                        weight[symbol] = if row[symbol] > 0 {
                            if counted { row[symbol] as f32 / mass } else { 1.0 / mass }
                        } else {
                            0.0
                        };
                    }
                    for layer in 0..depth {
                        let mut scores = vec![0f32; vocab];
                        let mut top = f32::NEG_INFINITY;
                        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                            scores[symbol] = if row[symbol] > 0 {
                                bias[layer * vocab + symbol] + (weight[symbol] + 1e-9).ln()
                            } else {
                                f32::NEG_INFINITY
                            };
                            top = top.max(scores[symbol]);
                        }
                        let mut sum = 0f32;
                        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                            if scores[symbol] > f32::NEG_INFINITY {
                                scores[symbol] = (scores[symbol] - top).exp();
                                sum += scores[symbol];
                            } else {
                                scores[symbol] = 0.0;
                            }
                        }
                        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                            weight[symbol] = if row[symbol] > 0 { scores[symbol] / sum } else { 0.0 };
                        }
                    }
                    let p = f64::from(weight[usize::from(*target)]).max(1e-12);
                    nll -= p.log2();
                }
                let bits = nll / held.len() as f64;
                if bits < best.0 {
                    best = (bits, step);
                }
                println!("CURVE|depth {depth}|step {step}|held out {bits:.4}|best {:.4} at step {}", best.0, best.1);
            }
        }
        let elapsed = started.elapsed().as_secs_f64();
        println!(
            "RESULT|depth {depth}|{}|best {:.4} bits at step {}|{} parameters|{:.0} ns a training step|measured: the weights are trained, the rows are counts",
            if counted { "counted row" } else { "set row" },
            best.0,
            best.1,
            depth * vocab,
            elapsed * 1e9 / steps as f64
        );
    }
}
