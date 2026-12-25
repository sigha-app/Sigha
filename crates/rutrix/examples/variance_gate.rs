//! Choosing the ladder's level by how spread the row is rather than by whether the key exists:
//! step down to the shorter key when the row's variance or entropy is above a threshold. The
//! threshold is swept over the observed quantiles, and every point is reported in bits and in
//! accuracy, with the fixed ladder as the reference.
//!
//! Run: `cargo run --release --example variance_gate`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

const POLY: u64 = 257;

fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

fn cost_of(count: u32, total: u32, prior: f64) -> f64 {
    -((f64::from(count) + prior) / (f64::from(total) + 1.0)).max(1e-12).log2()
}

/// The row as a distribution over symbols: its entropy in bits and the variance of its symbol
/// index, and the symbol it favours once the prior is added.
fn shape(row: &[(u8, u32)], unigram: &[f64], vocab: usize) -> (f64, f64, usize, u32) {
    let total: u32 = row.iter().map(|(_, count)| *count).sum();
    let mut entropy = 0f64;
    let mut mean = 0f64;
    for (seen, count) in row {
        let p = f64::from(*count) / f64::from(total);
        entropy -= p * p.max(1e-12).log2();
        mean += p * f64::from(*seen);
    }
    let mut variance = 0f64;
    for (seen, count) in row {
        let p = f64::from(*count) / f64::from(total);
        let gap = f64::from(*seen) - mean;
        variance += p * gap * gap;
    }
    let mut best = f64::INFINITY;
    let mut pick = usize::MAX;
    for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
        let seen = row
            .iter()
            .find(|(seen, _)| usize::from(*seen) == symbol)
            .map(|(_, count)| *count)
            .unwrap_or(0);
        let cost = cost_of(seen, total, *prior);
        if cost < best {
            best = cost;
            pick = symbol;
        }
    }
    (entropy, variance, pick, total)
}

fn quantile(sorted: &[f64], share: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let at = ((sorted.len() - 1) as f64 * share).round() as usize;
    sorted[at]
}

fn main() {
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
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();

    let lengths = [3usize, 2, 1];
    let mut tables: Vec<std::collections::HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for length in lengths {
        let mut table: std::collections::HashMap<u64, Vec<(u8, u32)>> =
            std::collections::HashMap::new();
        for position in length..train.len() {
            let row = table.entry(poly_key(&train[position - length..position])).or_default();
            let symbol = train[position];
            match row.iter_mut().find(|(seen, _)| *seen == symbol) {
                Some((_, count)) => *count += 1,
                None => row.push((symbol, 1)),
            }
        }
        tables.push(table);
    }

    // one pass: the top level's shape, and the ladder's own answer on the same position
    struct Point {
        entropy: f64,
        variance: f64,
        /// the cost and the pick at each level that has a row, top first
        levels: Vec<(f64, usize)>,
        target: usize,
    }
    let mut points: Vec<Point> = Vec::new();
    let mut per_level = [(0usize, 0usize, 0f64, 0f64); 3];
    let mut ladder_nll = 0f64;
    let mut ladder_hits = 0usize;
    for position in (16..test.len()).step_by(4) {
        let target = usize::from(test[position]);
        let mut levels: Vec<(f64, usize)> = Vec::new();
        let mut top_shape = (0f64, 0f64);
        for (at, length) in lengths.iter().enumerate() {
            let Some(row) = tables[at].get(&poly_key(&test[position - length..position])) else {
                continue;
            };
            let (entropy, variance, pick, total) = shape(row, &unigram, vocab);
            let count = row
                .iter()
                .find(|(seen, _)| usize::from(*seen) == target)
                .map(|(_, count)| *count)
                .unwrap_or(0);
            let cost = cost_of(count, total, unigram[target]);
            if levels.is_empty() {
                top_shape = (entropy, variance);
                let hit = usize::from(pick == target);
                per_level[at].0 += 1;
                per_level[at].1 += hit;
                per_level[at].2 += variance;
                per_level[at].3 += entropy;
            }
            levels.push((cost, pick));
        }
        if levels.is_empty() {
            // no row at any level: the ladder sends this to the model, which it never reached
            let cost = -unigram[target].max(1e-12).log2();
            levels.push((cost, 0));
        }
        ladder_nll += levels[0].0;
        if levels[0].1 == target {
            ladder_hits += 1;
        }
        points.push(Point { entropy: top_shape.0, variance: top_shape.1, levels, target });
    }
    let positions = points.len();

    println!("SPLIT|arabic_test.txt, every fourth position, {positions} positions|train arabic_train.txt|measured");
    println!(
        "CONTROL|fixed ladder|{:.4} bits|{:.2}% accuracy|measured",
        ladder_nll / positions as f64,
        100.0 * ladder_hits as f64 / positions as f64
    );
    for (at, length) in lengths.iter().enumerate() {
        let (seen, hits, variance, entropy) = per_level[at];
        if seen == 0 {
            continue;
        }
        println!(
            "LEVEL|{length} symbols|{seen} positions|mode accuracy {:.2}%|mean variance {:.2}|mean entropy {:.3} bits|measured",
            100.0 * hits as f64 / seen as f64,
            variance / seen as f64,
            entropy / seen as f64
        );
    }

    // the sweep: step down when the top row's spread is above the threshold
    for (label, pick_shape) in [
        ("ENTROPY", 0usize),
        ("VARIANCE", 1usize),
    ] {
        let mut values: Vec<f64> = points
            .iter()
            .map(|point| if pick_shape == 0 { point.entropy } else { point.variance })
            .collect();
        values.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
        for share in [0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9] {
            let tau = quantile(&values, share);
            let mut nll = 0f64;
            let mut hits = 0usize;
            let mut stepped = 0usize;
            for point in &points {
                let spread = if pick_shape == 0 { point.entropy } else { point.variance };
                // only the top level's spread is known, so the step is decided once
                let at = usize::from(spread > tau && point.levels.len() > 1);
                stepped += at;
                let (cost, pick) = point.levels[at];
                nll += cost;
                if pick == point.target {
                    hits += 1;
                }
            }
            println!(
                "{label}|tau {tau:.3}|stepped down {stepped} positions ({:.1}%)|{:.4} bits|{:.2}% accuracy|measured",
                100.0 * stepped as f64 / positions as f64,
                nll / positions as f64,
                100.0 * hits as f64 / positions as f64
            );
        }
    }
}
