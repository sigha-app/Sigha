//! A fixed-size state that carries a distribution, steps inside itself before answering, and is
//! read out as its mean. Bits in, bits out.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let d: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(16);
    let latent: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(2);

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let to_bits = |symbols: &[u8]| -> Vec<u8> {
        let mut out = Vec::with_capacity(symbols.len() * 8);
        for symbol in symbols {
            for shift in (0..8).rev() {
                out.push((symbol >> shift) & 1);
            }
        }
        out
    };
    let train = to_bits(&alphabet.encode(&train_letters));
    let test = to_bits(&alphabet.encode(&test_letters));

    // the dynamics are fixed: the state is a distribution, and only its mean is learned from
    let mut seed = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut dynamics = vec![0f32; d * d];
    for value in dynamics.iter_mut() {
        *value = ((next() >> 33) as f32 / (1u64 << 31) as f32 - 0.5) * 0.6;
    }
    let mut enter = vec![0f32; d];
    for value in enter.iter_mut() {
        *value = ((next() >> 33) as f32 / (1u64 << 31) as f32 - 0.5) * 2.0;
    }
    let beta = 0.2f32;

    // walk a bit stream, keeping a mean and a variance, and record the features at each step
    let walk = |stream: &[u8], collect: bool| -> (Vec<Vec<f32>>, Vec<u8>, f64, f64) {
        let mut mean = vec![0f32; d];
        let mut variance = vec![0f32; d];
        let mut features: Vec<Vec<f32>> = Vec::new();
        let mut targets: Vec<u8> = Vec::new();
        let mut spread_sum = 0f64;
        for position in 0..stream.len() {
            let bit = stream[position];
            // the update: the state takes the bit in
            let mut updated = vec![0f32; d];
            for row in 0..d {
                let mut sum = enter[row] * if bit == 1 { 1.0 } else { -1.0 };
                for col in 0..d {
                    sum += dynamics[row * d + col] * mean[col];
                }
                updated[row] = sum.tanh();
            }
            // the latent steps: the state moves on its own, with no input
            for _ in 0..latent {
                let mut again = vec![0f32; d];
                for row in 0..d {
                    let mut sum = 0f32;
                    for col in 0..d {
                        sum += dynamics[row * d + col] * updated[col];
                    }
                    again[row] = sum.tanh();
                }
                updated = again;
            }
            // the distribution follows how far the mean moved
            let mut spread = 0f64;
            for row in 0..d {
                let step = updated[row] - mean[row];
                variance[row] = (1.0 - beta) * variance[row] + beta * step * step;
                spread += f64::from(variance[row]);
            }
            spread_sum += spread / d as f64;
            mean = updated;
            if collect && position + 1 < stream.len() {
                let mut row = mean.clone();
                row.extend(variance.iter().map(|v| (*v + 1e-6).ln()));
                row.push(1.0);
                features.push(row);
                targets.push(stream[position + 1]);
            }
        }
        (features, targets, spread_sum / stream.len() as f64, 0.0)
    };

    let (train_features, train_targets, _, _) = walk(&train, true);
    let width = train_features.first().map(|r| r.len()).unwrap_or(0);
    // the readout is the mean, fit by a ridge solve on the signed target
    let mut gram = vec![vec![0f64; width]; width];
    let mut right = vec![0f64; width];
    for (row, target) in train_features.iter().zip(train_targets.iter()) {
        let signed = if *target == 1 { 1.0f64 } else { -1.0 };
        for (a, line) in gram.iter_mut().enumerate().take(width) {
            for (b, slot) in line.iter_mut().enumerate().take(width) {
                *slot += f64::from(row[a]) * f64::from(row[b]);
            }
            right[a] += f64::from(row[a]) * signed;
        }
    }
    for (a, line) in gram.iter_mut().enumerate().take(width) {
        line[a] += 1e-3;
    }
    let weights = eliminate(&mut gram, &mut right);

    let (test_features, test_targets, spread, _) = walk(&test, true);
    // a temperature, chosen on the training text, because a squared fit is not a probability fit
    let mut best = (1.0f64, f64::INFINITY);
    for temperature in [0.5f64, 1.0, 2.0, 4.0, 8.0] {
        let mut nll = 0f64;
        for (row, target) in train_features.iter().zip(train_targets.iter()).take(200000) {
            let mut sum = 0f64;
            for a in 0..width {
                sum += f64::from(row[a]) * weights[a];
            }
            let p = 1.0 / (1.0 + (-(sum * temperature)).exp());
            let q = if *target == 1 { p } else { 1.0 - p };
            nll -= q.max(1e-12).log2();
        }
        let bits = nll / train_features.len().min(200000) as f64;
        if bits < best.1 {
            best = (temperature, bits);
        }
    }
    let temperature = best.0;
    let mut nll = 0f64;
    let mut right_count = 0usize;
    let mut ones = 0usize;
    for (row, target) in test_features.iter().zip(test_targets.iter()) {
        let mut sum = 0f64;
        for a in 0..width {
            sum += f64::from(row[a]) * weights[a];
        }
        let p = 1.0 / (1.0 + (-(sum * temperature)).exp());
        let q = if *target == 1 { p } else { 1.0 - p };
        nll -= q.max(1e-12).log2();
        if (p > 0.5) == (*target == 1) {
            right_count += 1;
        }
        if p > 0.5 {
            ones += 1;
        }
    }
    let bits_per_bit = nll / test_features.len() as f64;
    // the floor: the training share of ones, predicted always
    let share = train_targets.iter().filter(|t| **t == 1).count() as f64 / train_targets.len() as f64;
    let floor = -(share.log2() * share + (1.0 - share).log2() * (1.0 - share));
    println!("RESULT|d {d}|latent {latent}|state bytes {}|bits a bit {bits_per_bit:.4}|bits a character {:.4}|accuracy {:.2}%|always-the-majority {floor:.4} bits a bit|the readout says one {:.2}% of the time|state spread {spread:.6}",
        d * 2 * 4,
        bits_per_bit * 8.0,
        100.0 * right_count as f64 / test_features.len() as f64,
        100.0 * ones as f64 / test_features.len() as f64);
}

fn eliminate(a: &mut [Vec<f64>], b: &mut [f64]) -> Vec<f64> {
    let n = a.len();
    for col in 0..n {
        let mut pivot = col;
        for row in col + 1..n {
            if a[row][col].abs() > a[pivot][col].abs() {
                pivot = row;
            }
        }
        a.swap(col, pivot);
        b.swap(col, pivot);
        let scale = a[col][col];
        if scale.abs() < 1e-12 {
            continue;
        }
        for value in a[col].iter_mut().skip(col).take(n - col) {
            *value /= scale;
        }
        b[col] /= scale;
        for row in 0..n {
            if row == col {
                continue;
            }
            let factor = a[row][col];
            if factor == 0.0 {
                continue;
            }
            for slot in col..n {
                a[row][slot] -= factor * a[col][slot];
            }
            b[row] -= factor * b[col];
        }
    }
    b.to_vec()
}
