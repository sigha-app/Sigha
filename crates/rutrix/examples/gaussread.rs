//! The readout head solved by Gauss instead of walked by a gradient.
//!
//! Everything except the bucket head is frozen: the same checkpoint, the same states. The head is a
//! linear map from a state of D to BUCKETS logits, so with the states fixed it is one linear system,
//! and modulo 65521 - a field - Gauss solves it exactly in a known number of steps. The question is
//! whether the exact solution is the one that reads fewer bits, because the loss is a softmax and
//! Gauss minimises squared error instead.

use rutrix::hex::{BUCKETS, Hex, V, WINDOW};
use rutrix::letters::Alphabet;

const MOD: i64 = 65521;

fn main() {
    let d: usize = std::env::var("D").ok().and_then(|v| v.parse().ok()).unwrap_or(264);
    let floors: usize = std::env::var("FLOORS").ok().and_then(|v| v.parse().ok()).unwrap_or(7);
    let steps: usize = std::env::var("STEPS").ok().and_then(|v| v.parse().ok()).unwrap_or(500);
    let positions: usize = std::env::var("FIT_POS").ok().and_then(|v| v.parse().ok()).unwrap_or(1500);
    let seed: u64 = 99;
    let train_text = std::fs::read_to_string("/downloads/arabic_train-98ded7d1.txt").expect("train");
    let test_text = std::fs::read_to_string("/downloads/arabic_test-7c1e1cf0.txt").expect("test");
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let alphabet = Alphabet::from(&letters(&train_text));
    let train = alphabet.encode(&letters(&train_text));
    let test = alphabet.encode(&letters(&test_text));
    let mut counts = [0u32; V];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let mut order: Vec<(u32, u8)> = (0..V).map(|s| (counts[s], s as u8)).collect();
    order.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    let order: Vec<u8> = order.into_iter().filter(|(c, _)| *c > 0).map(|(_, s)| s).collect();
    let mut hex = Hex::new(seed, d, V, floors, &order);
    let span = train.len() - WINDOW - 2;
    let rate = 1e-4f32;
    for step in 1..=steps {
        let draw = seed
            .wrapping_add((step as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let at = (draw >> 33) as usize % span;
        hex.loss_and_grad(&train[at..at + WINDOW], train[at + WINDOW]);
        hex.apply(rate);
    }
    let test_positions: Vec<usize> = (WINDOW..WINDOW + 512).collect();
    let (before, _) = hex.eval(&test, &test_positions);

    // the normal equations: A = sum h h^T, B = sum h * onehot(bucket of the target)
    let mut a = vec![vec![0i64; d]; d];
    let mut b = vec![vec![0i64; BUCKETS]; d];
    let mut fitted = 0usize;
    let mut at = WINDOW;
    while at + WINDOW + 1 < train.len() && fitted < positions {
        let target = train[at + WINDOW];
        hex.loss_and_grad(&train[at..at + WINDOW], target);
        let bucket = usize::from(hex.bucket_of[usize::from(target)]);
        if bucket < BUCKETS {
            let h: Vec<i64> =
                hex.last_top.iter().map(|v| (f64::from(*v) * 1e4).round() as i64).collect();
            for i in 0..d {
                let hi = h[i].rem_euclid(MOD);
                b[i][bucket] = (b[i][bucket] + hi) % MOD;
                for j in 0..d {
                    a[i][j] = (a[i][j] + hi * h[j].rem_euclid(MOD)) % MOD;
                }
            }
            fitted += 1;
        }
        at += 37;
    }
    // Gauss with partial pivoting on the augmented system
    let started = std::time::Instant::now();
    for column in 0..d {
        let pivot = (column..d).max_by_key(|row| a[*row][column]).unwrap_or(column);
        if a[pivot][column] % MOD == 0 {
            continue;
        }
        a.swap(column, pivot);
        b.swap(column, pivot);
        let inverse = mod_pow(a[column][column], MOD - 2);
        for value in a[column][column..d].iter_mut() {
            *value = *value * inverse % MOD;
        }
        for value in b[column].iter_mut() {
            *value = *value * inverse % MOD;
        }
        for row in 0..d {
            if row == column {
                continue;
            }
            let factor = a[row][column];
            if factor == 0 {
                continue;
            }
            for j in column..d {
                a[row][j] = (a[row][j] - factor * a[column][j]).rem_euclid(MOD);
            }
            for j in 0..BUCKETS {
                b[row][j] = (b[row][j] - factor * b[column][j]).rem_euclid(MOD);
            }
        }
    }
    let solve_ms = started.elapsed().as_secs_f64() * 1000.0;

    // write the solved head into the model and read the same positions again
    let head = hex.layout.bucket_head;
    for lane in 0..d {
        for index in 0..BUCKETS {
            // the solved value is a probability of the bucket, so the logit is its logarithm: the
            // exact least squares solution is on the wrong scale until it is read as one
            let probability = (b[lane][index] as f32 / MOD as f32).clamp(1e-6, 1.0);
            hex.p[head + lane * BUCKETS + index] = probability.ln() * 0.05;
        }
    }
    let (after, _) = hex.eval(&test, &test_positions);
    println!(
        "GAUSS|{fitted} positions|D {d}|{steps} steps trained|before {before:.4} bits|after {after:.4} bits|solve {solve_ms:.1} ms|measured"
    );
}

fn mod_pow(base: i64, power: i64) -> i64 {
    let mut result = 1i64;
    let mut base = base.rem_euclid(MOD);
    let mut power = power;
    while power > 0 {
        if power & 1 == 1 {
            result = result * base % MOD;
        }
        base = base * base % MOD;
        power >>= 1;
    }
    result
}
