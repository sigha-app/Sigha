//! Do the primes carry signal about this text? Prime structure of the previous letter, read
//! straight into the next letter by linear algebra, with nothing learned by search.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

fn is_prime(value: usize) -> bool {
    if value < 2 {
        return false;
    }
    let mut divisor = 2usize;
    while divisor * divisor <= value {
        if value.is_multiple_of(divisor) {
            return false;
        }
        divisor += 1;
    }
    true
}

fn gap_below(value: usize) -> f32 {
    let mut step = 0usize;
    while step < value && !is_prime(value - step) {
        step += 1;
    }
    step as f32
}

fn gap_above(value: usize) -> f32 {
    let mut step = 0usize;
    while !is_prime(value + step) && step < 4096 {
        step += 1;
    }
    step as f32
}

fn features(value: usize) -> Vec<f32> {
    vec![
        1.0,
        if is_prime(value) { 1.0 } else { 0.0 },
        if is_prime(value + 1) { 1.0 } else { 0.0 },
        if is_prime(value.saturating_sub(1)) { 1.0 } else { 0.0 },
        gap_below(value),
        gap_above(value),
        (value % 2) as f32,
        (value % 3) as f32,
        (value % 5) as f32,
        (value % 7) as f32,
        (value % 11) as f32,
        ((value as f32) + 1.0).ln(),
    ]
}

/// Solve `a x = b` for a small symmetric `a`, by elimination with partial pivoting.
fn solve(a: &mut [Vec<f64>], b: &mut [Vec<f64>]) -> Vec<Vec<f64>> {
    let n = a.len();
    let m = b[0].len();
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
        for value in b[col].iter_mut().take(m) {
            *value /= scale;
        }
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
            for slot in 0..m {
                b[row][slot] -= factor * b[col][slot];
            }
        }
    }
    b.to_vec()
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let n = alphabet.len();

    // the unigram, the floor every arm is judged against
    let mut tally = vec![0f64; 256];
    for token in &train {
        tally[usize::from(*token)] += 1.0;
    }
    let all: f64 = tally.iter().sum();
    let unigram: Vec<f64> = tally.iter().map(|c| (c + 0.5) / (all + 0.5 * 256.0)).collect();
    let mut unigram_nll = 0f64;
    for position in 1..test.len() {
        unigram_nll -= unigram[usize::from(test[position])].log2();
    }
    let unigram_bits = unigram_nll / (test.len() - 1) as f64;

    // every prime feature on its own, read as a conditional by counting: a diagnostic, not the model
    let names = ["bias", "is prime", "is prime+1", "is prime-1", "gap below", "gap above", "mod 2", "mod 3", "mod 5", "mod 7", "mod 11", "log"];
    let mut best = (0usize, f64::INFINITY);
    let mut alone = Vec::new();
    for (feature, _) in names.iter().enumerate().skip(1) {
        let mut counts: std::collections::HashMap<(i64, usize), f64> = std::collections::HashMap::new();
        let mut contexts: std::collections::HashMap<i64, f64> = std::collections::HashMap::new();
        for position in 1..train.len() {
            let key = (features(usize::from(train[position - 1]))[feature] * 8.0).round() as i64;
            *counts.entry((key, usize::from(train[position]))).or_insert(0.0) += 1.0;
            *contexts.entry(key).or_insert(0.0) += 1.0;
        }
        let mut nll = 0f64;
        for position in 1..test.len() {
            let key = (features(usize::from(test[position - 1]))[feature] * 8.0).round() as i64;
            let seen = counts.get(&(key, usize::from(test[position]))).copied().unwrap_or(0.0);
            let total = contexts.get(&key).copied().unwrap_or(0.0);
            let p = (seen + unigram[usize::from(test[position])]) / (total + 1.0);
            nll -= p.max(1e-12).log2();
        }
        let bits = nll / (test.len() - 1) as f64;
        alone.push((names[feature], bits));
        if bits < best.1 {
            best = (feature, bits);
        }
    }
    println!("# unigram alone {unigram_bits:.4} bits a character");
    for (name, bits) in &alone {
        println!("  one feature only, {name:<12} {bits:.4}");
    }
    println!("# the best single feature is {} at {:.4}", names[best.0], best.1);

    // all of them together, fit by a ridge solve and read as a softmax. The features are put on
    // one scale first, or the largest one carries the fit on its own.
    let width = features(0).len();
    let mut mean = vec![0f64; width];
    let mut deviation = vec![0f64; width];
    for position in 1..train.len() {
        let phi = features(usize::from(train[position - 1]));
        for (a, slot) in mean.iter_mut().enumerate().skip(1).take(width - 1) {
            *slot += f64::from(phi[a]);
        }
    }
    for slot in mean.iter_mut().skip(1).take(width - 1) {
        *slot /= (train.len() - 1) as f64;
    }
    for position in 1..train.len() {
        let phi = features(usize::from(train[position - 1]));
        for (a, slot) in deviation.iter_mut().enumerate().skip(1).take(width - 1) {
            let d = f64::from(phi[a]) - mean[a];
            *slot += d * d;
        }
    }
    for slot in deviation.iter_mut().skip(1).take(width - 1) {
        *slot = (*slot / (train.len() - 1) as f64).sqrt().max(1e-6);
    }
    let standard = |value: usize| -> Vec<f32> {
        let phi = features(value);
        let mut out = vec![1f32; width];
        for (a, slot) in out.iter_mut().enumerate().skip(1).take(width - 1) {
            *slot = ((f64::from(phi[a]) - mean[a]) / deviation[a]) as f32;
        }
        out
    };
    let mut gram = vec![vec![0f64; width]; width];
    let mut right = vec![vec![0f64; n]; width];
    for position in 1..train.len() {
        let phi = standard(usize::from(train[position - 1]));
        let target = usize::from(train[position]);
        for (a, row) in gram.iter_mut().enumerate().take(width) {
            for (b, slot) in row.iter_mut().enumerate().take(width) {
                *slot += f64::from(phi[a]) * f64::from(phi[b]);
            }
            right[a][target] += f64::from(phi[a]);
        }
    }
    for (a, row) in gram.iter_mut().enumerate().take(width) {
        row[a] += 1.0;
    }
    let weights = solve(&mut gram, &mut right);
    // the squared-error fit is not a probability fit, so its scale is searched on a slice of the
    // training text before it is judged
    let mut best_temperature = (1.0f64, f64::INFINITY);
    for temperature in [0.02f64, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0] {
        let mut nll = 0f64;
        let mut scored = 0usize;
        for position in 1..(train.len()).min(40000) {
            let phi = standard(usize::from(train[position - 1]));
            let mut scores = vec![0f64; n];
            for token in 0..n {
                let mut sum = 0f64;
                for a in 0..width {
                    sum += f64::from(phi[a]) * weights[a][token];
                }
                scores[token] = sum * temperature;
            }
            let top = scores.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
            let exp: Vec<f64> = scores.iter().map(|s| (s - top).exp()).collect();
            let total: f64 = exp.iter().sum();
            nll -= (exp[usize::from(train[position])] / total).max(1e-12).log2();
            scored += 1;
        }
        let bits = nll / scored as f64;
        if bits < best_temperature.1 {
            best_temperature = (temperature, bits);
        }
    }
    let temperature = best_temperature.0;
    let mut nll = 0f64;
    let mut right_count = 0usize;
    for position in 1..test.len() {
        let phi = standard(usize::from(test[position - 1]));
        let mut scores = vec![0f64; n];
        for token in 0..n {
            let mut sum = 0f64;
            for a in 0..width {
                sum += f64::from(phi[a]) * weights[a][token];
            }
            scores[token] = sum;
        }
        let mut best_token = 0usize;
        for token in 1..n {
            if scores[token] > scores[best_token] {
                best_token = token;
            }
        }
        let top = scores.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let exp: Vec<f64> = scores.iter().map(|s| ((s - top) * temperature).exp()).collect();
        let total: f64 = exp.iter().sum();
        let target = usize::from(test[position]);
        nll -= (exp[target] / total).max(1e-12).log2();
        if best_token == target {
            right_count += 1;
        }
    }
    let bits = nll / (test.len() - 1) as f64;
    println!("# temperature {temperature} chosen on the training text, {:.4} bits there", best_temperature.1);
    println!("RESULT|prime features {width}|unigram {unigram_bits:.4}|best single {:.4}|all together {bits:.4}|accuracy {:.2}%",
        best.1,
        100.0 * right_count as f64 / (test.len() - 1) as f64);
}
