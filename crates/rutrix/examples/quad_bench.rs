//! Attention with the quadratic form: phi(k) = (1, k, k (x) k), the state accumulated as integers.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashSet;

use rutrix::letters::Alphabet;

/// An Eisenstein integer a + b w, with w^2 = -1 - w.
#[derive(Clone, Copy, Default)]
struct Eis {
    re: i64,
    im: i64,
}

fn mul(a: Eis, b: Eis) -> Eis {
    Eis { re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re - a.im * b.im }
}

fn add(a: Eis, b: Eis) -> Eis {
    Eis { re: a.re + b.re, im: a.im + b.im }
}

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn grams(text: &[u8], n: usize) -> HashSet<u64> {
    text.windows(n).map(fold).collect()
}

fn longest_match(written: &[u8], corpus: &[u8]) -> usize {
    let (mut low, mut high, mut best) = (1usize, written.len(), 0usize);
    while low <= high {
        let middle = (low + high) / 2;
        let seen = grams(corpus, middle);
        if written.windows(middle).any(|window| seen.contains(&fold(window))) {
            best = middle;
            low = middle + 1;
        } else {
            high = middle - 1;
        }
    }
    best
}

/// Every exponent vector of total degree at most `degree` over `d` variables.
fn monomials(d: usize, degree: usize) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut current = vec![0u8; d];
    fn walk(slot: usize, left: usize, d: usize, current: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if slot == d {
            out.push(current.clone());
            return;
        }
        for take in 0..=left {
            current[slot] = take as u8;
            walk(slot + 1, left - take, d, current, out);
        }
        current[slot] = 0;
    }
    walk(0, degree, d, &mut current, &mut out);
    out
}

fn main() {
    let label = std::env::args().nth(1).unwrap_or_else(|| "web".into());
    let d: usize = std::env::args().nth(2).and_then(|a| a.parse().ok()).unwrap_or(6);
    let degree: usize = std::env::args().nth(3).and_then(|a| a.parse().ok()).unwrap_or(2);
    let (train_path, test_path) = if label == "quran" {
        ("/downloads/quran_train.txt", "/downloads/quran_test.txt")
    } else {
        ("/downloads/arabic_train.txt", "/downloads/arabic_test.txt")
    };
    let train_raw = std::fs::read(train_path).expect("train");
    let test_raw = std::fs::read(test_path).expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let classes = alphabet.len();

    // the projection: every letter becomes a vector of d Eisenstein integers, fixed, no training
    let mut code = vec![vec![Eis::default(); d]; 256];
    for (letter, row) in code.iter_mut().enumerate() {
        for (slot, cell) in row.iter_mut().enumerate() {
            *cell = Eis {
                re: (letter as i64 * (slot as i64 + 3)) % 17 - 8,
                im: (letter as i64 * (slot as i64 + 11)) % 13 - 6,
            };
        }
    }
    let exps = monomials(d, degree);
    let features = exps.len();
    let window = d;

    let key_of = |slice: &[u8]| -> Vec<Eis> {
        let mut k = vec![Eis::default(); d];
        for (position, token) in slice.iter().enumerate() {
            for slot in 0..d {
                let c = code[usize::from(*token)][slot];
                let turn = Eis { re: c.re, im: c.im };
                k[slot] = add(k[slot], if position % 2 == 0 { turn } else { Eis { re: -turn.re, im: -turn.im } });
            }
        }
        k
    };
    let phi = |k: &[Eis]| -> Vec<Eis> {
        let mut out = vec![Eis::default(); features];
        for (slot, exponent) in exps.iter().enumerate() {
            let mut value = Eis { re: 1, im: 0 };
            for (variable, power) in exponent.iter().enumerate() {
                for _ in 0..*power {
                    value = mul(value, k[variable]);
                }
            }
            out[slot] = value;
        }
        out
    };

    // the state: A[feature][class] and D[feature], accumulated over the stream
    let mut a = vec![vec![0i64; classes]; features];
    let mut den = vec![0i64; features];
    for position in window..train.len() - 1 {
        let k = key_of(&train[position - window..position]);
        let f = phi(&k);
        let next = usize::from(train[position]);
        for slot in 0..features {
            den[slot] += f[slot].re;
            a[slot][next] += f[slot].re;
        }
    }
    let cells = features * classes;

    let read = |slice: &[u8]| -> usize {
        let k = key_of(slice);
        let f = phi(&k);
        let mut best = 0usize;
        let mut best_score = i64::MIN;
        let best_den = 1i64;
        for (class, column) in (0..classes).map(|class| (class, class)) {
            let mut score = 0i64;
            for (slot, feature) in f.iter().enumerate().take(features) {
                score += feature.re * a[slot][column];
            }
            if score * best_den > best_score {
                best_score = score;
                best = class;
            }
        }
        let _ = best_den;
        best
    };

    let mut right = 0usize;
    let mut total = 0usize;
    for position in window..test.len() - 1 {
        if read(&test[position - window..position]) == usize::from(test[position]) {
            right += 1;
        }
        total += 1;
    }
    println!("{label} d {d} degree {degree}: {right}/{total} = {:.2}%, {features} features, {cells} state cells", 100.0 * right as f64 / total as f64);

    for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
        let mut window_bytes: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
        while window_bytes.len() < window {
            window_bytes.insert(0, 0);
        }
        let mut written: Vec<u8> = Vec::new();
        for _ in 0..600 {
            let token = read(&window_bytes[window_bytes.len() - window..]) as u8;
            written.push(token);
            window_bytes.push(token);
        }
        let longest = longest_match(&written, &train);
        let seen12 = grams(&train, 12);
        let found = written.windows(12).filter(|w| seen12.contains(&fold(w))).count();
        let mut period = 0usize;
        for p in 1..=64 {
            let mut start = written.len();
            while start > p && written[start - 1] == written[start - 1 - p] {
                start -= 1;
            }
            if written.len() - start >= 24 && written.len() - start >= 3 * p {
                period = p;
                break;
            }
        }
        let mut distinct = [false; 256];
        for t in &written {
            distinct[usize::from(*t)] = true;
        }
        let text: String = written.iter().map(|t| char::from_u32(alphabet.tokens[usize::from(*t)]).unwrap_or('?')).collect();
        println!("  seed {seed:?}: longest run {longest}, 12-gram {:.1}%, loop {period}, distinct {}/600", 100.0 * found as f64 / (written.len() - 11) as f64, distinct.iter().filter(|s| **s).count());
        println!("  raw {}", &text[..text.char_indices().nth(110).map(|(i, _)| i).unwrap_or(text.len())]);
    }
    let _ = den;
}
