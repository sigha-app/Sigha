//! The weight is the Gram determinant, and it comes apart into two states of size d and d squared.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashSet;

use rutrix::letters::Alphabet;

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

fn main() {
    let label = std::env::args().nth(1).unwrap_or_else(|| "web".into());
    let d: usize = std::env::args().nth(2).and_then(|a| a.parse().ok()).unwrap_or(8);
    let width: usize = std::env::args().nth(3).and_then(|a| a.parse().ok()).unwrap_or(4);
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

    let mut code = vec![vec![0i64; d]; 256];
    for (letter, row) in code.iter_mut().enumerate() {
        for (slot, cell) in row.iter_mut().enumerate() {
            *cell = ((letter as i64 * (slot as i64 + 3)) % 11) - 5;
        }
    }
    let vector = |slice: &[u8]| -> Vec<i64> {
        let mut v = vec![0i64; d];
        for token in slice {
            for slot in 0..d {
                v[slot] += code[usize::from(*token)][slot];
            }
        }
        v
    };

    // the two states the determinant comes apart into
    let mut one = vec![0i64; classes];
    let mut two = vec![vec![0i64; classes]; d * d];
    for position in width..train.len() - 1 {
        let k = vector(&train[position - width..position]);
        let norm: i64 = k.iter().map(|x| x * x).sum();
        let next = usize::from(train[position]);
        one[next] += norm;
        for a in 0..d {
            for b in 0..d {
                two[a * d + b][next] += k[a] * k[b];
            }
        }
    }

    let read = |slice: &[u8]| -> usize {
        let q = vector(slice);
        let qnorm: i64 = q.iter().map(|x| x * x).sum();
        let mut best = 0usize;
        let mut best_score = i64::MIN;
        for class in 0..classes {
            let mut score = qnorm * one[class];
            for a in 0..d {
                for b in 0..d {
                    score -= q[a] * q[b] * two[a * d + b][class];
                }
            }
            if score > best_score {
                best_score = score;
                best = class;
            }
        }
        best
    };

    let mut right = 0usize;
    let mut total = 0usize;
    for position in width..test.len() - 1 {
        if read(&test[position - width..position]) == usize::from(test[position]) {
            right += 1;
        }
        total += 1;
    }
    println!("{label} d {d} width {width}, determinant weight: {right}/{total} = {:.2}%, state {} numbers", 100.0 * right as f64 / total as f64, d + d * d);

    for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
        let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
        while window.len() < width {
            window.insert(0, 0);
        }
        let mut written: Vec<u8> = Vec::new();
        for _ in 0..600 {
            let token = read(&window[window.len() - width..]) as u8;
            written.push(token);
            window.push(token);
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
        println!("  raw {}", &text[..text.char_indices().nth(90).map(|(i, _)| i).unwrap_or(text.len())]);
    }
}
