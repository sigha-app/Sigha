//! The class is z mod d in the Eisenstein integers, and N(d) is how many classes there are.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::letters::{Alphabet, LetterLadder};

const WIDTH: usize = 6;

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

/// z as one number: the window read in the alphabet's base.
fn value(window: &[u8], base: u64) -> i64 {
    let mut total = 0i64;
    for token in window {
        total = total * base as i64 + i64::from(*token);
    }
    total
}

/// z mod d, where d = a + b w and w^2 = -1 - w.
fn class(z: i64, a: i64, b: i64) -> u64 {
    let norm = a * a - a * b + b * b;
    // the quotient, rounded
    let real = z * (a - b);
    let imag = -z * b;
    let u = (real as f64 / norm as f64).round() as i64;
    let v = (imag as f64 / norm as f64).round() as i64;
    // the remainder z - d (u + v w)
    let re = z - a * u + b * v;
    let im = b * v - a * v - b * u;
    let mut key = (re as u64 & 0xffff_ffff) << 32;
    key |= im as u64 & 0xffff_ffff;
    key
}

fn main() {
    let label = std::env::args().nth(1).unwrap_or_else(|| "web".into());
    let (train_path, test_path) = if label == "quran" {
        ("/downloads/quran_train.txt", "/downloads/quran_test.txt")
    } else {
        ("/downloads/arabic_train.txt", "/downloads/arabic_test.txt")
    };
    let train_raw = std::fs::read(train_path).expect("train");
    let test_raw = std::fs::read(test_path).expect("test");
    let train: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train);
    let train = alphabet.encode(&train);
    let test = alphabet.encode(&test);
    let base = alphabet.len() as u64;

    // d chosen so that N(d) is near the number of windows, then a hundred times smaller, then a
    // thousand times smaller
    let targets: [(&str, i64, i64); 4] = if label == "quran" {
        [("N(d) 3,998,001", 2000, 1), ("N(d) 383,781", 620, 1), ("N(d) 993", 32, 1), ("N(d) 91", 10, 1)]
    } else {
        [("N(d) 3,998,001", 2000, 1), ("N(d) 220,431", 470, 1), ("N(d) 993", 32, 1), ("N(d) 91", 10, 1)]
    };

    {
        let exact = LetterLadder::build(&train, &[WIDTH]);
        let mut right = 0usize;
        let mut total = 0usize;
        for position in WIDTH..test.len() {
            if exact.read(&test[position - WIDTH..position]) == test[position] {
                right += 1;
            }
            total += 1;
        }
        println!("{label}, the exact six-window, no class: {right}/{total} = {:.2}%", 100.0 * right as f64 / total as f64);
    }

    for (name, a, b) in targets {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in WIDTH..train.len() {
            let cell = table.entry(class(value(&train[position - WIDTH..position], base), a, b)).or_default();
            let next = train[position];
            match cell.iter_mut().find(|(token, _)| *token == next) {
                Some((_, times)) => *times += 1,
                None => cell.push((next, 1)),
            }
        }
        let read = |window: &[u8]| -> u8 {
            match table.get(&class(value(window, base), a, b)) {
                Some(cell) => cell.iter().max_by_key(|(_, times)| *times).map(|(t, _)| *t).unwrap_or(0),
                None => 0,
            }
        };
        let mut right = 0usize;
        let mut total = 0usize;
        for position in WIDTH..test.len() {
            if read(&test[position - WIDTH..position]) == test[position] {
                right += 1;
            }
            total += 1;
        }
        println!("{label}, {name}: {right}/{total} = {:.2}%, {} cells used for {} windows", 100.0 * right as f64 / total as f64, table.len(), train.len() - WIDTH);

        for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
            let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
            while window.len() < WIDTH {
                window.insert(0, 0);
            }
            let mut written: Vec<u8> = Vec::new();
            for _ in 0..600 {
                let token = read(&window);
                written.push(token);
                window.push(token);
                window.remove(0);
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
            if seed.starts_with("أعلنت") {
                println!("  raw {}", &text[..text.char_indices().nth(100).map(|(i, _)| i).unwrap_or(text.len())]);
            }
        }
    }
}
