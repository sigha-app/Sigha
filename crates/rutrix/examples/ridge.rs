//! The chaotic state, read by an exact linear solve instead of a count.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::letters::Alphabet;

const CELLS: usize = 256;
const FEATURES: usize = 64;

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

fn step(state: &mut [u32; CELLS], symbol: u32) {
    let mut next = [0u32; CELLS];
    for i in 0..CELLS {
        let neighbour = state[(i + 1) % CELLS].rotate_left(7);
        next[i] = state[i]
            .wrapping_mul(1_664_525)
            .wrapping_add(1_013_904_223)
            ^ neighbour
            ^ symbol.wrapping_mul(2_654_435_761);
    }
    *state = next;
}

/// Sixty-four bits of the state, as the features the solve reads.
fn features(state: &[u32; CELLS]) -> [u8; FEATURES] {
    let mut out = [0u8; FEATURES];
    for (slot, bit) in out.iter_mut().enumerate() {
        let word = state[slot * 4];
        *bit = ((word >> 16) & 1) as u8;
    }
    out
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_else(|| "dump".into());
    let label = std::env::args().nth(2).unwrap_or_else(|| "web".into());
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
    let mut state = [0u32; CELLS];
    for (i, slot) in state.iter_mut().enumerate() {
        *slot = (i as u32).wrapping_mul(2_654_435_761).wrapping_add(12345);
    }
    for token in &train {
        step(&mut state, u32::from(*token));
    }

    if mode == "dump" {
        // the training rows, from the same reservoir walked once
        let mut state = [0u32; CELLS];
        for (i, slot) in state.iter_mut().enumerate() {
            *slot = (i as u32).wrapping_mul(2_654_435_761).wrapping_add(12345);
        }
        let mut out: Vec<u8> = Vec::new();
        let mut count = 0u32;
        for position in 0..train.len() {
            step(&mut state, u32::from(train[position]));
            if position + 1 < train.len() {
                out.extend_from_slice(&features(&state));
                out.push(train[position + 1]);
                count += 1;
            }
        }
        std::fs::write("/tmp/ridge_train.bin", &out).expect("write");
        println!("{label}: dumped {count} rows of {FEATURES} features");
        let mut out: Vec<u8> = Vec::new();
        let mut count = 0u32;
        for position in 0..test.len() {
            step(&mut state, u32::from(test[position]));
            if position + 1 < test.len() {
                out.extend_from_slice(&features(&state));
                out.push(test[position + 1]);
                count += 1;
            }
        }
        std::fs::write("/tmp/ridge_test.bin", &out).expect("write");
        println!("{label}: dumped {count} test rows");
        return;
    }

    // read the weights the exact solve produced
    let raw = std::fs::read("/tmp/ridge_w.bin").expect("weights");
    let mut weights = vec![0i64; FEATURES * 256];
    for (slot, chunk) in raw.as_chunks::<8>().0.iter().enumerate() {
        weights[slot] = i64::from_le_bytes(*chunk);
    }
    let read = |state: &[u32; CELLS]| -> u8 {
        let f = features(state);
        let mut best = 0usize;
        let mut best_score = i64::MIN;
        for byte in 0..256usize {
            let mut sum = 0i64;
            for slot in 0..FEATURES {
                if f[slot] == 1 {
                    sum += weights[slot * 256 + byte];
                }
            }
            if sum > best_score {
                best_score = sum;
                best = byte;
            }
        }
        best as u8
    };

    let mut right = 0usize;
    let mut total = 0usize;
    for position in 0..test.len() {
        step(&mut state, u32::from(test[position]));
        if position + 1 < test.len() {
            if read(&state) == test[position + 1] {
                right += 1;
            }
            total += 1;
        }
    }
    println!("{label}: ridge read {right}/{total} = {:.2}%", 100.0 * right as f64 / total as f64);

    for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
        let mut warm = state;
        let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
        for token in &window {
            step(&mut warm, u32::from(*token));
        }
        window.clear();
        let mut written: Vec<u8> = Vec::new();
        for _ in 0..600 {
            let token = read(&warm);
            written.push(token);
            step(&mut warm, u32::from(token));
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
    let _ = HashMap::<u8, u8>::new();
}
