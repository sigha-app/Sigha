//! A chaotic reservoir: the state is the memory, the update is nonlinear, the read is a count.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::letters::Alphabet;

const CELLS: usize = 256;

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

/// One step of the map: every cell turns over and takes a little of its neighbour.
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

fn key_of(state: &[u32; CELLS], bits: u32) -> u64 {
    let mixed = state[0] ^ state[17] ^ state[63] ^ state[127] ^ state[200] ^ state[255];
    u64::from(mixed) & ((1u64 << bits) - 1)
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
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);

    // the chaos check first: one bit in the input, ten steps, how much of the state moved
    let mut a = [0u32; CELLS];
    let mut b = [0u32; CELLS];
    for i in 0..CELLS {
        a[i] = (i as u32).wrapping_mul(2_654_435_761);
        b[i] = a[i];
    }
    for _ in 0..10 {
        step(&mut a, 5);
        step(&mut b, 5 ^ 1);
    }
    let differing: u32 = a.iter().zip(b.iter()).map(|(x, y)| (x ^ y).count_ones()).sum();
    let total_bits = (CELLS * 32) as f64;
    println!("{label}: after ten steps one flipped input bit moved {:.2}% of the state's bits", 100.0 * f64::from(differing) / total_bits);

    for bits in [12u32, 16, 20] {
        let mut state = [0u32; CELLS];
        for (i, slot) in state.iter_mut().enumerate() {
            *slot = (i as u32).wrapping_mul(2_654_435_761).wrapping_add(12345);
        }
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        let mut states: HashSet<u64> = HashSet::new();
        for position in 0..train.len() {
            step(&mut state, u32::from(train[position]));
            if position + 1 < train.len() {
                let key = key_of(&state, bits);
                states.insert(key);
                let cell = table.entry(key).or_default();
                let next = train[position + 1];
                match cell.iter_mut().find(|(token, _)| *token == next) {
                    Some((_, times)) => *times += 1,
                    None => cell.push((next, 1)),
                }
            }
        }
        let mut right = 0usize;
        let mut total = 0usize;
        for position in 0..test.len() {
            step(&mut state, u32::from(test[position]));
            if position + 1 < test.len() {
                let key = key_of(&state, bits);
                let guess = match table.get(&key) {
                    Some(cell) => cell.iter().max_by_key(|(_, times)| *times).map(|(t, _)| *t).unwrap_or(0),
                    None => 0,
                };
                if guess == test[position + 1] {
                    right += 1;
                }
                total += 1;
            }
        }
        println!("{label}, reservoir {bits} bits: {right}/{total} = {:.2}%, {} keys of {} steps", 100.0 * right as f64 / total as f64, states.len(), train.len());

        let mut window: Vec<u8> = alphabet.encode(&"أعلنت وزارة التربية والتعليم نتائج".chars().map(|c| c as u32).collect::<Vec<u32>>());
        let mut written: Vec<u8> = Vec::new();
        for token in &window {
            step(&mut state, u32::from(*token));
        }
        for _ in 0..600 {
            let key = key_of(&state, bits);
            let token = match table.get(&key) {
                Some(cell) => cell.iter().max_by_key(|(_, times)| *times).map(|(t, _)| *t).unwrap_or(0),
                None => 0,
            };
            written.push(token);
            step(&mut state, u32::from(token));
        }
        window.clear();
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
        println!("  wrote 600: longest run {longest}, 12-gram {:.1}%, loop {period}, distinct {}/600", 100.0 * found as f64 / (written.len() - 11) as f64, distinct.iter().filter(|s| **s).count());
        println!("  raw {}", &text[..text.char_indices().nth(110).map(|(i, _)| i).unwrap_or(text.len())]);
    }
}
