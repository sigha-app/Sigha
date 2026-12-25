//! One bit of parity over the whole window: the most mixing a single bit can do, and whether it
//! says anything about the character that comes next.
//!
//! Run: `cargo run --release --example parity_probe`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::letters::Alphabet;

const SPAN: usize = 3000;

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

/// The parity of the bits a window of characters is written as, run in one pass.
fn parity_of(window: &[u8]) -> u8 {
    let mut parity = 0u8;
    for symbol in window {
        parity ^= symbol.count_ones() as u8 & 1;
    }
    parity
}

struct Score {
    nll: f64,
    right: usize,
    scored: usize,
}

impl Score {
    fn new() -> Self {
        Self { nll: 0.0, right: 0, scored: 0 }
    }

    fn bits(&self) -> f64 {
        self.nll / self.scored as f64
    }

    fn accuracy(&self) -> f64 {
        100.0 * self.right as f64 / self.scored as f64
    }
}

/// What one state is worth: its counts over the next character, read through the same smoothing
/// every arm today was read through, the unigram at weight one.
fn read(counts: &[u32], total: u32, unigram: &[f64], target: u8) -> (f64, Option<u8>) {
    let mut bits = 0f64;
    let mut best = 0usize;
    let mut best_score = f64::NEG_INFINITY;
    for symbol in 0..counts.len() {
        let score = (f64::from(counts[symbol]) + unigram[symbol]) / (f64::from(total) + 1.0);
        if symbol == usize::from(target) {
            bits = -score.log2();
        }
        if score > best_score {
            best_score = score;
            best = symbol;
        }
    }
    (bits, Some(best as u8))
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
    let mut counts: Vec<u32> = vec![0; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let total: f64 = train.len() as f64;
    let unigram: Vec<f64> = counts.iter().map(|count| f64::from(*count) / total).collect();

    let spans: [(&str, usize); 2] = [("first 3000", SPAN.min(test.len())), ("whole split", test.len())];
    for (name, end) in spans {
        let held = &test[..end];
        let mut plain = Score::new();
        for symbol in held {
            let (bits, picked) = read(&counts, train.len() as u32, &unigram, *symbol);
            plain.nll += bits;
            if picked == Some(*symbol) {
                plain.right += 1;
            }
            plain.scored += 1;
        }
        let mut bigram: HashMap<u64, Vec<u32>> = HashMap::new();
        for position in 2..train.len() {
            let entry = bigram.entry(fold(&train[position - 2..position])).or_insert_with(|| vec![0; vocab]);
            entry[usize::from(train[position])] += 1;
        }
        let mut ladder = Score::new();
        for position in 2..held.len() {
            let empty = vec![0u32; vocab];
            let list = bigram.get(&fold(&held[position - 2..position])).unwrap_or(&empty);
            let sum: u32 = list.iter().sum();
            let (bits, picked) = read(list, sum, &unigram, held[position]);
            ladder.nll += bits;
            if picked == Some(held[position]) {
                ladder.right += 1;
            }
            ladder.scored += 1;
        }
        println!(
            "REFERENCE|{name}|unigram {:.4} bits {:.2}%|two letter ladder {:.4} bits {:.2}%",
            plain.bits(),
            plain.accuracy(),
            ladder.bits(),
            ladder.accuracy()
        );
    }

    for k in [8usize, 16, 24, 32] {
        let width = k / 8;
        let mut alone: HashMap<u8, Vec<u32>> = HashMap::new();
        let mut with_index: HashMap<(u8, u8), Vec<u32>> = HashMap::new();
        for position in width..train.len() {
            let parity = parity_of(&train[position - width..position]);
            let index = train[position - 1];
            alone.entry(parity).or_insert_with(|| vec![0; vocab])[usize::from(train[position])] += 1;
            with_index
                .entry((parity, index))
                .or_insert_with(|| vec![0; vocab])[usize::from(train[position])] += 1;
        }
        for (name, end) in spans {
            let held = &test[..end];
            let (mut only, mut plus, mut agreement, mut same_parity) = (Score::new(), Score::new(), 0usize, 0usize);
            let mut joint: HashMap<(u8, u8), usize> = HashMap::new();
            let mut left: HashMap<u8, usize> = HashMap::new();
            let mut right: HashMap<u8, usize> = HashMap::new();
            for position in width..held.len() {
                let parity = parity_of(&held[position - width..position]);
                let next = held[position];
                let next_parity = (next.count_ones() as u8) & 1;
                let empty = vec![0u32; vocab];
                let list = alone.get(&parity).unwrap_or(&empty);
                let sum: u32 = list.iter().sum();
                let (bits, picked) = read(list, sum, &unigram, next);
                only.nll += bits;
                if picked == Some(next) {
                    only.right += 1;
                }
                only.scored += 1;
                let list = with_index.get(&(parity, held[position - 1])).unwrap_or(&empty);
                let sum: u32 = list.iter().sum();
                let (bits, picked) = read(list, sum, &unigram, next);
                plus.nll += bits;
                if picked == Some(next) {
                    plus.right += 1;
                }
                plus.scored += 1;
                if parity == next_parity {
                    agreement += 1;
                }
                if next_parity == 0 {
                    same_parity += 1;
                }
                *joint.entry((parity, next_parity)).or_insert(0) += 1;
                *left.entry(parity).or_insert(0) += 1;
                *right.entry(next_parity).or_insert(0) += 1;
            }
            let total: usize = joint.values().sum();
            let mut mutual = 0f64;
            for ((a, b), count) in &joint {
                let p = *count as f64 / total as f64;
                let pa = left[a] as f64 / total as f64;
                let pb = right[b] as f64 / total as f64;
                mutual += p * (p / (pa * pb)).log2();
            }
            let majority = 100.0 * same_parity.max(total - same_parity) as f64 / total as f64;
            println!(
                "PARITY|k {k}|{name}|parity alone {:.4} bits {:.2}%|parity and index {:.4} bits {:.2}%|agreement {:.2}%|majority {:.2}%|mutual information {mutual:.6} bits|states {}",
                only.bits(),
                only.accuracy(),
                plus.bits(),
                plus.accuracy(),
                100.0 * agreement as f64 / total as f64,
                majority,
                alone.len()
            );
        }
    }
}
