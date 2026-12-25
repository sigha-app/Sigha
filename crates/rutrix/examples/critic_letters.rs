//! The letter ladder's bits, on two splits, with the split printed.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.
use rutrix::letters::{Alphabet, LetterLadder};

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn bits_from_pairs(pairs: &[(u8, u32)], unigram: &[f64], target: u8, w: f64) -> f64 {
    let mut total = 0.0f64;
    let mut hit = 0.0f64;
    for (symbol, count) in pairs {
        total += f64::from(*count);
        if *symbol == target {
            hit += f64::from(*count);
        }
    }
    -(((hit + w * unigram[usize::from(target)]) / (total + w)).log2())
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    println!("# letters train {} test {} (bytes {} {})", train_letters.len(), test_letters.len(), train_raw.len(), test_raw.len());
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let n = alphabet.len();
    let mut tally = vec![0f64; 256];
    for token in &train {
        tally[usize::from(*token)] += 1.0;
    }
    let all: f64 = tally.iter().sum();
    let unigram: Vec<f64> = tally.iter().map(|c| (c + 0.5) / (all + 0.5 * 256.0)).collect();
    println!("# {} letters in the alphabet", n);
    let widths = [32usize, 16, 8, 4, 2];
    for (name, stride) in [("whole test file", 1usize), ("every fourth letter", 4)] {
        for w in [1.0f64, 0.25] {
            let ladder = LetterLadder::build(&train, &widths);
            let mut sum = 0f64;
            let mut right = 0usize;
            let mut total = 0usize;
            let mut position = 32;
            while position < test.len() {
                let target = test[position];
                let mut answered = false;
                for (slot, width) in widths.iter().enumerate() {
                    if position < *width {
                        continue;
                    }
                    if let Some(cell) = ladder.table(slot).get(&fold(&test[position - *width..position])) {
                        sum += bits_from_pairs(cell, &unigram, target, w);
                        if cell.iter().max_by_key(|(_, c)| *c).map(|(s, _)| *s) == Some(target) {
                            right += 1;
                        }
                        answered = true;
                        break;
                    }
                }
                if !answered {
                    sum -= unigram[usize::from(target)].log2();
                    if target == ladder.common() {
                        right += 1;
                    }
                }
                total += 1;
                position += stride;
            }
            println!("LETTERBITS|split {name}|{total} positions|{n} letters|smoothing {w}|{:.4} bits|accuracy {:.2}%", sum / total as f64, 100.0 * right as f64 / total as f64);
        }
    }
}
