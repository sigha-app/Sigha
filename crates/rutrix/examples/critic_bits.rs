//! The ladder's bits a character, on two splits, with the split and the config printed.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.
use rutrix::pattern::{Ladder, Pass};

fn bits(slots: &[u16], unigram: &[f64], target: u8, w: f64) -> f64 {
    let mut total = 0.0f64;
    let mut hit = 0.0f64;
    for slot in slots {
        let count = f64::from(*slot >> 8);
        total += count;
        if (*slot & 0xff) as u8 == target {
            hit += count;
        }
    }
    -(((hit + w * unigram[usize::from(target)]) / (total + w)).log2())
}

/// One configuration: the texts, the lengths, and the three knobs the sweep walks.
struct Setup<'a> {
    train: &'a [u8],
    test: &'a [u8],
    lengths: &'a [usize],
    ratio: f64,
    min_top: u16,
    smoothing: f64,
    stride: usize,
    unigram: &'a [f64],
}

fn measure(name: &str, setup: Setup<'_>) {
    let Setup { train, test, lengths, ratio, min_top, smoothing: w, stride, unigram } = setup;
    let pass = Pass::binary(3);
    let ladder = Ladder::build(train, pass, lengths).with_ratio(ratio).with_min_top(min_top);
    let pass = Pass::binary(3);
    let longest = *lengths.first().expect("a length");
    let mut sum = 0f64;
    let mut right = 0usize;
    let mut total = 0usize;
    let mut position = longest;
    while position < test.len() - 1 {
        let tokens: Vec<u32> = test[position - longest..position].iter().map(|b| u32::from(*b)).collect();
        let target = test[position];
        let prefix = pass.prefix_all(&tokens, lengths);
        let mut answered = false;
        for (slot, _length) in lengths.iter().enumerate() {
            let key = pass.pattern_of_level(&prefix, slot);
            if let Some(cell) = ladder.tables()[slot].cell(key) {
                sum += bits(cell, unigram, target, w);
                if cell.iter().max_by_key(|s| *s >> 8).map(|s| (*s & 0xff) as u8) == Some(target) {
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
    println!("LADDERBITS|split {name}|{total} positions|lengths {lengths:?}|ratio {ratio}|min_top {min_top}|smoothing {w}|{:.4} bits|accuracy {:.2}%", sum / total as f64, 100.0 * right as f64 / total as f64);
}

fn main() {
    let train = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let mut tally = vec![0f64; 256];
    for byte in &train {
        tally[usize::from(*byte)] += 1.0;
    }
    let all: f64 = tally.iter().sum();
    let unigram: Vec<f64> = tally.iter().map(|c| (c + 0.5) / (all + 0.5 * 256.0)).collect();
    println!("# train {} bytes, test {} bytes", train.len(), test.len());
    for (name, stride) in [("whole test file", 1usize), ("every fourth position", 4)] {
        for lengths in [vec![32usize, 16, 8, 4, 2], vec![16, 8, 4, 2], vec![8, 4, 2]] {
            for ratio in [0.0f64, 0.75] {
                for min_top in [1u16, 2, 3] {
                    for w in [1.0f64, 0.25] {
                        measure(name, Setup { train: &train, test: &test, lengths: &lengths, ratio, min_top, smoothing: w, stride, unigram: &unigram });
                    }
                }
            }
        }
    }
}
