//! The pass with power-of-two weights against the pass as it stands, on the same held-out text.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::pattern::{Pass, Table};

const WIDTH: usize = 16;

fn measure(pass: &Pass, train: &[u8], test: &[u8], label: &str) {
    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect()
    };
    let mut pairs: Vec<(u64, u8)> = Vec::new();
    for start in 0..train.len().saturating_sub(WIDTH) {
        pairs.push((pass.pattern(&tokens(train, start)), train[start + WIDTH]));
    }
    let mut test_pairs: Vec<(u64, u8)> = Vec::new();
    for start in 0..test.len().saturating_sub(WIDTH) {
        test_pairs.push((pass.pattern(&tokens(test, start)), test[start + WIDTH]));
    }
    let mut tally = [0usize; 256];
    for start in 0..train.len().saturating_sub(WIDTH) {
        tally[usize::from(train[start + WIDTH - 1])] += 1;
    }
    let common = tally
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
        .0 as u8;
    let table = Table::build(pairs);
    let total = test_pairs.len();
    let mut right = 0usize;
    for (key, truth) in &test_pairs {
        if table.read(*key) == Some(*truth) || (table.read(*key).is_none() && *truth == common) {
            right += 1;
        }
    }
    let (clipped_numbers, clipped_windows) = pass.counts();
    println!(
        "{label}: cells {}, counters {}, bytes {}, {right}/{total} = {:.2}%, clipped {clipped_numbers}/{clipped_windows}",
        table.len(),
        table.entries(),
        table.bytes(),
        100.0 * right as f64 / total as f64
    );
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    measure(&Pass::new(3), &train, &test, "as it stands");
    for coordinates in [1usize, 2, 3, 4] {
        measure(&Pass::binary(coordinates), &train, &test, &format!("power of two, {coordinates}"));
    }
}
