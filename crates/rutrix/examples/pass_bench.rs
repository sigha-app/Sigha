//! The pass with power-of-two weights against the pass as it stands: cycles, accuracy, reads.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashSet;

use rutrix::pattern::{Pass, Table};

const WIDTH: usize = 16;

fn per_window<F: Fn(&[u32]) -> u64>(f: F, windows: &[Vec<u32>], reps: usize) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..reps {
        let started = std::time::Instant::now();
        let mut acc = 0u64;
        for window in windows {
            acc ^= f(window);
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / windows.len() as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    best
}

fn per_read<F: Fn(u64) -> Option<u8>>(read: F, keys: &[u64], reps: usize) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..reps {
        let started = std::time::Instant::now();
        let mut acc = 0usize;
        for key in keys {
            if let Some(byte) = read(*key) {
                acc = acc.wrapping_add(usize::from(byte));
            }
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / keys.len() as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    best
}

const LANES: usize = 4;

fn per_batch(pass: &Pass, windows: &[Vec<u32>], reps: usize) -> f64 {
    let mut batches: Vec<[[u32; WIDTH]; LANES]> = Vec::new();
    for group in windows.as_chunks::<LANES>().0 {
        let mut batch = [[0u32; WIDTH]; LANES];
        for (lane, window) in group.iter().enumerate() {
            for (slot, value) in batch[lane].iter_mut().zip(window.iter()) {
                *slot = *value;
            }
        }
        batches.push(batch);
    }
    let mut best = f64::INFINITY;
    for _ in 0..reps {
        let started = std::time::Instant::now();
        let mut acc = 0u64;
        for batch in &batches {
            for key in pass.pattern_lanes(batch) {
                acc ^= key;
            }
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / (batches.len() * LANES) as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    best
}

fn report(pass: &Pass, train: &[u8], test: &[u8], windows: &[Vec<u32>], label: &str) {
    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect()
    };
    let mut pairs: Vec<(u64, u8)> = Vec::new();
    let mut distinct: HashSet<Vec<u32>> = HashSet::new();
    for start in 0..train.len().saturating_sub(WIDTH) {
        let window = tokens(train, start);
        pairs.push((pass.pattern(&window), train[start + WIDTH]));
        distinct.insert(window);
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
    let keys: Vec<u64> = test_pairs.iter().map(|p| p.0).collect();
    let distinct_keys: HashSet<u64> = pairs.iter().map(|p| p.0).collect();
    let table = Table::build(pairs);
    let mut right = 0usize;
    for (key, truth) in &test_pairs {
        if table.read(*key) == Some(*truth) || (table.read(*key).is_none() && *truth == common) {
            right += 1;
        }
    }
    let cycles = per_window(|w| pass.pattern(w), windows, 5);
    let read = per_read(|k| table.read(k), &keys, 5);
    let lanes = per_batch(pass, windows, 5);
    println!(
        "{label}: {cycles:.0} cycles a window, {lanes:.0} in lanes of four, read {read:.0}, {} cells, {} keys of {} windows, {right}/{} = {:.2}%",
        table.len(),
        distinct_keys.len(),
        distinct.len(),
        test_pairs.len(),
        100.0 * right as f64 / test_pairs.len() as f64
    );
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect()
    };
    let windows: Vec<Vec<u32>> = (0..test.len().saturating_sub(WIDTH)).map(|s| tokens(&test, s)).collect();
    report(&Pass::new(3), &train, &test, &windows, "as it stands");
    report(&Pass::binary_multiply(3), &train, &test, &windows, "power of two, multiplied");
    report(&Pass::binary(3), &train, &test, &windows, "power of two, shifted");
}
