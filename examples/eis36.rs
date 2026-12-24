//! The state as six numbers: thirty-six bits, the identity that closes it, one modulus at the
//! end, four windows a lane, and the answer the evidence can carry.

use std::collections::HashSet;

use rutrix::pattern::{measure, Pass, Table};

const WIDTH: usize = 16;
const LANES: usize = 4;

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

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let pass = Pass::new(3);
    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect()
    };

    let mut pairs: Vec<(u64, u8)> = Vec::new();
    let mut top_raw = 0i64;
    let mut distinct_windows: HashSet<Vec<u32>> = HashSet::new();
    for start in 0..train.len().saturating_sub(WIDTH) {
        let window = tokens(&train, start);
        pairs.push((pass.pattern(&window), train[start + WIDTH]));
        distinct_windows.insert(window.clone());
        for coordinate in 0..3 {
            let (a, b) = pass.raw(&window, coordinate);
            top_raw = top_raw.max(a.abs()).max(b.abs());
        }
    }
    let mut test_pairs: Vec<(u64, u8)> = Vec::new();
    for start in 0..test.len().saturating_sub(WIDTH) {
        let window = tokens(&test, start);
        test_pairs.push((pass.pattern(&window), test[start + WIDTH]));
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

    let distinct_keys: HashSet<u64> = pairs.iter().map(|p| p.0).collect();
    let table = Table::build(pairs);

    let total = test_pairs.len();
    let mut right = 0usize;
    for (key, truth) in &test_pairs {
        if table.read(*key) == Some(*truth) || (table.read(*key).is_none() && *truth == common) {
            right += 1;
        }
    }
    println!(
        "cells {}, counters {}, bytes {}; total {right}/{total} = {:.2}%; max raw {top_raw}",
        table.len(),
        table.entries(),
        table.bytes(),
        100.0 * right as f64 / total as f64
    );
    println!(
        "collisions: {} distinct windows, {} distinct keys, {} windows sharing a key",
        distinct_windows.len(),
        distinct_keys.len(),
        distinct_windows.len() - distinct_keys.len()
    );

    for floor in [2u16, 3, 5] {
        let mut answered = 0usize;
        let mut correct = 0usize;
        for (key, truth) in &test_pairs {
            if let Some((byte, top, _)) = table.read_evidence(*key)
                && top >= floor
            {
                answered += 1;
                if byte == *truth {
                    correct += 1;
                }
            }
        }
        println!(
            "count >= {floor}: says nothing on {:.2}%, answers {:.2}% of the windows, right {:.2}% of the answers",
            100.0 * (total - answered) as f64 / total as f64,
            100.0 * answered as f64 / total as f64,
            100.0 * correct as f64 / answered.max(1) as f64
        );
    }
    for ratio in [0.5f64, 0.6, 0.75] {
        let mut answered = 0usize;
        let mut correct = 0usize;
        for (key, truth) in &test_pairs {
            if let Some((byte, top, cell)) = table.read_evidence(*key)
                && f64::from(top) / f64::from(cell.max(1)) >= ratio
            {
                answered += 1;
                if byte == *truth {
                    correct += 1;
                }
            }
        }
        println!(
            "top/cell >= {ratio:.2}: says nothing on {:.2}%, answers {:.2}%, right {:.2}%",
            100.0 * (total - answered) as f64 / total as f64,
            100.0 * answered as f64 / total as f64,
            100.0 * correct as f64 / answered.max(1) as f64
        );
    }

    let keys: Vec<u64> = test_pairs.iter().map(|p| p.0).collect();
    let read = per_read(|k| table.read(k), &keys, 5);
    let windows: Vec<Vec<u32>> = (0..test.len().saturating_sub(WIDTH)).map(|s| tokens(&test, s)).collect();
    let scalar = per_window(|w| pass.pattern(w), &windows, 3);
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
    let mut lanes_best = f64::INFINITY;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        let mut acc = 0u64;
        for batch in &batches {
            for key in pass.pattern_lanes(batch) {
                acc ^= key;
            }
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / (batches.len() * LANES) as f64;
        std::hint::black_box(acc);
        lanes_best = lanes_best.min(cycles);
    }
    println!(
        "read {read:.0} cycles; pass {scalar:.0} cycles a window scalar, {lanes_best:.0} in lanes of {LANES} ({:.1}x)",
        scalar / lanes_best
    );

    let report = measure(&train, &test, 3);
    println!(
        "real path: {} of {} ({:.2}%), answered {}",
        report.right(),
        report.total(),
        100.0 * report.right() as f64 / report.total() as f64,
        report.answered()
    );
}
