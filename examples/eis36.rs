//! The state as six numbers: thirty-six bits, the identity that closes it, the lanes that take
//! four windows at once, and the two directions that meet in the middle.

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

    let mut train_windows: Vec<Vec<u32>> = Vec::new();
    let mut pairs: Vec<(u64, u8)> = Vec::new();
    for start in 0..train.len().saturating_sub(WIDTH) {
        let window = tokens(&train, start);
        if let Some(key) = pass.pattern(&window) {
            pairs.push((key, train[start + WIDTH]));
        }
        train_windows.push(window);
    }
    let mut test_windows: Vec<Vec<u32>> = Vec::new();
    for start in 0..test.len().saturating_sub(WIDTH) {
        test_windows.push(tokens(&test, start));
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
    let distinct_windows: HashSet<&Vec<u32>> = train_windows.iter().collect();
    let table_pairs = pairs.clone();
    let table = Table::build(pairs);

    let mut exact = 0usize;
    let mut exact_right = 0usize;
    let mut fallback_right = 0usize;
    let mut anomalies = 0usize;
    let mut keys: Vec<u64> = Vec::new();
    for (start, window) in test_windows.iter().enumerate() {
        let truth = test[start + WIDTH];
        match pass.pattern(window) {
            Some(key) => {
                keys.push(key);
                match table.read(key) {
                    Some(byte) => {
                        exact += 1;
                        if byte == truth {
                            exact_right += 1;
                        }
                    }
                    None => {
                        if truth == common {
                            fallback_right += 1;
                        }
                    }
                }
            }
            None => anomalies += 1,
        }
    }

    let read = per_read(|k| table.read(k), &keys, 5);
    let scalar = per_window(|w| pass.pattern(w).unwrap_or(0), &test_windows, 3);
    let mut lane_windows: Vec<[u32; WIDTH]> = Vec::new();
    for window in &test_windows {
        let mut batch = [0u32; WIDTH];
        for (slot, value) in batch.iter_mut().zip(window.iter()) {
            *slot = *value;
        }
        lane_windows.push(batch);
    }
    let mut batches: Vec<[[u32; WIDTH]; LANES]> = Vec::new();
    for group in lane_windows.as_chunks::<LANES>().0 {
        batches.push(*group);
    }
    let mut lane_best = f64::INFINITY;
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
        lane_best = lane_best.min(cycles);
    }
    let lanes = lane_best;
    let (_, clipped_numbers, clipped_windows) = pass.counts();

    let total = test_windows.len();
    let confirmed = total - anomalies;
    let right = exact_right + fallback_right;
    println!(
        "cells {}, counters {}, bytes {} (keys {}, offsets {}, counters {}, buckets {})",
        table.len(),
        table.entries(),
        table.bytes(),
        table.len() * 8,
        (table.len() + 1) * 4,
        table.entries() * 2,
        4097 * 4
    );
    println!(
        "exact {exact}/{confirmed} = {:.2}%, of them right {:.2}%",
        100.0 * exact as f64 / confirmed.max(1) as f64,
        100.0 * exact_right as f64 / exact.max(1) as f64
    );
    println!(
        "anomalies {anomalies}/{total} = {:.2}%; confirmed accuracy {right}/{confirmed} = {:.2}%; all windows {right}/{total} = {:.2}%",
        100.0 * anomalies as f64 / total as f64,
        100.0 * right as f64 / confirmed.max(1) as f64,
        100.0 * right as f64 / total as f64
    );
    println!(
        "collisions: {} distinct windows, {} distinct keys, {} windows sharing a key (expected {:.1})",
        distinct_windows.len(),
        distinct_keys.len(),
        distinct_windows.len() - distinct_keys.len(),
        (distinct_windows.len() as f64).powi(2) / 2f64.powi(37)
    );
    let mixed = Table::build_mixed(table_pairs.clone());
    let mixed_read = per_read(|k| mixed.read(k), &keys, 5);
    let mut mixed_right = 0usize;
    for (index, window) in test_windows.iter().enumerate() {
        let truth = test[index + WIDTH];
        if let Some(key) = pass.pattern(window) {
            match mixed.read(key) {
                Some(byte) => {
                    if byte == truth {
                        mixed_right += 1;
                    }
                }
                None => {
                    if truth == common {
                        mixed_right += 1;
                    }
                }
            }
        }
    }
    println!("mixed bucket: right {mixed_right}, read {mixed_read:.0} cycles");
    for (name, t) in [("plain", &table), ("mixed", &mixed)] {
        let buckets = t.buckets();
        let sizes: Vec<u32> = (0..4096).map(|b| buckets[b + 1] - buckets[b]).collect();
        let full = sizes.iter().filter(|s| **s > 0).count();
        println!(
            "{name} buckets: {} used of 4096, largest {}, empty {}",
            full,
            sizes.iter().copied().max().unwrap_or(0),
            4096 - full
        );
    }
    println!(
        "read {read:.0} cycles; pass {scalar:.0} cycles a window scalar, {lanes:.0} in lanes of {LANES} ({:.1}x); clipped {clipped_numbers} in {clipped_windows}",
        scalar / lanes
    );

    let report = measure(&train, &test, 3);
    println!(
        "real path: {} of {} ({:.2}%), anomalies {}, confirmed {} ({:.2}%)",
        report.right(),
        report.total(),
        100.0 * report.right() as f64 / report.total() as f64,
        report.anomalies,
        report.confirmed(),
        100.0 * report.right() as f64 / report.confirmed().max(1) as f64
    );
}
