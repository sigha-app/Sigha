//! The levels averaged flat, against the ladder choosing one.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::pattern::{Ladder, Pass};

const LONG: usize = 32;
const LENGTH: usize = 200;

fn loop_of(bytes: &[u8]) -> (usize, usize) {
    for period in 1..=64 {
        let mut start = bytes.len();
        while start > period && bytes[start - 1] == bytes[start - 1 - period] {
            start -= 1;
        }
        let tail = bytes.len() - start;
        if tail >= 24 && tail >= 3 * period {
            return (period, start);
        }
    }
    (0, bytes.len())
}

fn repeated(bytes: &[u8], n: usize) -> usize {
    let mut counts: HashMap<&[u8], usize> = HashMap::new();
    for window in bytes.windows(n) {
        *counts.entry(window).or_insert(0) += 1;
    }
    counts.values().filter(|c| **c > 1).count()
}

fn generate(ladder: &Ladder, seed: &str, mode: u8) -> Vec<u8> {
    let bytes = seed.as_bytes();
    let start = bytes.len().saturating_sub(LONG);
    let mut window: Vec<u32> = bytes[start..].iter().map(|b| u32::from(*b)).collect();
    let mut out = Vec::with_capacity(LENGTH);
    for _ in 0..LENGTH {
        let byte = match mode {
            0 => ladder.read(&window).0,
            1 => ladder.read_mean(&window, false).0,
            _ => ladder.read_mean(&window, true).0,
        };
        out.push(byte);
        window.push(u32::from(byte));
        window.remove(0);
    }
    out
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let ladder = Ladder::build(&train, Pass::binary(3), &[32, 16, 8, 4]).with_ratio(0.0);
    let windows: Vec<(Vec<u32>, u8)> = (0..test.len().saturating_sub(LONG))
        .map(|start| {
            let tokens: Vec<u32> = test[start..start + LONG].iter().map(|b| u32::from(*b)).collect();
            (tokens, test[start + LONG])
        })
        .collect();
    for (label, mode) in [("selection", 0u8), ("mean of four", 1), ("mean of the present", 2)] {
        let mut right = 0usize;
        for (tokens, truth) in &windows {
            let byte = match mode {
                0 => ladder.read(tokens).0,
                1 => ladder.read_mean(tokens, false).0,
                _ => ladder.read_mean(tokens, true).0,
            };
            if byte == *truth {
                right += 1;
            }
        }
        let mut best = f64::INFINITY;
        for _ in 0..3 {
            let started = std::time::Instant::now();
            let mut acc = 0u64;
            for (tokens, _) in &windows {
                let byte = match mode {
                    0 => ladder.read(tokens).0,
                    1 => ladder.read_mean(tokens, false).0,
                    _ => ladder.read_mean(tokens, true).0,
                };
                acc = acc.wrapping_add(u64::from(byte));
            }
            let cycles = started.elapsed().as_secs_f64() * 2.7e9 / windows.len() as f64;
            std::hint::black_box(acc);
            best = best.min(cycles);
        }
        println!("{label}: {right}/{} = {:.2}%, {best:.0} cycles a byte", windows.len(), 100.0 * right as f64 / windows.len() as f64);
        for (seed_label, seed) in [
            ("modern", "أعلنت وزارة التربية والتعليم نتائج"),
            ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
        ] {
            let out = generate(&ladder, seed, mode);
            let (period, start) = loop_of(&out);
            println!(
                "  {seed_label}: loop {period} at {start}, repeated 2/3/4 {}/{}/{}, text: {}",
                repeated(&out, 2),
                repeated(&out, 3),
                repeated(&out, 4),
                String::from_utf8_lossy(&out)
            );
        }
    }
}
