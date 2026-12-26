//! A key that keeps the order, against the key that is a sum.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::pattern::{hash_key, Ladder, Pass};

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

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let pass = Pass::binary(3);
    let algebraic = Ladder::build(&train, pass, &[32, 16, 8, 4]).with_ratio(0.0);
    let mut hashed = Ladder::build(&train, Pass::binary(3), &[32, 16, 8, 4]).with_ratio(0.0);
    hashed.rebuild_hashed(&train);

    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + LONG].iter().map(|b| u32::from(*b)).collect()
    };
    // collisions on twenty thousand windows, by the thirty-two byte key
    for (label, hashed_mode) in [("algebraic", false), ("hashed", true)] {
        let mut keys: Vec<u64> = Vec::with_capacity(20000);
        for start in 0..20000 {
            let window = tokens(&test, start);
            keys.push(if hashed_mode { hash_key(&window) } else { algebraic_key(&window) });
        }
        let distinct: HashSet<u64> = keys.iter().copied().collect();
        println!("{label}: {} windows, {} distinct keys, {} sharing", keys.len(), distinct.len(), keys.len() - distinct.len());
    }

    for (label, ladder) in [("algebraic", &algebraic), ("hashed", &hashed)] {
        let mut right = 0usize;
        let total = test.len().saturating_sub(LONG);
        for start in 0..total {
            if ladder.read(&tokens(&test, start)).0 == test[start + LONG] {
                right += 1;
            }
        }
        let mut best = f64::INFINITY;
        for _ in 0..3 {
            let started = std::time::Instant::now();
            let mut acc = 0u64;
            for start in 0..total {
                acc = acc.wrapping_add(u64::from(ladder.read(&tokens(&test, start)).0));
            }
            let cycles = started.elapsed().as_secs_f64() * 2.7e9 / total as f64;
            std::hint::black_box(acc);
            best = best.min(cycles);
        }
        println!("{label}: {right}/{total} = {:.2}%, {best:.0} cycles a byte", 100.0 * right as f64 / total as f64);
        for (seed_label, seed) in [
            ("modern", "أعلنت وزارة التربية والتعليم نتائج"),
            ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
        ] {
            let bytes = seed.as_bytes();
            let start = bytes.len().saturating_sub(LONG);
            let mut window: Vec<u32> = bytes[start..].iter().map(|b| u32::from(*b)).collect();
            let mut out = Vec::with_capacity(LENGTH);
            for _ in 0..LENGTH {
                let byte = ladder.read(&window).0;
                out.push(byte);
                window.push(u32::from(byte));
                window.remove(0);
            }
            let (period, at) = loop_of(&out);
            let distinct: HashSet<u8> = out.iter().copied().collect();
            println!("  {seed_label}: loop {period} at {at}, distinct {}/{LENGTH}", distinct.len());
            println!("  {}", String::from_utf8_lossy(&out));
        }
    }
    let _ = HashMap::<u8, u8>::new();
}

fn algebraic_key(window: &[u32]) -> u64 {
    // the pass's own key for the window, for the collision count
    let pass = Pass::binary(3);
    pass.pattern(window)
}
