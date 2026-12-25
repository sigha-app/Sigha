//! What a generated text does after it stops writing: the loop, its length and where it starts.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::pattern::{Ladder, Pass};

const LONG: usize = 32;
const LENGTH: usize = 200;

/// The shortest period whose repetition holds to the end, and where it starts.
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

fn distinct(bytes: &[u8]) -> usize {
    let mut seen = [false; 256];
    for byte in bytes {
        seen[usize::from(*byte)] = true;
    }
    seen.iter().filter(|s| **s).count()
}

fn generate(ladder: &Ladder, seed: &str, composed: bool) -> Vec<u8> {
    let bytes = seed.as_bytes();
    let start = bytes.len().saturating_sub(LONG);
    let mut window: Vec<u32> = bytes[start..].iter().map(|b| u32::from(*b)).collect();
    let mut out = Vec::with_capacity(LENGTH);
    for _ in 0..LENGTH {
        let byte = if composed { ladder.read_composed(&window).0 } else { ladder.read(&window).0 };
        out.push(byte);
        window.push(u32::from(byte));
        window.remove(0);
    }
    out
}

fn line(label: &str, out: &[u8]) {
    let (period, start) = loop_of(out);
    println!(
        "{label}: loop {period} at {start}, repeated 2/3/4-grams {}/{}/{}, distinct {}/{LENGTH}",
        repeated(out, 2),
        repeated(out, 3),
        repeated(out, 4),
        distinct(out)
    );
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let ladder = Ladder::build(&train, Pass::binary(3), &[32, 16, 8, 4]).with_ratio(0.0);
    for (label, seed) in [
        ("modern / fallback", "أعلنت وزارة التربية والتعليم نتائج"),
        ("modern / composed", "أعلنت وزارة التربية والتعليم نتائج"),
        ("egyptian / fallback", "النهاردة الجو حر قوي وانا رايح"),
        ("egyptian / composed", "النهاردة الجو حر قوي وانا رايح"),
    ] {
        let composed = label.ends_with("composed");
        let out = generate(&ladder, seed, composed);
        line(label, &out);
    }
    for (label, seed) in [
        ("corpus first bytes", "بسم الله الرحمن الرحيم"),
        ("corpus middle", "والذين جاهدوا فينا لنهدينهم"),
    ] {
        let out = generate(&ladder, seed, false);
        line(label, &out);
    }
}
