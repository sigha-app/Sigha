//! The ladder falling back, and the ladder composing: does the split of the window help?
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::pattern::{Ladder, Pass};

const LONG: usize = 32;
const LENGTH: usize = 200;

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

    let mut plain_right = 0usize;
    let mut composed_right = 0usize;
    let mut composed = 0usize;
    let mut composed_hit = 0usize;
    for (tokens, truth) in &windows {
        if ladder.read(tokens).0 == *truth {
            plain_right += 1;
        }
        let (byte, _, was_composed) = ladder.read_composed(tokens);
        if was_composed {
            composed += 1;
            if byte == *truth {
                composed_hit += 1;
            }
        }
        if byte == *truth {
            composed_right += 1;
        }
    }
    println!("fallback: {plain_right}/{} = {:.2}%", windows.len(), 100.0 * plain_right as f64 / windows.len() as f64);
    println!(
        "composed: {composed_right}/{} = {:.2}%; composition answered {composed} windows ({:.2}%), right {composed_hit} = {:.2}% of them",
        windows.len(),
        100.0 * composed_right as f64 / windows.len() as f64,
        100.0 * composed as f64 / windows.len() as f64,
        100.0 * composed_hit as f64 / composed.max(1) as f64
    );

    for (label, composed_mode) in [("fallback", false), ("composed", true)] {
        let mut best = f64::INFINITY;
        for _ in 0..3 {
            let started = std::time::Instant::now();
            let mut acc = 0u64;
            for (tokens, _) in &windows {
                let byte = if composed_mode { ladder.read_composed(tokens).0 } else { ladder.read(tokens).0 };
                acc = acc.wrapping_add(u64::from(byte));
            }
            let cycles = started.elapsed().as_secs_f64() * 2.7e9 / windows.len() as f64;
            std::hint::black_box(acc);
            best = best.min(cycles);
        }
        println!("{label}: {best:.0} cycles a byte");
    }

    for (label, seed) in [
        ("modern standard arabic", "أعلنت وزارة التربية والتعليم نتائج"),
        ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
    ] {
        for (mode, composed_mode) in [("fallback", false), ("composed", true)] {
            let bytes = seed.as_bytes();
            let start = bytes.len().saturating_sub(LONG);
            let mut window: Vec<u32> = bytes[start..].iter().map(|b| u32::from(*b)).collect();
            let mut out = Vec::with_capacity(LENGTH);
            for _ in 0..LENGTH {
                let byte = if composed_mode { ladder.read_composed(&window).0 } else { ladder.read(&window).0 };
                out.push(byte);
                window.push(u32::from(byte));
                window.remove(0);
            }
            let mut arabic = 0usize;
            let mut broken = 0usize;
            for chunk in out.utf8_chunks() {
                arabic += chunk.valid().chars().filter(|c| ('\u{0600}'..='\u{06ff}').contains(c)).count();
                broken += chunk.invalid().len();
            }
            println!("--- {label}, {mode}: arabic {arabic}, broken {broken}");
            println!("{}", String::from_utf8_lossy(&out));
        }
    }
}
