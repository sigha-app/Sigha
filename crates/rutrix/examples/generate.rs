//! The ladder writing: a seed of thirty-two bytes, two hundred bytes after it, printed as they
//! come and never corrected.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::pattern::{Ladder, Pass};

const SEED: usize = 32;
const LENGTH: usize = 200;

fn generate(ladder: &Ladder, seed: &[u8]) -> (Vec<u8>, Vec<usize>) {
    // the pass folds thirty-two bytes, so the seed is the last thirty-two of whatever came
    let start = seed.len().saturating_sub(SEED);
    let mut window: Vec<u32> = seed[start..].iter().map(|b| u32::from(*b)).collect();
    let mut out = Vec::with_capacity(LENGTH);
    let mut levels = Vec::with_capacity(LENGTH);
    for _ in 0..LENGTH {
        let (byte, level) = ladder.read(&window);
        out.push(byte);
        levels.push(level.length);
        window.push(u32::from(byte));
        if window.len() > SEED {
            window.remove(0);
        }
    }
    (out, levels)
}

fn show(label: &str, bytes: &[u8], levels: &[usize], truth: Option<&[u8]>) {
    println!("--- {label}");
    println!("{}", String::from_utf8_lossy(bytes));
    let mut tally = [0usize; 5];
    for level in levels {
        let slot = match level {
            32 => 0,
            16 => 1,
            8 => 2,
            4 => 3,
            _ => 4,
        };
        tally[slot] += 1;
    }
    let mut line = format!("levels 32/16/8/4/majority: {}/{}/{}/{}/{}", tally[0], tally[1], tally[2], tally[3], tally[4]);
    if let Some(truth) = truth {
        let right = bytes.iter().zip(truth.iter()).filter(|(a, b)| a == b).count();
        line.push_str(&format!("; {right}/{LENGTH} bytes as the text has them = {:.1}%", 100.0 * right as f64 / LENGTH as f64));
    }
    println!("{line}");
    let hex: Vec<String> = bytes.iter().take(48).map(|b| format!("{b:02x}")).collect();
    println!("first forty-eight bytes: {}", hex.join(" "));
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let ladder = Ladder::build(&train, Pass::binary(3), &[32, 16, 8, 4]);

    let middle = test.len() / 2;
    let later = test.len() * 3 / 4;
    for (label, start) in [("first bytes", 0usize), ("middle", middle), ("three quarters in", later)] {
        let seed = &test[start..start + SEED];
        let truth = &test[start + SEED..(start + SEED + LENGTH).min(test.len())];
        let (out, levels) = generate(&ladder, seed);
        show(&format!("{label} at {start}"), &out, &levels, Some(truth));
        println!("seed: {}", String::from_utf8_lossy(seed));
    }

    let free = b"the ladder writes what it has read and nothing else.";
    let (out, levels) = generate(&ladder, free);
    show("free, from a sentence of my own", &out, &levels, None);
}
