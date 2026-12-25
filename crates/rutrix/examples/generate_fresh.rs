//! The ladder writing from seeds that are not the corpus: modern Arabic, Egyptian, and mine.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::pattern::{Ladder, Pass};

const LONG: usize = 32;
const LENGTH: usize = 200;

fn generate(ladder: &Ladder, seed: &[u8]) -> (Vec<u8>, Vec<usize>) {
    let start = seed.len().saturating_sub(LONG);
    let mut window: Vec<u32> = seed[start..].iter().map(|b| u32::from(*b)).collect();
    let mut out = Vec::with_capacity(LENGTH);
    let mut levels = Vec::with_capacity(LENGTH);
    for _ in 0..LENGTH {
        let (byte, level) = ladder.read(&window);
        out.push(byte);
        levels.push(level.length);
        window.push(u32::from(byte));
        window.remove(0);
    }
    (out, levels)
}

fn report(label: &str, seed: &str, ladder: &Ladder) {
    let (out, levels) = generate(ladder, seed.as_bytes());
    let mut arabic = 0usize;
    let mut broken = 0usize;
    for chunk in out.utf8_chunks() {
        arabic += chunk.valid().chars().filter(|c| ('\u{0600}'..='\u{06ff}').contains(c)).count();
        broken += chunk.invalid().len();
    }
    let mut tally = [0usize; 5];
    for level in &levels {
        let slot = match level {
            32 => 0,
            16 => 1,
            8 => 2,
            4 => 3,
            _ => 4,
        };
        tally[slot] += 1;
    }
    let mut counts = [0usize; 256];
    for byte in &out {
        counts[usize::from(*byte)] += 1;
    }
    let (common, times) = counts
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, n)| if *n > acc.1 { (i, *n) } else { acc });
    println!("--- {label}");
    println!("seed: {seed}");
    println!("{}", String::from_utf8_lossy(&out));
    println!(
        "arabic letters {arabic}, broken bytes {broken}, most common byte {common:#04x} x{times}, levels 32/16/8/4/majority {}/{}/{}/{}/{}",
        tally[0], tally[1], tally[2], tally[3], tally[4]
    );
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let ladder = Ladder::build(&train, Pass::binary(3), &[32, 16, 8, 4]).with_ratio(0.0);
    report("modern standard arabic", "أعلنت وزارة التربية والتعليم نتائج", &ladder);
    report("egyptian", "النهاردة الجو حر قوي وانا رايح", &ladder);
    report("mine", "هذه جملة كتبتها الآن ولا توجد", &ladder);
}
