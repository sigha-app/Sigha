//! Is what the ladder writes new, or is it a passage of the corpus?
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashSet;

use rutrix::letters::{Alphabet, LetterLadder};

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn grams(text: &[u8], n: usize) -> HashSet<u64> {
    text.windows(n).map(fold).collect()
}

/// The longest run of letters that appears in both.
fn longest_match(written: &[u8], corpus: &[u8]) -> usize {
    let mut low = 1usize;
    let mut high = written.len();
    let mut best = 0usize;
    while low <= high {
        let middle = (low + high) / 2;
        let seen = grams(corpus, middle);
        if written.windows(middle).any(|window| seen.contains(&fold(window))) {
            best = middle;
            low = middle + 1;
        } else {
            high = middle - 1;
        }
    }
    best
}

fn main() {
    for (label, train_path, test_path) in [
        ("quran", "/downloads/quran_train.txt", "/downloads/quran_test.txt"),
        ("web", "/downloads/arabic_train.txt", "/downloads/arabic_test.txt"),
    ] {
        let train_raw = std::fs::read(train_path).expect("train");
        let train: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
        let alphabet = Alphabet::from(&train);
        let train = alphabet.encode(&train);
        let ladder = LetterLadder::build(&train, &[32, 16, 8, 4, 2]);
        let _ = test_path;
        for (name, seed) in [
            ("modern", "أعلنت وزارة التربية والتعليم نتائج"),
            ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
        ] {
            let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
            let mut out: Vec<u8> = Vec::new();
            for _ in 0..600 {
                let token = ladder.read(&window);
                out.push(token);
                window.push(token);
                if window.len() > 32 {
                    window.remove(0);
                }
            }
            let longest = longest_match(&out, &train);
            let mut shares = Vec::new();
            for n in [3usize, 6, 12] {
                let seen = grams(&train, n);
                let total = out.len() - n + 1;
                let found = out.windows(n).filter(|window| seen.contains(&fold(window))).count();
                shares.push(format!("{n}-gram {:.1}%", 100.0 * found as f64 / total as f64));
            }
            println!("{label} / {name}: longest literal run {longest} letters, {}", shares.join(", "));
        }
    }
}
