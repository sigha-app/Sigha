//! The ladder over letters, at three window widths, on a corpus and on what it writes.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::letters::{Alphabet, LetterLadder};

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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let train_path = args.get(1).cloned().unwrap_or_else(|| "/downloads/quran_train.txt".into());
    let test_path = args.get(2).cloned().unwrap_or_else(|| "/downloads/quran_test.txt".into());
    let label = args.get(3).cloned().unwrap_or_else(|| "quran".into());
    let train_raw = std::fs::read(&train_path).expect("train");
    let test_raw = std::fs::read(&test_path).expect("test");
    let train: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train);
    println!("{label}: {} letters in the training text, {:.2}% of the held-out letters are among them", alphabet.len(), 100.0 * alphabet.covers(&test) as f64 / test.len() as f64);
    let train = alphabet.encode(&train);
    let test = alphabet.encode(&test);
    let show = |symbols: &[u8]| -> String {
        symbols.iter().map(|s| char::from_u32(alphabet.tokens[usize::from(*s)]).unwrap_or('?')).collect()
    };

    for width in [8usize, 16, 32] {
        let ladder = LetterLadder::build(&train, &[width]);
        let mut right = 0usize;
        let mut total = 0usize;
        for position in width..test.len() {
            if ladder.read(&test[position - width..position]) == test[position] {
                right += 1;
            }
            total += 1;
        }
        let mut best = f64::INFINITY;
        for _ in 0..3 {
            let started = std::time::Instant::now();
            let mut sum = 0u64;
            for position in width..test.len() {
                sum += u64::from(ladder.read(&test[position - width..position]));
            }
            best = best.min(started.elapsed().as_secs_f64() * 2.7e9 / (test.len() - width) as f64);
            let _ = sum;
        }
        println!("  window {width}: {right}/{total} = {:.2}%, {best:.0} cycles a letter", 100.0 * right as f64 / total as f64);
    }

    // the ladder at every width at once
    let ladder = LetterLadder::build(&train, &[32, 16, 8, 4, 2]);
    let mut full_right = 0usize;
    let mut full_total = 0usize;
    let mut levels: HashMap<usize, usize> = HashMap::new();
    for position in 32..test.len() {
        let (token, length) = ladder.read_at(&test[position - 32..position]);
        if token == test[position] {
            full_right += 1;
        }
        *levels.entry(length).or_insert(0) += 1;
        full_total += 1;
    }
    let mut ranked: Vec<(usize, usize)> = levels.into_iter().collect();
    ranked.sort_by_key(|entry| std::cmp::Reverse(entry.0));
    println!("  answers by window length (32/16/8/4/2/none): {ranked:?}");
    println!("  ladder 32/16/8/4/2: {full_right}/{full_total} = {:.2}%", 100.0 * full_right as f64 / full_total as f64);
    let total = test.len() - 32;
    println!("  the most common letter alone: {:.2}%", 100.0 * test[32..].iter().filter(|t| **t == ladder.common()).count() as f64 / total as f64);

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
        let (period, at) = loop_of(&out);
        let mut seen = [false; 256];
        for token in &out {
            seen[usize::from(*token)] = true;
        }
        let distinct = seen.iter().filter(|s| **s).count();
        let text = show(&out);
        let cut = text.char_indices().nth(200).map(|(i, _)| i).unwrap_or(text.len());
        let later = text.char_indices().nth(400).map(|(i, _)| i).unwrap_or(text.len());
        println!("{name}: loop {period} at {at}, distinct {distinct}/600, repeated 2/3/4-grams {}/{}/{}", repeated(&out, 2), repeated(&out, 3), repeated(&out, 4));
        println!("  first 200 {}", &text[..cut]);
        println!("  later 200 {}", &text[later.min(text.len())..]);
    }
}
