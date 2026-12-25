//! The key is the shape of the window's decomposition, not the letters in it.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::letters::Alphabet;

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

fn longest_match(written: &[u8], corpus: &[u8]) -> usize {
    let (mut low, mut high, mut best) = (1usize, written.len(), 0usize);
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

/// The shape of a window: its factorisation into what repeats inside it and what does not.
/// The letters themselves never reach the key.
fn shape(window: &[u8]) -> u64 {
    let mut lengths: Vec<u8> = Vec::new();
    let mut at = 0usize;
    while at < window.len() {
        let mut best = 0usize;
        for start in 0..at {
            let mut run = 0usize;
            while at + run < window.len() && window[start + run] == window[at + run] {
                run += 1;
            }
            best = best.max(run);
        }
        if best == 0 {
            lengths.push(1);
            at += 1;
        } else {
            lengths.push(best.min(255) as u8);
            at += best;
        }
    }
    let mut key = fold(&lengths);
    key ^= (lengths.len() as u64) << 56;
    key
}

fn main() {
    let label = std::env::args().nth(1).unwrap_or_else(|| "web".into());
    let (train_path, test_path) = if label == "quran" {
        ("/downloads/quran_train.txt", "/downloads/quran_test.txt")
    } else {
        ("/downloads/arabic_train.txt", "/downloads/arabic_test.txt")
    };
    let train_raw = std::fs::read(train_path).expect("train");
    let test_raw = std::fs::read(test_path).expect("test");
    let train: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train);
    let train = alphabet.encode(&train);
    let test = alphabet.encode(&test);

    for width in [6usize, 8] {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in width..train.len() {
            let cell = table.entry(shape(&train[position - width..position])).or_default();
            let next = train[position];
            match cell.iter_mut().find(|(token, _)| *token == next) {
                Some((_, count)) => *count += 1,
                None => cell.push((next, 1)),
            }
        }
        let read = |window: &[u8]| -> u8 {
            match table.get(&shape(window)) {
                Some(cell) => cell.iter().max_by_key(|(_, count)| *count).map(|(t, _)| *t).unwrap_or(0),
                None => 0,
            }
        };
        let mut right = 0usize;
        let mut total = 0usize;
        for position in width..test.len() {
            if read(&test[position - width..position]) == test[position] {
                right += 1;
            }
            total += 1;
        }
        println!("{label}, shape width {width}: {right}/{total} = {:.2}%, {} keys for {} windows", 100.0 * right as f64 / total as f64, table.len(), train.len() - width);

        let mut out: Vec<u8> = Vec::new();
        for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
            let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
            while window.len() < width {
                window.insert(0, 0);
            }
            let mut written: Vec<u8> = Vec::new();
            for _ in 0..600 {
                let token = read(&window);
                written.push(token);
                window.push(token);
                window.remove(0);
            }
            let longest = longest_match(&written, &train);
            let seen = grams(&train, 12);
            let found = written.windows(12).filter(|w| seen.contains(&fold(w))).count();
            let mut period = 0usize;
            for p in 1..=64 {
                let mut start = written.len();
                while start > p && written[start - 1] == written[start - 1 - p] {
                    start -= 1;
                }
                if written.len() - start >= 24 && written.len() - start >= 3 * p {
                    period = p;
                    break;
                }
            }
            let mut distinct = [false; 256];
            for t in &written {
                distinct[usize::from(*t)] = true;
            }
            let text: String = written.iter().map(|t| char::from_u32(alphabet.tokens[usize::from(*t)]).unwrap_or('?')).collect();
            println!("  seed {seed:?}: longest run {longest}, 12-gram {:.1}%, loop {period}, distinct {}/600", 100.0 * found as f64 / (written.len() - 11) as f64, distinct.iter().filter(|s| **s).count());
            println!("  raw {}", &text[..text.char_indices().nth(120).map(|(i, _)| i).unwrap_or(text.len())]);
            if width == 6 {
                out.extend_from_slice(&written);
            }
        }
        let _ = out;
    }

    let overlap = |a: &str, b: &str| -> f64 {
        let keys = |s: &str| -> HashSet<u64> {
            let symbols = alphabet.encode(&s.chars().map(|c| c as u32).collect::<Vec<u32>>());
            symbols.windows(6).map(shape).collect()
        };
        let (ka, kb) = (keys(a), keys(b));
        let both = ka.intersection(&kb).count();
        let either = ka.union(&kb).count();
        100.0 * both as f64 / either.max(1) as f64
    };
    println!("same meaning:  {:.1}% / {:.1}%", overlap("أعلنت وزارة التربية والتعليم نتائج", "نشرت الوزارة نتيجة التعليم"), overlap("ذهب الولد إلى المدرسة", "مشى الطفل نحو المدرسة"));
    println!("different:    {:.1}%", overlap("أعلنت وزارة التربية والتعليم نتائج", "أكلت تفاحة حمراء في الحديقة"));
}
