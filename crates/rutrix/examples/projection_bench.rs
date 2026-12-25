//! The key is not the input: a letter is coded by what it keeps company with.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::letters::Alphabet;

const BITS: usize = 64;
const NEAR: usize = 4;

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
    let n = alphabet.len();

    // one pass: what each letter keeps company with
    let mut together = vec![vec![0u32; n]; n];
    for position in 0..train.len() {
        let a = usize::from(train[position]);
        let from = position.saturating_sub(NEAR);
        let to = (position + NEAR + 1).min(train.len());
        for other in from..to {
            if other != position {
                together[a][usize::from(train[other])] += 1;
            }
        }
    }
    // the code of a letter: its company profile, pushed down onto sixty-four directions
    let mut sign = vec![vec![0i32; n]; BITS];
    let mut seed = 0x243f_6a88_85a3_08d3u64;
    for row in sign.iter_mut() {
        for slot in row.iter_mut() {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *slot = if seed & 1 == 0 { -1 } else { 1 };
        }
    }
    let mut code = vec![vec![0i32; BITS]; n];
    for a in 0..n {
        for d in 0..BITS {
            let mut sum = 0i64;
            for other in 0..n {
                sum += i64::from(together[a][other]) * i64::from(sign[d][other]);
            }
            code[a][d] = (sum / 64) as i32;
        }
    }

    let key_of = |window: &[u8]| -> u64 {
        let mut total = vec![0i64; BITS];
        for token in window {
            for d in 0..BITS {
                total[d] += i64::from(code[usize::from(*token)][d]);
            }
        }
        let mut key = 0u64;
        for (d, value) in total.iter().enumerate().take(BITS) {
            if *value > 0 {
                key |= 1u64 << d;
            }
        }
        key
    };

    for width in [4usize, 6, 8] {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in width..train.len() {
            let cell = table.entry(key_of(&train[position - width..position])).or_default();
            let next = train[position];
            match cell.iter_mut().find(|(token, _)| *token == next) {
                Some((_, count)) => *count += 1,
                None => cell.push((next, 1)),
            }
        }
        let read = |window: &[u8]| -> u8 {
            match table.get(&key_of(window)) {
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
        println!("{label}, projected key width {width}: {right}/{total} = {:.2}%, {} distinct keys of {} windows", 100.0 * right as f64 / total as f64, table.len(), train.len() - width);

        let mut window: Vec<u8> = alphabet.encode(&"أعلنت وزارة التربية والتعليم نتائج".chars().map(|c| c as u32).collect::<Vec<u32>>());
        while window.len() < width {
            window.insert(0, 0);
        }
        let mut out: Vec<u8> = Vec::new();
        for _ in 0..600 {
            let token = read(&window);
            out.push(token);
            window.push(token);
            window.remove(0);
        }
        let longest = longest_match(&out, &train);
        let seen = grams(&train, 12);
        let found = out.windows(12).filter(|w| seen.contains(&fold(w))).count();
        println!("  wrote 600: longest literal run {longest} letters, 12-gram copied {:.1}%", 100.0 * found as f64 / (out.len() - 11) as f64);
        if width == 4 {
            let text: String = out.iter().map(|t| char::from_u32(alphabet.tokens[usize::from(*t)]).unwrap_or('?')).collect();
            let mut period = 0usize;
            for p in 1..=64 {
                let mut start = out.len();
                while start > p && out[start - 1] == out[start - 1 - p] {
                    start -= 1;
                }
                if out.len() - start >= 24 && out.len() - start >= 3 * p {
                    period = p;
                    break;
                }
            }
            let mut seen = [false; 256];
            for t in &out { seen[usize::from(*t)] = true; }
            println!("  loop {period}, distinct {}/600", seen.iter().filter(|s| **s).count());
            println!("  raw {}", &text[..text.char_indices().nth(200).map(|(i, _)| i).unwrap_or(text.len())]);
        }
    }

    // does the same meaning give the same key?
    let jaccard = |a: &str, b: &str| -> f64 {
        let ea = alphabet.encode(&a.chars().map(|c| c as u32).collect::<Vec<u32>>());
        let eb = alphabet.encode(&b.chars().map(|c| c as u32).collect::<Vec<u32>>());
        let ka = key_of(&ea);
        let kb = key_of(&eb);
        let both = (ka & kb).count_ones();
        let either = (ka | kb).count_ones();
        100.0 * f64::from(both) / f64::from(either.max(1))
    };
    println!("same meaning, different words:");
    println!("  أعلنت وزارة التربية والتعليم نتائج / نشرت الوزارة نتيجة التعليم: {:.1}% of bits", jaccard("أعلنت وزارة التربية والتعليم نتائج", "نشرت الوزارة نتيجة التعليم"));
    println!("  ذهب الولد إلى المدرسة / مشى الطفل نحو المدرسة: {:.1}% of bits", jaccard("ذهب الولد إلى المدرسة", "مشى الطفل نحو المدرسة"));
    println!("different meaning:");
    println!("  أعلنت وزارة التربية والتعليم نتائج / أكلت تفاحة حمراء في الحديقة: {:.1}% of bits", jaccard("أعلنت وزارة التربية والتعليم نتائج", "أكلت تفاحة حمراء في الحديقة"));
}
