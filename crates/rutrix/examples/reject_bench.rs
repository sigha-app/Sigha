//! Store the rejection, not the example: what a context never led to.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::letters::Alphabet;

const WIDTH: usize = 6;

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

/// A set of letters, four words.
type Mask = [u64; 4];

fn set(byte: u8) -> Mask {
    let mut mask = [0u64; 4];
    mask[usize::from(byte) / 64] |= 1u64 << (usize::from(byte) % 64);
    mask
}

fn holds(mask: Mask, byte: u8) -> bool {
    mask[usize::from(byte) / 64] & (1u64 << (usize::from(byte) % 64)) != 0
}

fn count(mask: Mask) -> u32 {
    mask.iter().map(|w| w.count_ones()).sum()
}

fn lowest(mask: Mask) -> Option<u8> {
    for (slot, word) in mask.iter().enumerate() {
        if *word != 0 {
            return Some((slot * 64 + word.trailing_zeros() as usize) as u8);
        }
    }
    None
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

    // the seen set of every suffix length, as a map from the suffix to what it allowed
    let lengths = [WIDTH, WIDTH - 1, WIDTH - 2, WIDTH - 3, WIDTH - 4];
    let mut seen: Vec<HashMap<u64, Mask>> = lengths.iter().map(|_| HashMap::new()).collect();
    let mut examples = 0usize;
    for position in WIDTH..train.len() {
        examples += 1;
        let next = train[position];
        for (slot, length) in lengths.iter().enumerate() {
            let key = fold(&train[position - length..position]);
            let cell = seen[slot].entry(key).or_insert([0u64; 4]);
            let add = set(next);
            for word in 0..4 {
                cell[word] |= add[word];
            }
        }
    }
    let stored: usize = seen.iter().map(|map| map.len()).sum();
    let inequalities: usize = seen.iter().map(|map| map.len() * 4).sum();
    println!("{label}: {examples} examples, {stored} inequalities kept ({inequalities} words), ratio {:.1} examples to one", examples as f64 / stored as f64);

    let allowed = |window: &[u8]| -> Mask {
        let mut pass = [u64::MAX; 4];
        for (slot, length) in lengths.iter().enumerate() {
            if window.len() < *length {
                continue;
            }
            let key = fold(&window[window.len() - length..]);
            if let Some(cell) = seen[slot].get(&key) {
                for word in 0..4 {
                    pass[word] &= cell[word];
                }
            }
        }
        // letters outside the alphabet are refused outright
        for slot in n..256 {
            pass[slot / 64] &= !(1u64 << (slot % 64));
        }
        pass
    };

    let mut right = 0usize;
    let mut total = 0usize;
    let mut one = 0usize;
    let mut one_right = 0usize;
    let mut many = 0usize;
    let mut many_size = 0usize;
    let mut none = 0usize;
    let mut written_right = 0usize;
    for position in WIDTH..test.len() {
        let window = &test[position - WIDTH..position];
        let truth = test[position];
        let pass = allowed(window);
        total += 1;
        match count(pass) {
            0 => none += 1,
            1 => {
                one += 1;
                if lowest(pass) == Some(truth) {
                    one_right += 1;
                }
            }
            size => {
                many += 1;
                many_size += size as usize;
            }
        }
        if holds(pass, truth) {
            right += 1;
        }
        if lowest(pass) == Some(truth) {
            written_right += 1;
        }
    }
    println!("  accuracy of the write rule: {written_right}/{total} = {:.2}%", 100.0 * written_right as f64 / total as f64);
    println!("  solved to one: {one} ({:.2}%), of them right {one_right} ({:.2}%)", 100.0 * one as f64 / total as f64, 100.0 * one_right as f64 / one.max(1) as f64);
    println!("  left more than one: {many} ({:.2}%), mean {:.2} letters", 100.0 * many as f64 / total as f64, many_size as f64 / many.max(1) as f64);
    println!("  refused everything: {none} ({:.2}%)", 100.0 * none as f64 / total as f64);
    println!("  the truth survived the rejections: {right} ({:.2}%)", 100.0 * right as f64 / total as f64);

    let mut out: Vec<u8> = Vec::new();
    let mut unsolved = 0usize;
    for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
        let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
        while window.len() < WIDTH {
            window.insert(0, 0);
        }
        let mut written: Vec<u8> = Vec::new();
        for _ in 0..600 {
            let pass = allowed(&window);
            let token = lowest(pass).unwrap_or(0);
            if count(pass) != 1 {
                unsolved += 1;
            }
            written.push(token);
            window.push(token);
            window.remove(0);
        }
        let longest = longest_match(&written, &train);
        let seen12 = grams(&train, 12);
        let found = written.windows(12).filter(|w| seen12.contains(&fold(w))).count();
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
        out.extend_from_slice(&written);
    }
    let _ = out;
    let _ = unsolved;

    let together = |a: &str, b: &str| -> f64 {
        let mask = |s: &str| -> Mask {
            let symbols = alphabet.encode(&s.chars().map(|c| c as u32).collect::<Vec<u32>>());
            let mut all = [0u64; 4];
            for position in WIDTH.min(symbols.len())..symbols.len() {
                let pass = allowed(&symbols[position - WIDTH..position]);
                for word in 0..4 {
                    all[word] |= pass[word];
                }
            }
            all
        };
        let (ma, mb) = (mask(a), mask(b));
        let mut both = 0u32;
        let mut either = 0u32;
        for word in 0..4 {
            both += (ma[word] & mb[word]).count_ones();
            either += (ma[word] | mb[word]).count_ones();
        }
        100.0 * f64::from(both) / f64::from(either.max(1))
    };
    println!("same meaning:  {:.1}% / {:.1}%", together("أعلنت وزارة التربية والتعليم نتائج", "نشرت الوزارة نتيجة التعليم"), together("ذهب الولد إلى المدرسة", "مشى الطفل نحو المدرسة"));
    println!("different:    {:.1}%", together("أعلنت وزارة التربية والتعليم نتائج", "أكلت تفاحة حمراء في الحديقة"));
}
