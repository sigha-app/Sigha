//! Counted in both directions: what came after a context, and what came before it.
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

type Mask = [u64; 4];

fn set(byte: u8) -> Mask {
    let mut mask = [0u64; 4];
    mask[usize::from(byte) / 64] |= 1u64 << (usize::from(byte) % 64);
    mask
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

    // one cell a context, holding what came after it and what came before it
    let mut after: HashMap<u64, Mask> = HashMap::new();
    let mut before: HashMap<u64, Mask> = HashMap::new();
    let mut examples = 0usize;
    for position in WIDTH..train.len() {
        examples += 1;
        let next = train[position];
        let key = fold(&train[position - WIDTH..position]);
        let cell = after.entry(key).or_insert([0u64; 4]);
        let add = set(next);
        for word in 0..4 {
            cell[word] |= add[word];
        }
        // the same appearance counted the other way: the letters that preceded this window
        if position + 1 < train.len() {
            let right = fold(&train[position - WIDTH + 1..=position]);
            let cell = before.entry(right).or_insert([0u64; 4]);
            let add = set(train[position - WIDTH]);
            for word in 0..4 {
                cell[word] |= add[word];
            }
        }
    }
    println!("{label}: {examples} examples, {} cells forward, {} cells backward, {} cells in all", after.len(), before.len(), after.len() + before.len());

    let outside = {
        let mut mask = [u64::MAX; 4];
        for slot in n..256 {
            mask[slot / 64] &= !(1u64 << (slot % 64));
        }
        mask
    };

    let forward = |window: &[u8]| -> Mask {
        let mut mask = outside;
        if let Some(cell) = after.get(&fold(window)) {
            for word in 0..4 {
                mask[word] &= cell[word];
            }
        }
        mask
    };
    let backward = |window: &[u8]| -> Mask {
        let mut mask = outside;
        if let Some(cell) = before.get(&fold(window)) {
            for word in 0..4 {
                mask[word] &= cell[word];
            }
        }
        mask
    };

    let (mut one, mut one_right, mut many, mut many_size, mut none, mut right, mut total, mut agree) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let mut both_known = 0usize;
    for position in WIDTH..test.len() {
        let truth = test[position];
        let f = forward(&test[position - WIDTH..position]);
        let b = if position + 1 < test.len() && position + WIDTH < test.len() {
            backward(&test[position + 1..position + 1 + WIDTH])
        } else {
            outside
        };
        total += 1;
        let mut both = f;
        let known = after.contains_key(&fold(&test[position - WIDTH..position]))
            && position + WIDTH < test.len()
            && before.contains_key(&fold(&test[position + 1..position + 1 + WIDTH]));
        if known {
            both_known += 1;
        }
        for word in 0..4 {
            both[word] &= b[word];
        }
        if count(f) == 1 && count(b) == 1 && lowest(f) == lowest(b) {
            agree += 1;
        }
        match count(both) {
            0 => none += 1,
            1 => {
                one += 1;
                if lowest(both) == Some(truth) {
                    one_right += 1;
                }
            }
            size => {
                many += 1;
                many_size += size as usize;
            }
        }
        if (both[usize::from(truth) / 64] >> (usize::from(truth) % 64)) & 1 == 1 {
            right += 1;
        }
    }
    println!("  both contexts known: {both_known} ({:.2}%)", 100.0 * both_known as f64 / total as f64);
    println!("  the two directions named the same single letter: {agree} ({:.2}%)", 100.0 * agree as f64 / total as f64);
    println!("  solved to one: {one} ({:.2}%), of them right {one_right} ({:.2}%), {:.2}% of all", 100.0 * one as f64 / total as f64, 100.0 * one_right as f64 / one.max(1) as f64, 100.0 * one_right as f64 / total as f64);
    println!("  left more than one: {many} ({:.2}%), mean {:.2}", 100.0 * many as f64 / total as f64, many_size as f64 / many.max(1) as f64);
    println!("  refused everything: {none} ({:.2}%)", 100.0 * none as f64 / total as f64);
    println!("  the truth survived both: {right} ({:.2}%)", 100.0 * right as f64 / total as f64);

    // forward only, which is all a writer can use
    let mut written_right = 0usize;
    let mut out: Vec<u8> = Vec::new();
    for position in WIDTH..test.len() {
        if lowest(forward(&test[position - WIDTH..position])) == Some(test[position]) {
            written_right += 1;
        }
    }
    println!("  forward only: {written_right}/{total} = {:.2}%", 100.0 * written_right as f64 / total as f64);

    for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
        let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
        while window.len() < WIDTH {
            window.insert(0, 0);
        }
        let mut written: Vec<u8> = Vec::new();
        for _ in 0..600 {
            let token = lowest(forward(&window)).unwrap_or(0);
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

    let together = |a: &str, b: &str| -> f64 {
        let mask = |s: &str| -> Mask {
            let symbols = alphabet.encode(&s.chars().map(|c| c as u32).collect::<Vec<u32>>());
            let mut all = [0u64; 4];
            for position in WIDTH..symbols.len() {
                let f = forward(&symbols[position - WIDTH..position]);
                for word in 0..4 {
                    all[word] |= f[word];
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
