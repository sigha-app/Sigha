//! The rejection filters, the counter chooses among what survived.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::letters::{Alphabet, LetterLadder};

const WIDTH: usize = 6;
const LENGTHS: [usize; 5] = [6, 5, 4, 3, 2];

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

fn holds(mask: Mask, byte: u8) -> bool {
    mask[usize::from(byte) / 64] & (1u64 << (usize::from(byte) % 64)) != 0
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

    let ladder = LetterLadder::build(&train, &LENGTHS);
    // the rejection of every suffix, and of every prefix of the window
    let mut suffix: Vec<HashMap<u64, Mask>> = LENGTHS.iter().map(|_| HashMap::new()).collect();
    let mut prefix: Vec<HashMap<u64, Mask>> = LENGTHS.iter().map(|_| HashMap::new()).collect();
    for position in WIDTH..train.len() {
        let next = train[position];
        for (slot, length) in LENGTHS.iter().enumerate() {
            let key = fold(&train[position - length..position]);
            let cell = suffix[slot].entry(key).or_insert([0u64; 4]);
            let add = set(next);
            for word in 0..4 {
                cell[word] |= add[word];
            }
            let key = fold(&train[position - WIDTH..position - WIDTH + length]);
            let cell = prefix[slot].entry(key).or_insert([0u64; 4]);
            for word in 0..4 {
                cell[word] |= add[word];
            }
        }
    }
    let outside = {
        let mut mask = [u64::MAX; 4];
        for slot in n..256 {
            mask[slot / 64] &= !(1u64 << (slot % 64));
        }
        mask
    };

    for (name, with_prefix) in [("suffix rejections", false), ("suffix and prefix rejections", true)] {
        let allowed = |window: &[u8]| -> Mask {
            let mut pass = outside;
            for (slot, length) in LENGTHS.iter().enumerate() {
                if let Some(cell) = suffix[slot].get(&fold(&window[window.len() - length..])) {
                    for word in 0..4 {
                        pass[word] &= cell[word];
                    }
                }
                if with_prefix
                    && let Some(cell) = prefix[slot].get(&fold(&window[..*length]))
                {
                    for word in 0..4 {
                        pass[word] &= cell[word];
                    }
                }
            }
            pass
        };
        // the counter's choice among what survived: the counts of the longest suffix the ladder has
        let choose = |window: &[u8]| -> (u8, bool) {
            let pass = allowed(window);
            for (slot, length) in LENGTHS.iter().enumerate() {
                let key = fold(&window[window.len() - length..]);
                if let Some(cell) = ladder.table(slot).get(&key) {
                    let mut best: Option<(u8, u32)> = None;
                    for (token, times) in cell {
                        if !holds(pass, *token) {
                            continue;
                        }
                        if best.is_none_or(|(_, top)| *times > top) {
                            best = Some((*token, *times));
                        }
                    }
                    if let Some((token, _)) = best {
                        return (token, true);
                    }
                    // nothing survived the filter: fall back to the counter alone
                    if let Some((token, _)) = cell.iter().max_by_key(|(_, times)| *times) {
                        return (*token, false);
                    }
                }
            }
            (ladder.common(), false)
        };
        let mut right = 0usize;
        let mut total = 0usize;
        let mut filtered = 0usize;
        for position in WIDTH..test.len() {
            let (token, kept) = choose(&test[position - WIDTH..position]);
            if kept {
                filtered += 1;
            }
            if token == test[position] {
                right += 1;
            }
            total += 1;
        }
        println!("{label}, {name}: {right}/{total} = {:.2}%, the filter chose in {filtered} ({:.2}%)", 100.0 * right as f64 / total as f64, 100.0 * filtered as f64 / total as f64);

        for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
            let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
            while window.len() < WIDTH {
                window.insert(0, 0);
            }
            let mut written: Vec<u8> = Vec::new();
            for _ in 0..600 {
                let (token, _) = choose(&window);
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
        }
    }
}
