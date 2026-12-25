//! A search over the family: alphabet, window lengths, filter, choice, key.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::letters::Alphabet;

type Mask = [u64; 4];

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

fn set(byte: u8) -> Mask {
    let mut mask = [0u64; 4];
    mask[usize::from(byte) / 64] |= 1u64 << (usize::from(byte) % 64);
    mask
}

fn holds(mask: Mask, byte: u8) -> bool {
    mask[usize::from(byte) / 64] & (1u64 << (usize::from(byte) % 64)) != 0
}

/// z mod d in the Eisenstein integers.
fn class(z: i64, a: i64, b: i64) -> u64 {
    let norm = a * a - a * b + b * b;
    let u = (z * (a - b)) as f64 / norm as f64;
    let v = (-z * b) as f64 / norm as f64;
    let (u, v) = (u.round() as i64, v.round() as i64);
    let re = z - a * u + b * v;
    let im = b * v - a * v - b * u;
    ((re as u64 & 0xffff_ffff) << 32) | (im as u64 & 0xffff_ffff)
}

struct Shape {
    lengths: Vec<usize>,
    filter: bool,
    modulus: Option<(i64, i64)>,
    tables: Vec<HashMap<u64, Vec<(u8, u32)>>>,
    allowed: Vec<HashMap<u64, Mask>>,
    common: u8,
    base: i64,
}

impl Shape {
    fn key_of(&self, window: &[u8], length: usize) -> u64 {
        let slice = &window[window.len() - length..];
        match self.modulus {
            None => fold(slice),
            Some((a, b)) => {
                let mut z = 0i64;
                for token in slice {
                    z = z * self.base + i64::from(*token);
                }
                class(z, a, b)
            }
        }
    }

    fn build(train: &[u8], lengths: Vec<usize>, filter: bool, modulus: Option<(i64, i64)>, base: i64) -> Self {
        let longest = *lengths.first().expect("a length");
        let mut shape = Self {
            tables: lengths.iter().map(|_| HashMap::new()).collect(),
            allowed: lengths.iter().map(|_| HashMap::new()).collect(),
            lengths,
            filter,
            modulus,
            common: 0,
            base,
        };
        let mut counts = [0u32; 256];
        for position in longest..train.len() {
            let next = train[position];
            counts[usize::from(next)] += 1;
            for slot in 0..shape.lengths.len() {
                let length = shape.lengths[slot];
                let key = shape.key_of(&train[position - length..position], length);
                let cell = shape.tables[slot].entry(key).or_default();
                match cell.iter_mut().find(|(token, _)| *token == next) {
                    Some((_, times)) => *times += 1,
                    None => cell.push((next, 1)),
                }
                if filter {
                    let cell = shape.allowed[slot].entry(key).or_insert([0u64; 4]);
                    let add = set(next);
                    for word in 0..4 {
                        cell[word] |= add[word];
                    }
                }
            }
        }
        shape.common = (0..256).max_by_key(|slot| counts[*slot]).unwrap_or(0) as u8;
        shape
    }

    fn read(&self, window: &[u8]) -> u8 {
        for (slot, length) in self.lengths.iter().enumerate() {
            if window.len() < *length {
                continue;
            }
            let key = self.key_of(window, *length);
            if let Some(cell) = self.tables[slot].get(&key) {
                if self.filter {
                    let mut pass = [u64::MAX; 4];
                    for (inner, inner_length) in self.lengths.iter().enumerate() {
                        if let Some(allowed) = self.allowed[inner].get(&self.key_of(window, *inner_length)) {
                            for word in 0..4 {
                                pass[word] &= allowed[word];
                            }
                        }
                    }
                    if let Some((token, _)) = cell
                        .iter()
                        .filter(|(token, _)| holds(pass, *token))
                        .max_by_key(|(_, times)| *times)
                    {
                        return *token;
                    }
                }
                return cell.iter().max_by_key(|(_, times)| *times).map(|(t, _)| *t).unwrap_or(self.common);
            }
        }
        self.common
    }

    fn cells(&self) -> usize {
        self.tables.iter().map(|t| t.len()).sum()
    }
}

fn run(alphabet_kind: &str, train_raw: &[u8], test_raw: &[u8], lengths: Vec<usize>, filter: bool, modulus: Option<(i64, i64)>) -> (f64, Vec<u8>, Vec<u8>, usize) {
    let (train, test, base): (Vec<u8>, Vec<u8>, i64) = if alphabet_kind == "bytes" {
        (train_raw.to_vec(), test_raw.to_vec(), 256)
    } else {
        let train_letters: Vec<u32> = String::from_utf8_lossy(train_raw).chars().map(|c| c as u32).collect();
        let test_letters: Vec<u32> = String::from_utf8_lossy(test_raw).chars().map(|c| c as u32).collect();
        let alphabet = Alphabet::from(&train_letters);
        let base = alphabet.len() as i64;
        (alphabet.encode(&train_letters), alphabet.encode(&test_letters), base)
    };
    let shape = Shape::build(&train, lengths, filter, modulus, base);
    let width = *shape.lengths.first().expect("a length");
    let mut right = 0usize;
    let mut total = 0usize;
    for position in width..test.len() {
        if shape.read(&test[position - width..position]) == test[position] {
            right += 1;
        }
        total += 1;
    }
    let accuracy = 100.0 * right as f64 / total as f64;
    let mut window: Vec<u8> = if alphabet_kind == "bytes" {
        "أعلنت وزارة التربية والتعليم نتائج".as_bytes()[..width.min("أعلنت وزارة التربية والتعليم نتائج".len())].to_vec()
    } else {
        let train_letters: Vec<u32> = String::from_utf8_lossy(train_raw).chars().map(|c| c as u32).collect();
        let alphabet = Alphabet::from(&train_letters);
        alphabet.encode(&"أعلنت وزارة التربية والتعليم نتائج".chars().map(|c| c as u32).collect::<Vec<u32>>())
    };
    while window.len() < width {
        window.insert(0, 0);
    }
    let mut written: Vec<u8> = Vec::new();
    for _ in 0..600 {
        let token = shape.read(&window);
        written.push(token);
        window.push(token);
        window.remove(0);
    }
    (accuracy, written, train, shape.cells())
}

fn main() {
    let kind = std::env::args().nth(1).unwrap_or_else(|| "letters".into());
    let web_train = std::fs::read("/downloads/arabic_train.txt").expect("web train");
    let web_test = std::fs::read("/downloads/arabic_test.txt").expect("web test");
    let quran_train = std::fs::read("/downloads/quran_train.txt").expect("quran train");
    let quran_test = std::fs::read("/downloads/quran_test.txt").expect("quran test");

    let sets: [&[usize]; 6] = [&[2], &[4, 2], &[6, 4, 2], &[8, 4, 2], &[16, 8, 4, 2], &[32, 16, 8, 4, 2]];
    println!("alphabet,lengths,filter,key,acc_web,acc_quran,acc_avg,copy12,loop,longest,cells");
    for lengths in sets {
        for filter in [false, true] {
            for modulus in [None, Some((470i64, 1i64))] {
                let (web_acc, written, web_train_symbols, cells) = run(&kind, &web_train, &web_test, lengths.to_vec(), filter, modulus);
                let (quran_acc, _, _, _) = run(&kind, &quran_train, &quran_test, lengths.to_vec(), filter, modulus);
                let seen12 = grams(&web_train_symbols, 12);
                let found = written.windows(12).filter(|w| seen12.contains(&fold(w))).count();
                let copy = 100.0 * found as f64 / (written.len() - 11) as f64;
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
                let longest = longest_match(&written, &web_train_symbols);
                println!(
                    "{kind},{lengths:?},{filter},{},{web_acc:.2},{quran_acc:.2},{:.2},{copy:.1},{period},{longest},{}",
                    if modulus.is_some() { "mod" } else { "exact" },
                    (web_acc + quran_acc) / 2.0,
                    cells,
                );
            }
        }
    }
}
