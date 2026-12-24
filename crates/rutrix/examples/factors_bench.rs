//! The cell as a relation: a window is its factors, and the byte is the product of what the
//! factors say, in integers.

use std::collections::{HashMap, HashSet};

const LONG: usize = 32;
const LENGTH: usize = 200;

/// The factors: byte strings of one to four bytes, and what follows each in the corpus.
struct Factors {
    follow: Vec<HashMap<Vec<u8>, Vec<u16>>>,
}

impl Factors {
    fn build(train: &[u8]) -> Self {
        let mut follow: Vec<HashMap<Vec<u8>, Vec<u16>>> = (0..5).map(|_| HashMap::new()).collect();
        for length in 1..=4usize {
            for start in 0..train.len().saturating_sub(length + 1) {
                let key = train[start..start + length].to_vec();
                let next = train[start + length];
                let cell = follow[length].entry(key).or_insert_with(|| vec![0u16; 256]);
                cell[usize::from(next)] = cell[usize::from(next)].saturating_add(1);
            }
        }
        Self { follow }
    }

    /// The byte the factors agree on: the product of their counts, an integer, no weights.
    fn predict(&self, window: &[u8]) -> (u8, usize, usize) {
        let mut score = [1u64; 256];
        let mut known = 0usize;
        let mut unknown = 0usize;
        for length in (1..=4usize).rev() {
            if window.len() < length {
                continue;
            }
            let key = &window[window.len() - length..];
            match self.follow[length].get(key) {
                Some(cell) => {
                    known += 1;
                    for (slot, count) in score.iter_mut().zip(cell.iter()) {
                        *slot = slot.saturating_mul(u64::from(*count).max(1));
                    }
                }
                None => unknown += 1,
            }
        }
        let mut best = (0u64, 0u8);
        for (byte, value) in score.iter().enumerate() {
            if *value > best.0 {
                best = (*value, byte as u8);
            }
        }
        (best.1, known, unknown)
    }
}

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

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let started = std::time::Instant::now();
    let factors = Factors::build(&train);
    println!("built in {:.1} s", started.elapsed().as_secs_f64());
    let total = test.len().saturating_sub(LONG);
    let mut right = 0usize;
    for start in 0..total {
        if factors.predict(&test[start..start + LONG]).0 == test[start + LONG] {
            right += 1;
        }
    }
    println!("held-out: {right}/{total} = {:.2}%", 100.0 * right as f64 / total as f64);
    let started = std::time::Instant::now();
    let mut acc = 0u64;
    for start in 0..total {
        acc = acc.wrapping_add(u64::from(factors.predict(&test[start..start + LONG]).0));
    }
    let cycles = started.elapsed().as_secs_f64() * 2.7e9 / total as f64;
    std::hint::black_box(acc);
    println!("{cycles:.0} cycles a byte");

    for (label, seed) in [
        ("modern standard arabic", "أعلنت وزارة التربية والتعليم نتائج"),
        ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
    ] {
        let bytes = seed.as_bytes();
        let start = bytes.len().saturating_sub(LONG);
        let mut window: Vec<u8> = bytes[start..].to_vec();
        let mut out = Vec::with_capacity(LENGTH);
        let mut known = 0usize;
        let mut unknown = 0usize;
        for _ in 0..LENGTH {
            let (byte, k, u) = factors.predict(&window);
            known += k;
            unknown += u;
            out.push(byte);
            window.push(byte);
            window.remove(0);
        }
        let (period, at) = loop_of(&out);
        let distinct: HashSet<u8> = out.iter().copied().collect();
        println!("--- {label}: loop {period} at {at}, distinct {}/{LENGTH}, factors known {known} unknown {unknown}", distinct.len());
        println!("{}", String::from_utf8_lossy(&out));
    }
}
