//! A context the table has never seen still lands in a class the table has counted, if the class
//! is coarser than the context. The exact context's presence splits the held out positions, and
//! the cost is read on each side: the question is whether a shared representation moves the new
//! side at all, which is the one thing the exact table could not do.
//!
//! Run: `cargo run --release --example class_table`

use std::collections::HashMap;

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let mut symbols: Vec<u32> = train_letters.clone();
    symbols.sort_unstable();
    symbols.dedup();
    let vocab = symbols.len();
    let encode = |letters: &[u32]| -> Vec<u8> {
        letters.iter().map(|c| symbols.binary_search(c).unwrap_or(0) as u8).collect()
    };
    let train = encode(&train_letters);
    let test = encode(&test_letters);
    let held: Vec<(u64, u8)> =
        (2..test.len()).step_by(4).map(|at| (fold(&test[at - 2..at]), test[at])).collect();

    for fraction in [0.25f64, 0.50, 1.00] {
        let take = ((train.len() as f64 * fraction) as usize).min(train.len());
        let mut exact: HashMap<u64, Vec<u32>> = HashMap::new();
        for position in 2..take {
            exact.entry(fold(&train[position - 2..position])).or_insert_with(|| vec![0; vocab])
                [usize::from(train[position])] += 1;
        }
        let mut counts = vec![0u32; vocab];
        for symbol in &train[..take] {
            counts[usize::from(*symbol)] += 1;
        }
        let unigram: Vec<f64> =
            counts.iter().map(|count| f64::from(*count) / take as f64).collect();
        // the split by the exact context, once
        let mut seen: Vec<(u64, u8)> = Vec::new();
        let mut fresh: Vec<(u64, u8)> = Vec::new();
        for (key, target) in &held {
            if exact.contains_key(key) {
                seen.push((*key, *target));
            } else {
                fresh.push((*key, *target));
            }
        }
        for (name, set) in [("seen", &seen), ("new", &fresh)] {
            let mut nll = 0f64;
            for (key, target) in set.iter() {
                let row = exact.get(key);
                let cost = match row {
                    Some(row) => {
                        let sum: u32 = row.iter().sum();
                        (f64::from(row[usize::from(*target)]) + unigram[usize::from(*target)])
                            / (f64::from(sum) + 1.0)
                    }
                    None => unigram[usize::from(*target)],
                };
                nll -= cost.max(1e-12).log2();
            }
            println!(
                "EXACT|{:.0}%|{name}|{} positions|{:.4} bits|measured",
                fraction * 100.0,
                set.len(),
                nll / set.len().max(1) as f64
            );
        }
        // the same text read through classes coarser than the context
        for classes in [64usize, 256, 1024, 4096] {
            let mut by_class: HashMap<usize, Vec<u32>> = HashMap::new();
            for position in 2..take {
                let key = fold(&train[position - 2..position]) as usize % classes;
                by_class.entry(key).or_insert_with(|| vec![0; vocab])
                    [usize::from(train[position])] += 1;
            }
            for (name, set) in [("seen", &seen), ("new", &fresh)] {
                let mut nll = 0f64;
                for (key, target) in set.iter() {
                    let class = *key as usize % classes;
                    let cost = match by_class.get(&class) {
                        Some(row) => {
                            let sum: u32 = row.iter().sum();
                            (f64::from(row[usize::from(*target)]) + unigram[usize::from(*target)])
                                / (f64::from(sum) + 1.0)
                        }
                        None => unigram[usize::from(*target)],
                    };
                    nll -= cost.max(1e-12).log2();
                }
                println!(
                    "CLASS|{:.0}%|{classes} classes|{name}|{} positions|{:.4} bits|measured",
                    fraction * 100.0,
                    set.len(),
                    nll / set.len().max(1) as f64
                );
            }
        }
    }
}
