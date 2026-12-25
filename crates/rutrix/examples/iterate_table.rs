//! Wrapping the same table several times instead of deepening the key: the state either enters the
//! key or the distribution. Round one is the plain table, and each further round feeds the last
//! round's own answer back in.
//!
//! Run: `cargo run --release --example iterate_table`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;
use std::collections::HashMap;

const POLY: u64 = 257;
const ROUNDS: usize = 5;

fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

fn bump(row: &mut Vec<(u8, u32)>, symbol: u8) {
    match row.iter_mut().find(|(seen, _)| *seen == symbol) {
        Some((_, count)) => *count += 1,
        None => row.push((symbol, 1)),
    }
}

fn total_of(row: &[(u8, u32)]) -> u32 {
    row.iter().map(|(_, count)| *count).sum()
}

fn argmax(row: &[(u8, u32)], unigram: &[f64], vocab: usize) -> u8 {
    let total = total_of(row);
    let mut best = f64::INFINITY;
    let mut pick = 0u8;
    for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
        let seen = row
            .iter()
            .find(|(seen, _)| usize::from(*seen) == symbol)
            .map(|(_, count)| *count)
            .unwrap_or(0);
        let cost = -((f64::from(seen) + *prior) / (f64::from(total) + 1.0))
            .max(1e-12)
            .log2();
        if cost < best {
            best = cost;
            pick = symbol as u8;
        }
    }
    pick
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let vocab = alphabet.len();

    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();
    let positions: Vec<usize> = (16..test.len()).step_by(4).collect();
    println!("SPLIT|arabic_test.txt, every fourth position, {} positions|train arabic_train.txt|vocab {vocab}|measured", positions.len());

    // the base table, two symbols, which is the one being wrapped
    let depth = 2usize;
    let mut base: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
    for position in depth..train.len() {
        bump(base.entry(poly_key(&train[position - depth..position])).or_default(), train[position]);
    }
    let base_total: u32 = base.values().map(|row| total_of(row)).sum();

    // the ladder on the same text, for the reference figure
    let mut ladder_nll = 0f64;
    let mut ladder_hits = 0usize;
    let lengths = [3usize, 2, 1];
    let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for length in lengths {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in length..train.len() {
            bump(table.entry(poly_key(&train[position - length..position])).or_default(), train[position]);
        }
        tables.push(table);
    }
    for position in &positions {
        let target = test[*position];
        for (index, length) in lengths.iter().enumerate() {
            let Some(row) = tables[index].get(&poly_key(&test[position - length..*position])) else {
                continue;
            };
            let total = total_of(row);
            let count = row
                .iter()
                .find(|(seen, _)| *seen == target)
                .map(|(_, count)| *count)
                .unwrap_or(0);
            ladder_nll += -((f64::from(count) + unigram[usize::from(target)])
                / (f64::from(total) + 1.0))
                .max(1e-12)
                .log2();
            if argmax(row, &unigram, vocab) == target {
                ladder_hits += 1;
            }
            break;
        }
    }
    println!(
        "LADDER|{:.4} bits a character|{:.2}% accuracy|measured",
        ladder_nll / positions.len() as f64,
        100.0 * ladder_hits as f64 / positions.len() as f64
    );
    println!(
        "BASE|depth {depth}|{} entries|{} counts|{} bytes|measured",
        base.len(),
        base.values().map(|row| row.len()).sum::<usize>(),
        8 * base.len() + 5 * base.values().map(|row| row.len()).sum::<usize>()
    );

    // one: the last round's answer becomes part of the key
    let mut previous: HashMap<u64, Vec<(u8, u32)>> = base.clone();
    let mut key_extra: HashMap<u64, u8> = HashMap::new();
    for round in 1..=ROUNDS {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        let mut next_extra: HashMap<u64, u8> = HashMap::new();
        if round > 1 {
            for position in depth..train.len() {
                let base_key = poly_key(&train[position - depth..position]);
                let derived = key_extra.get(&base_key).copied().unwrap_or(0);
                let key = base_key.wrapping_mul(POLY).wrapping_add(u64::from(derived));
                bump(table.entry(key).or_default(), train[position]);
            }
        } else {
            table = base.clone();
        }
        let mut nll = 0f64;
        let mut hits = 0usize;
        let mut sunk = 0usize;
        for position in &positions {
            let target = test[*position];
            let base_key = poly_key(&test[position - depth..*position]);
            let key = if round > 1 {
                base_key
                    .wrapping_mul(POLY)
                    .wrapping_add(u64::from(key_extra.get(&base_key).copied().unwrap_or(0)))
            } else {
                base_key
            };
            let row = table.get(&key).or_else(|| previous.get(&base_key));
            let Some(row) = row else { continue };
            let total = total_of(row);
            let count = row
                .iter()
                .find(|(seen, _)| *seen == target)
                .map(|(_, count)| *count)
                .unwrap_or(0);
            nll += -((f64::from(count) + unigram[usize::from(target)]) / (f64::from(total) + 1.0))
                .max(1e-12)
                .log2();
            if argmax(row, &unigram, vocab) == target {
                hits += 1;
            }
            sunk += 1;
        }
        // the state the next round will carry: the answer this round's table gives for each context
        for position in depth..train.len() {
            let base_key = poly_key(&train[position - depth..position]);
            let row = table.get(&base_key).or_else(|| previous.get(&base_key));
            if let Some(row) = row {
                next_extra.insert(base_key, argmax(row, &unigram, vocab));
            }
        }
        let bytes = 8 * table.len() + 5 * table.values().map(|row| row.len()).sum::<usize>();
        println!(
            "KEYSTATE|round {round}|{:.4} bits a character|{:.2}% accuracy|{} entries|{bytes} bytes|scored {sunk}|measured",
            nll / sunk as f64,
            100.0 * hits as f64 / sunk as f64,
            table.len()
        );
        previous = table;
        key_extra = next_extra;
    }

    // two: the last round's distribution is mixed into this round's, half each
    for start in ["unigram", "the table"] {
        let mut carried: Vec<Vec<f64>> = Vec::new();
        for position in &positions {
            let mut distribution = vec![0f64; vocab];
            if start == "unigram" {
                distribution.copy_from_slice(&unigram);
            } else {
                let row = base.get(&poly_key(&test[position - depth..*position]));
                let total = row.map(|row| total_of(row)).unwrap_or(0);
                for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
                    let seen = row
                        .and_then(|row| {
                            row.iter()
                                .find(|(seen, _)| usize::from(*seen) == symbol)
                                .map(|(_, count)| *count)
                        })
                        .unwrap_or(0);
                    distribution[symbol] = (f64::from(seen) + *prior)
                        / (f64::from(total) + 1.0);
                }
            }
            carried.push(distribution);
        }
        for round in 1..=ROUNDS {
            let mut nll = 0f64;
            let mut hits = 0usize;
            for (slot, position) in positions.iter().enumerate() {
                let target = usize::from(test[*position]);
                let row = base.get(&poly_key(&test[position - depth..*position]));
                let total = row.map(|row| total_of(row)).unwrap_or(0);
                let mut mixed = vec![0f64; vocab];
                for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
                    let seen = row
                        .and_then(|row| {
                            row.iter()
                                .find(|(seen, _)| usize::from(*seen) == symbol)
                                .map(|(_, count)| *count)
                        })
                        .unwrap_or(0);
                    let table = (f64::from(seen) + *prior) / (f64::from(total) + 1.0);
                    mixed[symbol] = 0.5 * table + 0.5 * carried[slot][symbol];
                }
                nll -= mixed[target].max(1e-12).log2();
                let mut best = f64::INFINITY;
                let mut pick = 0usize;
                for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                    if mixed[symbol] > 0.0 && -mixed[symbol].log2() < best {
                        best = -mixed[symbol].log2();
                        pick = symbol;
                    }
                }
                if pick == target {
                    hits += 1;
                }
                carried[slot] = mixed;
            }
            println!(
                "MIXSTATE|round {round}|start {start}|{:.4} bits a character|{:.2}% accuracy|{} bytes|measured",
                nll / positions.len() as f64,
                100.0 * hits as f64 / positions.len() as f64,
                8 * base.len() + 5 * base.values().map(|row| row.len()).sum::<usize>()
            );
        }
    }
    let _ = base_total;
}
