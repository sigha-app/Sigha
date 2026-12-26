//! Cells that remember: each cell keeps how often it was read, how often its top answer was right
//! and when it was last read. The state is updated on the training text only, never on the
//! positions the figure is read from, and it enters the key in one arm and the distribution in the
//! other. Five passes, and the figure at each one.
//!
//! Run: `cargo run --release --example cell_state`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;
use std::collections::HashMap;

const POLY: u64 = 257;
const PASSES: usize = 5;

fn pack(symbols: &[u8]) -> u64 {
    let mut key = 0u64;
    for symbol in symbols {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*symbol));
    }
    key
}

fn bump(row: &mut Vec<(u8, u32)>, symbol: u8) {
    match row.iter_mut().find(|(seen, _)| *seen == symbol) {
        Some((_, count)) => *count += 1,
        None => row.push((symbol, 1)),
    }
}

fn count_of(row: &[(u8, u32)], symbol: usize) -> u32 {
    row.iter()
        .find(|(seen, _)| usize::from(*seen) == symbol)
        .map(|(_, count)| *count)
        .unwrap_or(0)
}

fn total_of(row: &[(u8, u32)]) -> u32 {
    row.iter().map(|(_, count)| *count).sum()
}

fn argmax(row: &[(u8, u32)], unigram: &[f64], vocab: usize) -> u8 {
    let total = total_of(row);
    let mut best = f64::INFINITY;
    let mut pick = 0u8;
    for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
        let cost = -((f64::from(count_of(row, symbol)) + *prior)
            / (f64::from(total) + 1.0))
            .max(1e-12)
            .log2();
        if cost < best {
            best = cost;
            pick = symbol as u8;
        }
    }
    pick
}

/// One cell's history: reads, successes and the last pass it was read in.
#[derive(Default, Clone, Copy)]
struct State {
    reads: u32,
    successes: u32,
    last: u32,
}

fn main() {
    let train_raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read_to_string("/downloads/arabic_test.txt").expect("test");
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let alphabet = Alphabet::from(&letters(&train_raw));
    let train = alphabet.encode(&letters(&train_raw));
    let test = alphabet.encode(&letters(&test_raw));
    let vocab = alphabet.len();
    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();

    let lengths = [3usize, 2, 1];
    let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for length in lengths {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in length..train.len() {
            bump(table.entry(pack(&train[position - length..position])).or_default(), train[position]);
        }
        tables.push(table);
    }
    let positions: Vec<usize> = (16..test.len()).step_by(4).collect();
    println!(
        "SPLIT|arabic_test.txt, every fourth position, {} positions|train arabic_train.txt|vocab {vocab}|state updated on the training text only|measured",
        positions.len()
    );

    // the reference, no state at all
    let mut reference = 0f64;
    let mut reference_hits = 0usize;
    for position in &positions {
        let mut found = None;
        for (index, length) in lengths.iter().enumerate() {
            if let Some(row) = tables[index].get(&pack(&test[position - length..*position])) {
                found = Some(row);
                break;
            }
        }
        let Some(row) = found else { continue };
        let target = usize::from(test[*position]);
        reference -= ((f64::from(count_of(row, target)) + unigram[target])
            / (f64::from(total_of(row)) + 1.0))
            .max(1e-12)
            .log2();
        if usize::from(argmax(row, &unigram, vocab)) == target {
            reference_hits += 1;
        }
    }
    println!(
        "REFERENCE|{:.4} bits a character|{:.2}% accuracy|measured",
        reference / positions.len() as f64,
        100.0 * reference_hits as f64 / positions.len() as f64
    );

    // the state: one entry a cell, twelve bytes each
    let cells: usize = tables.iter().map(|table| table.len()).sum();
    println!(
        "STATE|{cells} cells|twelve bytes each = {} bytes|measured",
        12 * cells
    );

    // The cell a position reads, deepest first. The name is `Counters`, not `CellRow`: the
    // row is `sigha_base::cell::CellRow`, twelve bytes with a kind and an edge range, and a
    // borrow of a counter vector is not that. Two things with one name is how a reader ends up
    // holding the wrong one.
    type Counters<'a> = &'a Vec<(u8, u32)>;
    type CellOf<'a> = Option<(usize, u64, Counters<'a>)>;
    let cell_of = |bytes: &[u8], position: usize| -> CellOf<'_> {
        for (index, length) in lengths.iter().enumerate() {
            let key = pack(&bytes[position - length..position]);
            if let Some(row) = tables[index].get(&key) {
                return Some((index, key, row));
            }
        }
        None
    };

    let mut state: HashMap<(usize, u64), State> = HashMap::new();
    let mut key_nll;
    let mut key_hits;
    let mut sharp_nll;
    let mut sharp_hits;
    let mut mean_gamma;
    for pass in 1..=PASSES {
        // one: the state enters the key, as a bucket of how often the cell has been read
        let mut keyed: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in 3..train.len() {
            let Some((index, key, _)) = cell_of(&train, position) else { continue };
            let reads = state.get(&(index, key)).map(|state| state.reads).unwrap_or(0);
            let bucket = match reads {
                0 => 0u64,
                1..=3 => 1,
                4..=15 => 2,
                16..=255 => 3,
                _ => 4,
            };
            let combined = key.wrapping_mul(8).wrapping_add(bucket);
            bump(keyed.entry(combined).or_default(), train[position]);
        }
        let mut nll = 0f64;
        let mut hits = 0usize;
        for position in &positions {
            let Some((index, key, _)) = cell_of(&test, *position) else { continue };
            let reads = state.get(&(index, key)).map(|state| state.reads).unwrap_or(0);
            let bucket = match reads {
                0 => 0u64,
                1..=3 => 1,
                4..=15 => 2,
                16..=255 => 3,
                _ => 4,
            };
            let combined = key.wrapping_mul(8).wrapping_add(bucket);
            let row = keyed.get(&combined).or_else(|| tables.get(index).and_then(|t| t.get(&key)));
            let Some(row) = row else { continue };
            let target = usize::from(test[*position]);
            nll -= ((f64::from(count_of(row, target)) + unigram[target])
                / (f64::from(total_of(row)) + 1.0))
                .max(1e-12)
                .log2();
            if usize::from(argmax(row, &unigram, vocab)) == target {
                hits += 1;
            }
        }
        key_nll = nll / positions.len() as f64;
        key_hits = hits;

        // two: the state enters the distribution, as a temperature taken from how often the cell's
        // own top answer has been right
        let mut nll = 0f64;
        let mut hits = 0usize;
        let mut gamma_sum = 0f64;
        let mut gamma_count = 0usize;
        for position in &positions {
            let Some((index, key, row)) = cell_of(&test, *position) else { continue };
            let entry = state.get(&(index, key));
            let reads = entry.map(|state| state.reads).unwrap_or(0);
            let successes = entry.map(|state| state.successes).unwrap_or(0);
            let rate = if reads == 0 { 0.5 } else { f64::from(successes) / f64::from(reads) };
            let gamma = 2.0 * rate;
            gamma_sum += gamma;
            gamma_count += 1;
            let target = usize::from(test[*position]);
            let total = total_of(row);
            let mut mass = 0f64;
            let mut wanted = 0f64;
            for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
                let probability = (f64::from(count_of(row, symbol)) + *prior)
                    / (f64::from(total) + 1.0);
                let sharpened = probability.max(1e-12).powf(gamma);
                mass += sharpened;
                if symbol == target {
                    wanted = sharpened;
                }
            }
            nll -= (wanted / mass).max(1e-12).log2();
            if usize::from(argmax(row, &unigram, vocab)) == target {
                hits += 1;
            }
        }
        sharp_nll = nll / positions.len() as f64;
        sharp_hits = hits;
        mean_gamma = gamma_sum / gamma_count as f64;
        println!(
            "PASS|{pass}|key arm {key_nll:.4} bits|{:.2}% accuracy|distribution arm {sharp_nll:.4} bits|{:.2}% accuracy|mean temperature {mean_gamma:.4}|measured",
            100.0 * key_hits as f64 / positions.len() as f64,
            100.0 * sharp_hits as f64 / positions.len() as f64
        );

        // the pass that updates the state, on the training text only
        for position in 3..train.len() {
            let Some((index, key, row)) = cell_of(&train, position) else { continue };
            let entry = state.entry((index, key)).or_default();
            entry.reads += 1;
            entry.last = pass as u32;
            if argmax(row, &unigram, vocab) == train[position] {
                entry.successes += 1;
            }
        }
    }
}
