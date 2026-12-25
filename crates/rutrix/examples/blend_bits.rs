//! The two deepest ladder levels averaged in the bit world: a weighted average of their costs,
//! which is the geometric mean of their probabilities. Counts weighted and equally weighted, with
//! the plain ladder as the control, and accuracy beside every bits figure because bits are not
//! calibrated.
//!
//! Run: `cargo run --release --example blend_bits`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

const POLY: u64 = 257;

fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

fn cost_of(count: u32, total: u32, prior: f64) -> f64 {
    -((f64::from(count) + prior) / (f64::from(total) + 1.0)).max(1e-12).log2()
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

    let lengths = [3usize, 2, 1];
    let mut tables: Vec<std::collections::HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for length in lengths {
        let mut table: std::collections::HashMap<u64, Vec<(u8, u32)>> =
            std::collections::HashMap::new();
        for position in length..train.len() {
            let row = table.entry(poly_key(&train[position - length..position])).or_default();
            let symbol = train[position];
            match row.iter_mut().find(|(seen, _)| *seen == symbol) {
                Some((_, count)) => *count += 1,
                None => row.push((symbol, 1)),
            }
        }
        tables.push(table);
    }

    let mut ladder_nll = 0f64;
    let mut count_weighted_nll = 0f64;
    let mut equal_weighted_nll = 0f64;
    let mut ladder_hits = 0usize;
    let mut count_weighted_hits = 0usize;
    let mut equal_weighted_hits = 0usize;
    let mut positions = 0usize;
    let mut fell_back = 0usize;
    let mut ladder_levels = [0usize; 4];

    for position in (16..test.len()).step_by(4) {
        let target = usize::from(test[position]);
        let rows: Vec<Option<&Vec<(u8, u32)>>> = lengths
            .iter()
            .enumerate()
            .map(|(at, length)| tables[at].get(&poly_key(&test[position - length..position])))
            .collect();

        // the control: the first row that exists, the way the ladder reads it
        let mut used = 0usize;
        let mut ladder_cost = f64::NAN;
        let mut ladder_pick = usize::MAX;
        for (at, row) in rows.iter().enumerate() {
            let Some(row) = row else { continue };
            let total: u32 = row.iter().map(|(_, count)| *count).sum();
            let count = row
                .iter()
                .find(|(seen, _)| usize::from(*seen) == target)
                .map(|(_, count)| *count)
                .unwrap_or(0);
            ladder_cost = cost_of(count, total, unigram[target]);
            // the prediction is the symbol the row itself favours, prior included
            let mut best = f64::INFINITY;
            for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
                let seen = row
                    .iter()
                    .find(|(seen, _)| usize::from(*seen) == symbol)
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                let cost = cost_of(seen, total, *prior);
                if cost < best {
                    best = cost;
                    ladder_pick = symbol;
                }
            }
            used = at;
            break;
        }
        if ladder_cost.is_nan() {
            continue;
        }
        ladder_levels[used] += 1;
        ladder_nll += ladder_cost;
        if ladder_pick == target {
            ladder_hits += 1;
        }

        // the two deepest levels averaged in bits
        let deep = rows[0];
        let shallower = rows[1];
        let count_cost: f64;
        let equal_cost: f64;
        if let (Some(deep), Some(shallower)) = (deep, shallower) {
            let deep_total: u32 = deep.iter().map(|(_, count)| *count).sum();
            let short_total: u32 = shallower.iter().map(|(_, count)| *count).sum();
            let deep_count = deep
                .iter()
                .find(|(seen, _)| usize::from(*seen) == target)
                .map(|(_, count)| *count)
                .unwrap_or(0);
            let short_count = shallower
                .iter()
                .find(|(seen, _)| usize::from(*seen) == target)
                .map(|(_, count)| *count)
                .unwrap_or(0);
            let deep_bits = cost_of(deep_count, deep_total, unigram[target]);
            let short_bits = cost_of(short_count, short_total, unigram[target]);
            let weight = f64::from(deep_total);
            let other = f64::from(short_total);
            count_cost = (weight * deep_bits + other * short_bits) / (weight + other);
            equal_cost = (deep_bits + short_bits) / 2.0;
            // the prediction is the symbol the averaged score favours
            let mut best_count = f64::INFINITY;
            let mut best_equal = f64::INFINITY;
            let mut pick_count = usize::MAX;
            let mut pick_equal = usize::MAX;
            for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
                let seen_deep = deep
                    .iter()
                    .find(|(seen, _)| usize::from(*seen) == symbol)
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                let seen_short = shallower
                    .iter()
                    .find(|(seen, _)| usize::from(*seen) == symbol)
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                let deep_bits = cost_of(seen_deep, deep_total, *prior);
                let short_bits = cost_of(seen_short, short_total, *prior);
                let counted = (weight * deep_bits + other * short_bits) / (weight + other);
                let equal = (deep_bits + short_bits) / 2.0;
                if counted < best_count {
                    best_count = counted;
                    pick_count = symbol;
                }
                if equal < best_equal {
                    best_equal = equal;
                    pick_equal = symbol;
                }
            }
            if pick_count == target {
                count_weighted_hits += 1;
            }
            if pick_equal == target {
                equal_weighted_hits += 1;
            }
        } else {
            // no deeper row to average with, so the blend reads the ladder's own answer
            fell_back += 1;
            count_cost = ladder_cost;
            equal_cost = ladder_cost;
            if ladder_pick == target {
                count_weighted_hits += 1;
                equal_weighted_hits += 1;
            }
        }
        count_weighted_nll += count_cost;
        equal_weighted_nll += equal_cost;
        positions += 1;
    }

    println!("SPLIT|arabic_test.txt, every fourth position, {positions} positions|train arabic_train.txt|measured");
    println!(
        "CONTROL|ladder levels {} {} {}|{:.4} bits|{:.2}% accuracy|measured",
        ladder_levels[0],
        ladder_levels[1],
        ladder_levels[2],
        ladder_nll / positions as f64,
        100.0 * ladder_hits as f64 / positions as f64
    );
    println!(
        "COUNTWEIGHTED|{:.4} bits|{:.2}% accuracy|fell back {fell_back} times|measured",
        count_weighted_nll / positions as f64,
        100.0 * count_weighted_hits as f64 / positions as f64
    );
    println!(
        "EQUALWEIGHTED|{:.4} bits|{:.2}% accuracy|measured",
        equal_weighted_nll / positions as f64,
        100.0 * equal_weighted_hits as f64 / positions as f64
    );
}
