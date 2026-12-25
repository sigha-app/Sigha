//! The ladder at every order: how far counting goes on a real text before it stops paying.
//!
//! The reference ladder is three letters, two, one, then the unigram. That was chosen, not
//! measured, so this walks the longest window from one to seven and prints what each order costs
//! and what it buys on the same held-out positions. The question it answers is where counting
//! stops: an order that is longer than the corpus can fill is an order whose rows are one example
//! deep, and a table of one-example rows is memorisation that cannot be read back on a text the
//! model has not seen.
//!
//! Everything is measured on the same split as `cell_state`: every fourth held-out position, the
//! same alphabet, the same unigram prior.

use std::collections::HashMap;
use std::time::Instant;

use rutrix::letters::Alphabet;

const POLY: u64 = 257;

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
    row.iter().find(|(seen, _)| usize::from(*seen) == symbol).map(|(_, count)| *count).unwrap_or(0)
}

fn total_of(row: &[(u8, u32)]) -> u32 {
    row.iter().map(|(_, count)| *count).sum()
}

fn argmax(row: &[(u8, u32)], unigram: &[f64], vocab: usize) -> u8 {
    let total = total_of(row);
    let mut best = f64::INFINITY;
    let mut pick = 0u8;
    for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
        let cost = -((f64::from(count_of(row, symbol)) + *prior) / (f64::from(total) + 1.0)).max(1e-12).log2();
        if cost < best {
            best = cost;
            pick = symbol as u8;
        }
    }
    pick
}

fn main() {
    let train_path = std::env::var("TRAIN").unwrap_or_else(|_| String::from("/downloads/arabic_train.txt"));
    let test_path = std::env::var("TEST").unwrap_or_else(|_| String::from("/downloads/arabic_test.txt"));
    let train_raw = std::fs::read_to_string(&train_path).expect("train");
    let test_raw = std::fs::read_to_string(&test_path).expect("test");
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

    const MAX: usize = 7;
    let building = Instant::now();
    let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::with_capacity(MAX);
    for length in 1..=MAX {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in length..train.len() {
            bump(table.entry(pack(&train[position - length..position])).or_default(), train[position]);
        }
        println!("table {length}: {} rows", table.len());
        tables.push(table);
    }
    println!(
        "built {MAX} tables on {} symbols in {:.1}s",
        train.len(),
        building.elapsed().as_secs_f64()
    );

    let positions: Vec<usize> = (MAX..test.len()).step_by(4).collect();
    println!(
        "SPLIT|{test_path}, every fourth position, {} positions|vocab {vocab}|longest window first, then back off|measured",
        positions.len()
    );

    // The unigram alone, as the floor every order is measured against.
    let mut floor = 0f64;
    for position in &positions {
        floor -= unigram[usize::from(test[*position])].max(1e-12).log2();
    }
    println!("order 0: {:.4} bits a character, the unigram alone", floor / positions.len() as f64);

    let mut best = (0usize, f64::INFINITY);
    for order in 1..=MAX {
        let mut nll = 0f64;
        let mut hits = 0usize;
        let mut missed = 0usize;
        for position in &positions {
            let mut found = None;
            for length in (1..=order).rev() {
                if let Some(row) = tables[length - 1].get(&pack(&test[position - length..*position])) {
                    found = Some(row);
                    break;
                }
            }
            let Some(row) = found else {
                missed += 1;
                nll -= unigram[usize::from(test[*position])].max(1e-12).log2();
                continue;
            };
            let target = usize::from(test[*position]);
            nll -= ((f64::from(count_of(row, target)) + unigram[target]) / (f64::from(total_of(row)) + 1.0))
                .max(1e-12)
                .log2();
            if usize::from(argmax(row, &unigram, vocab)) == target {
                hits += 1;
            }
        }
        let bits = nll / positions.len() as f64;
        if bits < best.1 {
            best = (order, bits);
        }
        println!(
            "order {order}: {bits:.4} bits a character, {:.2}% accuracy, {missed} positions with no row",
            100.0 * hits as f64 / positions.len() as f64
        );
    }
    println!("BEST|order {}|{:.4} bits a character|measured", best.0, best.1);
}
