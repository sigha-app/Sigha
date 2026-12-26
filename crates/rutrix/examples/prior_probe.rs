//! A counting table over the model's own alphabet, and the model on top of it.
//!
//! The trainer does not read bytes: it builds an alphabet from the characters of the training
//! text and trains on the symbols of that alphabet, so a figure in bits per byte and a figure in
//! bits per symbol are different units and cannot be compared. This reads both texts the same
//! way, refuses to run if it cannot, and prints the symbol count on every line it prints.
//!
//! Orders are smoothed by mixing each into the one below it (Witten-Bell), and the table is
//! built from the training text alone.
//!
//! Run: `TRAIN=... TEST=... CKPT_PATH=... cargo run --release --example prior_probe`

use std::collections::HashMap;

use rutrix::letters::Alphabet;
use rutrix::model::{load, Model, Shape, T, V};

const WINDOWS: usize = 32;
const ORDERS: usize = 4;

/// The characters of a text, which is what the trainer hands the alphabet.
fn letters(text: &[u8]) -> Vec<u32> {
    String::from_utf8_lossy(text).chars().map(|c| c as u32).collect()
}

fn positions(test: &[u8]) -> Vec<usize> {
    let mut out = Vec::new();
    for window in 0..WINDOWS {
        let at = window * (test.len() - T - 2) / WINDOWS;
        for position in 0..T {
            out.push(at + position);
        }
    }
    out
}

fn main() {
    let train_raw = std::fs::read(std::env::var("TRAIN").expect("TRAIN")).expect("the training file");
    let test_raw = std::fs::read(std::env::var("TEST").expect("TEST")).expect("the test file");
    // the trainer's own path: characters in, symbols out
    let alphabet = Alphabet::from(&letters(&train_raw));
    if alphabet.is_empty() {
        println!("PRIOR|the alphabet is empty|not measured");
        return;
    }
    let symbols = alphabet.len();
    let train = alphabet.encode(&letters(&train_raw));
    let test = alphabet.encode(&letters(&test_raw));
    println!(
        "PRIOR|alphabet {symbols} symbols|train {} symbols|test {} symbols|measured",
        train.len(),
        test.len()
    );

    // counts[order] over keys of `order` symbols: the context is the first order-1 of them
    let mut counts: Vec<HashMap<u64, u32>> = vec![HashMap::new(); ORDERS];
    let mut totals: Vec<HashMap<u64, u32>> = vec![HashMap::new(); ORDERS];
    let mut types: Vec<HashMap<u64, u32>> = vec![HashMap::new(); ORDERS];
    for order in 1..=ORDERS {
        for i in order - 1..train.len() {
            let key: u64 = train[i - order + 1..=i]
                .iter()
                .fold(0u64, |acc, symbol| (acc << 8) | u64::from(*symbol));
            *counts[order - 1].entry(key).or_insert(0) += 1;
            *totals[order - 1].entry(key >> 8).or_insert(0) += 1;
        }
        for key in counts[order - 1].keys() {
            *types[order - 1].entry(key >> 8).or_insert(0) += 1;
        }
    }
    let mut unigram = [0f64; V];
    for symbol in &train {
        unigram[usize::from(*symbol)] += 1.0;
    }
    let total = train.len() as f64;
    let base = |symbol: usize| (unigram[symbol] + 1.0) / (total + V as f64);
    let prior = |at: usize, symbol: usize, up_to: usize| -> f64 {
        let mut p = base(symbol);
        for order in 1..=up_to {
            if at + 2 < order {
                continue;
            }
            let context: u64 = test[at + 2 - order..=at]
                .iter()
                .fold(0u64, |acc, item| (acc << 8) | u64::from(*item));
            let key = (context << 8) | symbol as u64;
            let denominator = f64::from(*totals[order - 1].get(&context).unwrap_or(&0));
            if denominator == 0.0 {
                continue;
            }
            let numerator = f64::from(*counts[order - 1].get(&key).unwrap_or(&0));
            let distinct = f64::from(*types[order - 1].get(&context).unwrap_or(&0));
            let weight = denominator / (denominator + distinct);
            p = weight * (numerator / denominator) + (1.0 - weight) * p;
        }
        p.max(1e-12)
    };

    let at_positions = positions(&test);
    for order in 1..=ORDERS {
        let mut bits = 0f64;
        for at in &at_positions {
            bits -= prior(*at, usize::from(test[at + 1]), order).log2();
        }
        println!(
            "PRIOR|order {order}|alphabet {symbols} symbols|{:.4} bits per symbol|{} positions|measured",
            bits / at_positions.len() as f64,
            at_positions.len()
        );
    }
    let mut floor = 0f64;
    for symbol in 0..symbols {
        let p = base(symbol);
        floor -= p * p.log2();
    }
    println!("PRIOR|unigram entropy|alphabet {symbols} symbols|{floor:.4} bits per symbol|measured");

    let checkpoint = std::env::var("CKPT_PATH").unwrap_or_default();
    if checkpoint.is_empty() {
        println!("PRIOR|no CKPT_PATH|the table stands alone|measured");
        return;
    }
    let saved = match load(&checkpoint) {
        Some(saved) => saved,
        None => {
            println!("PRIOR|no checkpoint at {checkpoint}|the table stands alone|not measured");
            return;
        }
    };
    let model = Model::restore(&saved, Shape::from_env());
    let mut model_bits = 0f64;
    let mut mixed_bits = 0f64;
    let mut hits = 0usize;
    for window in 0..WINDOWS {
        let at = window * (test.len() - T - 2) / WINDOWS;
        let tokens = &test[at..at + T];
        let (h, _, _, _, _) = model.forward(tokens, false);
        let probs = model.logits(&h, tokens);
        for position in 0..T {
            let target = usize::from(test[at + position + 1]);
            let row = position * V;
            let mut mixed = vec![0f64; V];
            let mut norm = 0f64;
            for symbol in 0..V {
                let p = f64::from(probs[row + symbol]).max(1e-12);
                let q = p * prior(at + position, symbol, 3);
                mixed[symbol] = q;
                norm += q;
            }
            model_bits -= f64::from(probs[row + target]).max(1e-12).log2();
            mixed_bits -= (mixed[target] / norm).log2();
            let mut best = 0usize;
            let mut best_value = 0f64;
            for symbol in 0..V {
                if mixed[symbol] > best_value {
                    best_value = mixed[symbol];
                    best = symbol;
                }
            }
            if best == target {
                hits += 1;
            }
        }
    }
    let n = at_positions.len() as f64;
    println!("PRIOR|model alone|alphabet {symbols} symbols|{:.4} bits per symbol|measured", model_bits / n);
    println!(
        "PRIOR|model times order 3|alphabet {symbols} symbols|{:.4} bits per symbol|{:.2}% accuracy|measured",
        mixed_bits / n,
        100.0 * hits as f64 / n
    );
}
