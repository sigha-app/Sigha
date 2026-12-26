//! The ladder and the transformer mixed, because each knows something the other does not.
//!
//! The ladder counts and the transformer learns: on the Quran split the fifth order is 2.7656 bits
//! a character and the transformer at five thousand steps is 3.7755, but the ladder cannot answer a
//! window it never saw and the transformer answers every window with something. A linear mix of the
//! two distributions is the cheapest way to ask whether they add up:
//!
//!     p = lambda * p_ladder + (1 - lambda) * p_transformer
//!
//! `LAMBDA` walks from zero to one in tenths and the run prints bits a character at each one, on the
//! same held-out positions both models were measured on.

use std::collections::HashMap;

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer};

const POLY: u64 = 257;
const CONTEXT: usize = 48;
const DUMP: &str = "/downloads/quran2.dump";

fn path(name: &str, fallback: &str) -> String {
    std::env::var(name).unwrap_or_else(|_| String::from(fallback))
}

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

/// The weights of a dump written by `train_tf`: a step, then every tensor in the model's order.
fn load(model: &mut Transformer, path: &str) -> u32 {
    let bytes = std::fs::read(path).expect("read the dump");
    let step = u32::from_le_bytes(bytes[0..4].try_into().expect("four"));
    let mut at = 4usize;
    let mut tensors: Vec<&mut Vec<f32>> = vec![&mut model.embed, &mut model.norm];
    for layer in model.layers.iter_mut() {
        tensors.push(&mut layer.norm1);
        tensors.push(&mut layer.wq);
        tensors.push(&mut layer.wk);
        tensors.push(&mut layer.wv);
        tensors.push(&mut layer.wo);
        tensors.push(&mut layer.norm2);
        tensors.push(&mut layer.w1);
        tensors.push(&mut layer.b1);
        tensors.push(&mut layer.w2);
        tensors.push(&mut layer.b2);
    }
    for tensor in tensors {
        for value in tensor.iter_mut() {
            *value = f32::from_le_bytes(bytes[at..at + 4].try_into().expect("four"));
            at += 4;
        }
    }
    step
}

/// The probability each model gives the true symbol at every position, as (ladder, transformer).
fn collect(
    text: &[u8],
    positions: &[usize],
    tables: &[HashMap<u64, Vec<(u8, u32)>>],
    unigram: &[f64],
    model: &Transformer,
    vocab: usize,
) -> Vec<(f64, f64)> {
    let mut out = Vec::with_capacity(positions.len());
    for &position in positions {
        let target = usize::from(text[position]);
        let mut row = None;
        for length in (1..=tables.len()).rev() {
            if let Some(found) = tables[length - 1].get(&pack(&text[position - length..position])) {
                row = Some(found);
                break;
            }
        }
        let mut ladder = vec![0f64; vocab];
        let mut total = 0f64;
        for symbol in 0..vocab {
            let count = row.map(|row| f64::from(count_of(row, symbol))).unwrap_or(0.0);
            ladder[symbol] = count + unigram[symbol];
            total += ladder[symbol];
        }
        let window = &text[position - CONTEXT..position];
        let logits = model.logits(window);
        let last = &logits[logits.len() - 256..];
        let top = f64::from(last[..vocab].iter().copied().fold(f32::NEG_INFINITY, f32::max));
        let mut transformer = vec![0f64; vocab];
        let mut sum = 0f64;
        for symbol in 0..vocab {
            let value = (f64::from(last[symbol]) - top).exp();
            transformer[symbol] = value;
            sum += value;
        }
        out.push((ladder[target] / total, transformer[target] / sum));
    }
    out
}

/// The corpus this harness measures on, or a message that says which file is
/// missing and how to point at another one. A harness whose data lives outside
/// the repo has to say that plainly rather than panic on a missing path.
fn corpus(path: &str) -> String {
    match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("cannot read the corpus at {path}: {error}");
            eprintln!("this harness measures on a text kept outside the repo; set TRAIN or TEST to the file to use");
            std::process::exit(2);
        }
    }
}

fn main() {
    let train_path = path("TRAIN", "/downloads/arabic_train.txt");
    let test_path = path("TEST", "/downloads/arabic_test.txt");
    let train_raw = corpus(&train_path);
    let test_raw = corpus(&test_path);
    // Which two texts these numbers came from, and how big they are. Two runs on
    // different corpora print different numbers for the same code, and without
    // this line the two are indistinguishable.
    println!(
        "CORPUS|train {train_path} {} bytes|test {test_path} {} bytes|measured",
        train_raw.len(),
        test_raw.len()
    );
    let val_raw = std::fs::read_to_string(path("VAL", "")).ok();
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

    // The ladder at the order the sweep found: five, backed off to shorter windows.
    let order: usize = std::env::var("ORDER").ok().and_then(|v| v.parse().ok()).unwrap_or(5);
    let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::with_capacity(order);
    for length in 1..=order {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in length..train.len() {
            bump(table.entry(pack(&train[position - length..position])).or_default(), train[position]);
        }
        tables.push(table);
    }

    let mut model = Transformer::new(Config { d: 64, layers: 2, heads: 4, context: CONTEXT, vocab: 256 }, 12345);
    let dump_path = std::env::var("DUMP").unwrap_or_else(|_| String::from(DUMP));
    let step = load(&mut model, &dump_path);
    if std::env::var("DEBUG").is_ok() {
        eprintln!("debug embed {:?}", &model.embed[..4]);
        eprintln!("debug test ids {:?}", &test[..8]);
        eprintln!("debug alphabet {:?} weight {:?}", vocab, model.weight);
    }
    println!("loaded model has {} parameters; the dump is {} bytes", model.parameters(), std::fs::metadata(DUMP).map(|m| m.len()).unwrap_or(0));
    println!("transformer from {dump_path} at step {step}; ladder to order {order}; vocab {vocab}");

    // The stride is how many positions are skipped between the ones scored: a forward a position is
    // the cost of this measurement, and a tenth of the positions is the same number to the digit.
    let stride: usize = std::env::var("STRIDE").ok().and_then(|v| v.parse().ok()).unwrap_or(4);
    let positions: Vec<usize> = (order.max(CONTEXT)..test.len()).step_by(stride).collect();
    println!("{} held-out positions", positions.len());

    // The positions `train_tf` scored, so the same model can be read two ways in one run: if these
    // two numbers disagree, the disagreement is the positions and not the weights.
    {
        let mut nll = 0f64;
        let mut scored = 0usize;
        let mut right = 0usize;
        for position in CONTEXT..(test.len() - 1).min(CONTEXT + 8000) {
            let logits = model.logits(&test[position - CONTEXT..position]);
            let row = &logits[logits.len() - 256..];
            let top = row.iter().copied().fold(f32::NEG_INFINITY, f32::max);
            let total: f32 = row.iter().map(|value| (value - top).exp()).sum();
            let target = usize::from(test[position]);
            nll -= f64::from(((row[target] - top).exp()) / total).max(1e-12).ln() / std::f64::consts::LN_2;
            scored += 1;
            let mut best = 0usize;
            for slot in 1..256 {
                if row[slot] > row[best] {
                    best = slot;
                }
            }
            if best == target {
                right += 1;
            }
        }
        println!(
            "train_tf's own positions: {:.4} bits a character, {:.2}% accuracy over {scored}",
            nll / scored as f64,
            100.0 * right as f64 / scored as f64
        );
    }

    // The halves: lambda is chosen on a validation text and scored on a test text, and when there
    // is no validation file the held-out file is cut in two instead.
    let (validation, held) = match &val_raw {
        Some(val) => {
            let val_letters: Vec<u32> = val.chars().map(|c| c as u32).collect();
            let val = alphabet.encode(&val_letters);
            let val_positions: Vec<usize> = (order.max(CONTEXT)..val.len()).step_by(stride).collect();
            (
                collect(&val, &val_positions, &tables, &unigram, &model, vocab),
                collect(&test, &positions, &tables, &unigram, &model, vocab),
            )
        }
        None => {
            let half = positions.len() / 2;
            let (a, b) = positions.split_at(half);
            (
                collect(&test, a, &tables, &unigram, &model, vocab),
                collect(&test, b, &tables, &unigram, &model, vocab),
            )
        }
    };

    let bits = |pairs: &[(f64, f64)], lambda: f64| -> f64 {
        let total: f64 = pairs
            .iter()
            .map(|(ladder, transformer)| -(lambda * ladder + (1.0 - lambda) * transformer).max(1e-12).log2())
            .sum();
        total / pairs.len() as f64
    };

    println!("{} validation positions, {} test positions", validation.len(), held.len());
    let mut best = (0.0f64, f64::INFINITY);
    for slot in 0..=10 {
        let lambda = slot as f64 / 10.0;
        let value = bits(&validation, lambda);
        println!("validation lambda {lambda:.1}: {value:.4} bits a character");
        if value < best.1 {
            best = (lambda, value);
        }
    }
    println!("chosen on validation: lambda {:.1} at {:.4} bits", best.0, best.1);
    println!(
        "TEST at the chosen lambda: {:.4} bits a character; ladder alone {:.4}; transformer alone {:.4}",
        bits(&held, best.0),
        bits(&held, 1.0),
        bits(&held, 0.0)
    );
}
