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

    // The ladder at the order the sweep found: five, backed off to shorter windows.
    const ORDER: usize = 5;
    let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::with_capacity(ORDER);
    for length in 1..=ORDER {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in length..train.len() {
            bump(table.entry(pack(&train[position - length..position])).or_default(), train[position]);
        }
        tables.push(table);
    }

    let mut model = Transformer::new(Config { d: 64, layers: 2, heads: 4, context: CONTEXT, vocab: 256 }, 12345);
    let step = load(&mut model, DUMP);
    if std::env::var("DEBUG").is_ok() {
        eprintln!("debug embed {:?}", &model.embed[..4]);
        eprintln!("debug test ids {:?}", &test[..8]);
        eprintln!("debug alphabet {:?} weight {:?}", vocab, model.weight);
    }
    println!("loaded model has {} parameters; the dump is {} bytes", model.parameters(), std::fs::metadata(DUMP).map(|m| m.len()).unwrap_or(0));
    println!("transformer from {DUMP} at step {step}; ladder to order {ORDER}; vocab {vocab}");

    let positions: Vec<usize> = (ORDER.max(CONTEXT)..test.len()).step_by(4).collect();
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

    // The two halves of the held-out file: lambda is chosen on the first and scored on the second,
    // because a lambda chosen on the positions it is scored on is a number fitted to the test and
    // not carried to it.
    let mut validation: Vec<(f64, f64)> = Vec::new();
    let mut held: Vec<(f64, f64)> = Vec::new();
    let half = positions.len() / 2;
    let mut ladder_hits = 0usize;
    let mut transformer_hits = 0usize;

    for (place, &position) in positions.iter().enumerate() {
        let target = usize::from(test[position]);

        // the ladder: the longest window that has a row, and the unigram where none does
        let mut row = None;
        for length in (1..=ORDER).rev() {
            if let Some(found) = tables[length - 1].get(&pack(&test[position - length..position])) {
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
        for value in ladder.iter_mut() {
            *value /= total;
        }

        // the transformer: a softmax over its own row, restricted to the letters
        let window = &test[position - CONTEXT..position];
        let logits = model.logits(window);
        let row = &logits[logits.len() - 256..];
        let top = f64::from(row[..vocab].iter().copied().fold(f32::NEG_INFINITY, f32::max));
        let mut transformer = vec![0f64; vocab];
        let mut sum = 0f64;
        for symbol in 0..vocab {
            let value = (f64::from(row[symbol]) - top).exp();
            transformer[symbol] = value;
            sum += value;
        }
        for value in transformer.iter_mut() {
            *value /= sum;
        }

        if ladder
            .iter()
            .enumerate()
            .max_by(|a, b| a.1.partial_cmp(b.1).expect("a probability"))
            .map(|(symbol, _)| symbol)
            == Some(target)
        {
            ladder_hits += 1;
        }
        if transformer
            .iter()
            .enumerate()
            .max_by(|a, b| a.1.partial_cmp(b.1).expect("a probability"))
            .map(|(symbol, _)| symbol)
            == Some(target)
        {
            transformer_hits += 1;
        }

        let pair = (ladder[target], transformer[target]);
        if place < half {
            validation.push(pair);
        } else {
            held.push(pair);
        }
    }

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
    let _ = (ladder_hits, transformer_hits);
}
