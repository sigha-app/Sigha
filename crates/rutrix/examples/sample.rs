//! What the three write: the same prompts, the same number of symbols, the text as it comes.
//!
//! A number in bits says which model is better at guessing the next symbol; it does not say what
//! either one writes. This prints the text: the ladder to the order the sweep chose, the
//! transformer from its dump, and the two mixed at the weight the validation text chose, each from
//! the same prompt and each greedy, so the difference is the model and not the draw.
//!
//! `TRAIN` is the text the ladder counts, `DUMP` the model, `ORDER` the ladder's order, `LAMBDA`
//! the mix's weight and `LENGTH` the symbols written.

use std::collections::HashMap;

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer};

const POLY: u64 = 257;
const CONTEXT: usize = 48;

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
    let train_path = std::env::var("TRAIN").unwrap_or_else(|_| String::from("/downloads/wiki_ar_big_train.txt"));
    let dump = std::env::var("DUMP").unwrap_or_else(|_| String::from("/downloads/wiki_big.dump"));
    let order: usize = std::env::var("ORDER").ok().and_then(|v| v.parse().ok()).unwrap_or(4);
    let lambda: f64 = std::env::var("LAMBDA").ok().and_then(|v| v.parse().ok()).unwrap_or(0.9);
    let length: usize = std::env::var("LENGTH").ok().and_then(|v| v.parse().ok()).unwrap_or(80);
    // Greedy loops: an argmax that lands on a repeated window repeats it forever, so the draw is a
    // temperature and a seeded generator and the text is what that gives.
    let temperature: f64 = std::env::var("TEMP").ok().and_then(|v| v.parse().ok()).unwrap_or(0.0);
    let mut draw: u64 = 0x2545_f491_4f6c_dd1d;

    let train_raw = std::fs::read_to_string(&train_path).expect("train");
    let letters: Vec<u32> = train_raw.chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&letters);
    let train = alphabet.encode(&letters);
    let vocab = alphabet.len();

    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();

    let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::with_capacity(order);
    for length in 1..=order {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in length..train.len() {
            bump(table.entry(pack(&train[position - length..position])).or_default(), train[position]);
        }
        tables.push(table);
    }

    let mut model = Transformer::new(Config { d: 64, layers: 2, heads: 4, context: CONTEXT, vocab: 256 }, 12345);
    let step = load(&mut model, &dump);
    println!("ladder to order {order} from {train_path}; transformer {dump} at step {step}; mix lambda {lambda}");

    let prompts = ["العلم ", "الماء ", "الكتاب "];
    for prompt in prompts {
        let seed: Vec<u32> = prompt.chars().map(|c| c as u32).collect();
        let window = alphabet.encode(&seed);
        println!("\n--- prompt: {prompt:?}");
        for arm in ["ladder", "transformer", "mix"] {
            let mut out = window.clone();
            let mut text = String::from(prompt);
            for _ in 0..length {
                let at = out.len();
                // the ladder: the longest window that has a row, then the unigram
                let mut row = None;
                for length in (1..=order).rev() {
                    if at >= length
                        && let Some(found) = tables[length - 1].get(&pack(&out[at - length..at]))
                    {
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
                let start = at.saturating_sub(CONTEXT);
                let window = &out[start..at];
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
                for value in transformer.iter_mut() {
                    *value /= sum;
                }
                let pick = match arm {
                    "ladder" => ladder,
                    "transformer" => transformer,
                    _ => ladder.iter().zip(transformer.iter()).map(|(l, t)| lambda * l + (1.0 - lambda) * t).collect(),
                };
                let best = if temperature <= 0.0 {
                    let mut best = 0usize;
                    for symbol in 1..vocab {
                        if pick[symbol] > pick[best] {
                            best = symbol;
                        }
                    }
                    best
                } else {
                    let sharp: Vec<f64> = pick.iter().map(|p| p.max(1e-12).powf(1.0 / temperature)).collect();
                    let total: f64 = sharp.iter().sum();
                    draw ^= draw << 13;
                    draw ^= draw >> 7;
                    draw ^= draw << 17;
                    let mut target = (draw as f64 / u64::MAX as f64) * total;
                    let mut chosen = vocab - 1;
                    for (symbol, weight) in sharp.iter().enumerate() {
                        target -= weight;
                        if target <= 0.0 {
                            chosen = symbol;
                            break;
                        }
                    }
                    chosen
                };
                out.push(best as u8);
                if let Some(letter) = alphabet.tokens.get(best).and_then(|code| char::from_u32(*code)) {
                    text.push(letter);
                }
            }
            println!("{arm:>12}: {text}");
        }
    }
}
