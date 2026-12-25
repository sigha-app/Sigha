//! Does a dump give back the model that wrote it?
//!
//! The question is not academic: every number measured on a reloaded model is a number about a
//! different model if the answer is no, and the difference showed up as three and a half bits a
//! character between a model in the process that trained it and the same file read back.
//!
//! This reads a dump, evaluates it, writes it again, reads that back into a second model, and
//! evaluates again. Two numbers that differ say the round trip is lossy; two that agree say the
//! loss is somewhere else. A checksum of every tensor is printed beside each, so the weights
//! themselves are compared and not only what they score.

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer};

const CONTEXT: usize = 48;

fn tensors(model: &mut Transformer) -> Vec<&mut Vec<f32>> {
    let mut out: Vec<&mut Vec<f32>> = vec![&mut model.embed, &mut model.norm];
    for layer in model.layers.iter_mut() {
        out.push(&mut layer.norm1);
        out.push(&mut layer.wq);
        out.push(&mut layer.wk);
        out.push(&mut layer.wv);
        out.push(&mut layer.wo);
        out.push(&mut layer.norm2);
        out.push(&mut layer.w1);
        out.push(&mut layer.b1);
        out.push(&mut layer.w2);
        out.push(&mut layer.b2);
    }
    out
}

fn load(model: &mut Transformer, path: &str) -> u32 {
    let bytes = std::fs::read(path).expect("read the dump");
    let step = u32::from_le_bytes(bytes[0..4].try_into().expect("four"));
    let mut at = 4usize;
    for tensor in tensors(model) {
        for value in tensor.iter_mut() {
            *value = f32::from_le_bytes(bytes[at..at + 4].try_into().expect("four"));
            at += 4;
        }
    }
    step
}

fn save(model: &mut Transformer, step: u32, path: &str) {
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(&step.to_le_bytes());
    for tensor in tensors(model) {
        for value in tensor.iter() {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
    }
    std::fs::write(path, &bytes).expect("write");
}

/// A fold of every weight, so two models are compared by their numbers and not by their score.
fn checksum(model: &mut Transformer) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for tensor in tensors(model) {
        for value in tensor.iter() {
            for byte in value.to_le_bytes() {
                hash ^= u64::from(byte);
                hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
            }
        }
    }
    hash
}

fn score(model: &Transformer, test: &[u8]) -> (f64, f64) {
    let mut nll = 0f64;
    let mut right = 0usize;
    let mut scored = 0usize;
    for position in CONTEXT..(test.len() - 1).min(CONTEXT + 2000) {
        let logits = model.logits(&test[position - CONTEXT..position]);
        let row = &logits[logits.len() - 256..];
        let top = row.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let total: f32 = row.iter().map(|value| (value - top).exp()).sum();
        let target = usize::from(test[position]);
        nll -= f64::from((row[target] - top).exp() / total).max(1e-12).ln() / std::f64::consts::LN_2;
        let mut best = 0usize;
        for slot in 1..256 {
            if row[slot] > row[best] {
                best = slot;
            }
        }
        if best == target {
            right += 1;
        }
        scored += 1;
    }
    (nll / scored as f64, 100.0 * right as f64 / scored as f64)
}

fn main() {
    let train_raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read_to_string("/downloads/arabic_test.txt").expect("test");
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let alphabet = Alphabet::from(&letters(&train_raw));
    let test = alphabet.encode(&letters(&test_raw));

    let config = Config { d: 64, layers: 2, heads: 4, context: CONTEXT, vocab: 256 };
    let mut first = Transformer::new(config, 12345);
    let step = load(&mut first, "/downloads/quran.dump");
    let (a_bits, a_hits) = score(&first, &test);
    println!("loaded: step {step}, checksum {:016x}, {a_bits:.4} bits, {a_hits:.2}%", checksum(&mut first));

    save(&mut first, step, "/tmp/roundtrip.dump");
    let mut second = Transformer::new(config, 999);
    let step2 = load(&mut second, "/tmp/roundtrip.dump");
    let (b_bits, b_hits) = score(&second, &test);
    println!("reloaded: step {step2}, checksum {:016x}, {b_bits:.4} bits, {b_hits:.2}%", checksum(&mut second));

    let (c_bits, c_hits) = score(&first, &test);
    println!("first model again: {c_bits:.4} bits, {c_hits:.2}%");
}
