//! A real training run: AdamW, batches, a schedule, and a holdout that is never trained on.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashSet;

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer, TransformerGrad};

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn grams(text: &[u8], n: usize) -> HashSet<u64> {
    text.windows(n).map(fold).collect()
}

fn longest_match(written: &[u8], corpus: &[u8]) -> usize {
    let (mut low, mut high, mut best) = (1usize, written.len(), 0usize);
    while low <= high {
        let middle = (low + high) / 2;
        let seen = grams(corpus, middle);
        if written.windows(middle).any(|window| seen.contains(&fold(window))) {
            best = middle;
            low = middle + 1;
        } else {
            high = middle - 1;
        }
    }
    best
}

struct Opt {
    m: Vec<Vec<f32>>,
    v: Vec<Vec<f32>>,
    step: u32,
}

fn adam(param: &mut [f32], grad: &[f32], m: &mut [f32], v: &mut [f32], step: u32, lr: f32) {
    let b1 = 0.9f32;
    let b2 = 0.999f32;
    let eps = 1e-8f32;
    let c1 = 1.0 - b1.powi(step as i32);
    let c2 = 1.0 - b2.powi(step as i32);
    for i in 0..param.len() {
        m[i] = b1 * m[i] + (1.0 - b1) * grad[i];
        v[i] = b2 * v[i] + (1.0 - b2) * grad[i] * grad[i];
        param[i] -= lr * (m[i] / c1) / ((v[i] / c2).sqrt() + eps);
    }
}

fn zeros(n: usize) -> Vec<f32> {
    vec![0.0; n]
}

/// Every weight of the model, in one order, to and from a file.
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

fn load(model: &mut Transformer, path: &str) -> u32 {
    let bytes = std::fs::read(path).expect("read");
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

fn apply(model: &mut Transformer, grad: &TransformerGrad, opt: &mut Opt, lr: f32) {
    let step = opt.step;
    adam(&mut model.embed, &grad.embed, &mut opt.m[0], &mut opt.v[0], step, lr);
    adam(&mut model.norm, &grad.norm, &mut opt.m[1], &mut opt.v[1], step, lr);
    for (index, layer) in model.layers.iter_mut().enumerate() {
        let g = &grad.layers[index];
        let base = 2 + index * 10;
        adam(&mut layer.norm1, &g.norm1, &mut opt.m[base], &mut opt.v[base], step, lr);
        adam(&mut layer.wq, &g.wq, &mut opt.m[base + 1], &mut opt.v[base + 1], step, lr);
        adam(&mut layer.wk, &g.wk, &mut opt.m[base + 2], &mut opt.v[base + 2], step, lr);
        adam(&mut layer.wv, &g.wv, &mut opt.m[base + 3], &mut opt.v[base + 3], step, lr);
        adam(&mut layer.wo, &g.wo, &mut opt.m[base + 4], &mut opt.v[base + 4], step, lr);
        adam(&mut layer.norm2, &g.norm2, &mut opt.m[base + 5], &mut opt.v[base + 5], step, lr);
        adam(&mut layer.w1, &g.w1, &mut opt.m[base + 6], &mut opt.v[base + 6], step, lr);
        adam(&mut layer.b1, &g.b1, &mut opt.m[base + 7], &mut opt.v[base + 7], step, lr);
        adam(&mut layer.w2, &g.w2, &mut opt.m[base + 8], &mut opt.v[base + 8], step, lr);
        adam(&mut layer.b2, &g.b2, &mut opt.m[base + 9], &mut opt.v[base + 9], step, lr);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let label = args.get(1).cloned().unwrap_or_else(|| "web".into());
    let d: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(64);
    let layers: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(2);
    let heads: usize = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(4);
    let context: usize = args.get(5).and_then(|a| a.parse().ok()).unwrap_or(32);
    let steps: usize = args.get(6).and_then(|a| a.parse().ok()).unwrap_or(600);
    let batch: usize = args.get(7).and_then(|a| a.parse().ok()).unwrap_or(16);
    let resume = args.get(8).cloned().unwrap_or_default();
    let upto: usize = args.get(9).and_then(|a| a.parse().ok()).unwrap_or(steps);
    let (train_path, test_path) = if label == "quran" {
        ("/downloads/quran_train.txt", "/downloads/quran_test.txt")
    } else {
        ("/downloads/arabic_train.txt", "/downloads/arabic_test.txt")
    };
    let train_raw = std::fs::read(train_path).expect("train");
    let test_raw = std::fs::read(test_path).expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let mode = args.get(10).cloned().unwrap_or_else(|| "char".into());
    let chars = test_letters.len();
    let to_bits = |symbols: &[u8]| -> Vec<u8> {
        let mut out = Vec::with_capacity(symbols.len() * 8);
        for symbol in symbols {
            for shift in (0..8).rev() {
                out.push((symbol >> shift) & 1);
            }
        }
        out
    };
    let (train, test, vocab) = if mode == "bit" {
        (to_bits(&train), to_bits(&test), 2)
    } else {
        (train, test, 256)
    };

    let config = Config { d, layers, heads, context, vocab };
    let mut model = Transformer::new(config, 12345);
    if args.get(11).map(String::as_str) == Some("signed") {
        model.weight = rutrix::transformer::Weight::Signed;
    }
    let params = model.parameters();
    println!("{label} [{mode}]: d {d}, layers {layers}, heads {heads}, context {context}, {params} parameters, {} training positions, {} held out, {chars} characters", train.len(), test.len());
    let mut opt = Opt { m: (0..2 + layers * 10).map(|_| zeros(1)).collect(), v: (0..2 + layers * 10).map(|_| zeros(1)).collect(), step: 0 };
    // the state has the same shape as the model
    opt.m[0] = zeros(model.embed.len());
    opt.v[0] = zeros(model.embed.len());
    opt.m[1] = zeros(model.norm.len());
    opt.v[1] = zeros(model.norm.len());
    for (index, layer) in model.layers.iter().enumerate() {
        let base = 2 + index * 10;
        for (slot, size) in [layer.norm1.len(), layer.wq.len(), layer.wk.len(), layer.wv.len(), layer.wo.len(), layer.norm2.len(), layer.w1.len(), layer.b1.len(), layer.w2.len(), layer.b2.len()].iter().enumerate() {
            opt.m[base + slot] = zeros(*size);
            opt.v[base + slot] = zeros(*size);
        }
    }

    let mut done = 0u32;
    if !resume.is_empty() && std::path::Path::new(&resume).exists() {
        done = load(&mut model, &resume);
        println!("{label}: resumed at step {done}");
    }

    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let holdout: Vec<usize> = (0..200.min(test.len() - context - 1)).map(|i| i * 3 % (test.len() - context - 1)).collect();
    let started = std::time::Instant::now();
    for step in (done as usize + 1)..=upto {
        let warmup = 100.0f32;
        let lr = 3e-3 * if (step as f32) < warmup { step as f32 / warmup } else { 0.5 * (1.0 + ((step as f32 - warmup) / (steps as f32) * std::f32::consts::PI).cos()) }.max(0.05);
        let mut total = 0f32;
        let mut accumulated: Option<TransformerGrad> = None;
        for _ in 0..batch {
            let start = (next() as usize) % (train.len() - context - 1);
            let window = &train[start..start + context];
            let last = train[start + context];
            let (loss, grad) = model.loss_and_grad(window, last);
            total += loss;
            match &mut accumulated {
                None => accumulated = Some(grad),
                Some(sum) => {
                    for (a, b) in sum.embed.iter_mut().zip(grad.embed.iter()) { *a += *b / batch as f32; }
                    for (a, b) in sum.norm.iter_mut().zip(grad.norm.iter()) { *a += *b / batch as f32; }
                    for (la, lb) in sum.layers.iter_mut().zip(grad.layers.iter()) {
                        for (a, b) in la.norm1.iter_mut().zip(lb.norm1.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.wq.iter_mut().zip(lb.wq.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.wk.iter_mut().zip(lb.wk.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.wv.iter_mut().zip(lb.wv.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.wo.iter_mut().zip(lb.wo.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.norm2.iter_mut().zip(lb.norm2.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.w1.iter_mut().zip(lb.w1.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.b1.iter_mut().zip(lb.b1.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.w2.iter_mut().zip(lb.w2.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.b2.iter_mut().zip(lb.b2.iter()) { *a += *b / batch as f32; }
                    }
                }
            }
        }
        opt.step += 1;
        if let Some(sum) = accumulated {
            apply(&mut model, &sum, &mut opt, lr);
        }
        if step % 200 == 0 || step == 1 {
            let mut hold = 0f32;
            for index in &holdout {
                hold += model.loss_and_grad(&test[*index..*index + context], test[*index + context]).0;
            }
            hold /= holdout.len() as f32;
            println!("step {step}: train loss {:.4}, holdout loss {:.4}, lr {lr:.5}, {:.1}s", total / batch as f32, hold, started.elapsed().as_secs_f64());
        }
    }
    if !resume.is_empty() {
        save(&mut model, upto as u32, &resume);
        println!("{label}: saved at step {upto}");
    }

    if upto != steps {
        println!("{label}: chunk done at {upto} of {steps}, {:.1}s", started.elapsed().as_secs_f64());
        return;
    }

    let predict = |model: &Transformer, window: &[u8]| -> u8 {
        let logits = model.logits(window);
        let row = &logits[logits.len() - vocab..];
        let mut best = 0usize;
        for byte in 1..vocab {
            if row[byte] > row[best] {
                best = byte;
            }
        }
        best as u8
    };

    // what a character costs: the negative log of the probability the model gave the truth
    let mut nll = 0f64;
    let mut scored = 0usize;
    let mut right = 0usize;
    for position in context..(test.len() - 1).min(context + 8000) {
        let logits = model.logits(&test[position - context..position]);
        let row = &logits[logits.len() - vocab..];
        let max = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
        let total: f32 = row.iter().map(|value| (value - max).exp()).sum();
        let target = usize::from(test[position]);
        let p = f64::from(((row[target] - max).exp()) / total);
        nll -= p.ln() / std::f64::consts::LN_2;
        scored += 1;
        if predict(&model, &test[position - context..position]) == test[position] {
            right += 1;
        }
    }
    if mode == "bit" {
        println!("{label} d {d} bits: {:.4} bits a character over {} characters", nll / (scored as f64 / 8.0), scored / 8);
    } else {
        println!("{label} d {d}: accuracy {right}/{scored} = {:.2}%, {:.4} bits a character", 100.0 * right as f64 / scored as f64, nll / scored as f64);
    }

    for seed in ["أعلنت وزارة التربية والتعليم نتائج", "النهاردة الجو حر قوي وانا رايح"] {
        let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
        while window.len() < context {
            window.insert(0, 0);
        }
        let mut written: Vec<u8> = Vec::new();
        for _ in 0..600 {
            let token = predict(&model, &window[window.len() - context..]);
            written.push(token);
            window.push(token);
        }
        let longest = longest_match(&written, &train);
        let seen12 = grams(&train, 12);
        let found = written.windows(12).filter(|w| seen12.contains(&fold(w))).count();
        let mut period = 0usize;
        for p in 1..=64 {
            let mut start = written.len();
            while start > p && written[start - 1] == written[start - 1 - p] {
                start -= 1;
            }
            if written.len() - start >= 24 && written.len() - start >= 3 * p {
                period = p;
                break;
            }
        }
        let mut distinct = [false; 256];
        for t in &written {
            distinct[usize::from(*t)] = true;
        }
        let text: String = written.iter().map(|t| char::from_u32(alphabet.tokens[usize::from(*t)]).unwrap_or('?')).collect();
        println!("  seed {seed:?}: longest run {longest}, 12-gram {:.1}%, loop {period}, distinct {}/600", 100.0 * found as f64 / (written.len() - 11) as f64, distinct.iter().filter(|s| **s).count());
        println!("  raw {}", &text[..text.char_indices().nth(110).map(|(i, _)| i).unwrap_or(text.len())]);
    }
    println!("trained in {:.1}s", started.elapsed().as_secs_f64());
}
