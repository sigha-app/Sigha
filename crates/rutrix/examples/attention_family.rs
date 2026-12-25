//! One transformer, several attention weights: the same everything, only the weight changes.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashSet;

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer, TransformerGrad, Weight};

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

fn adam(param: &mut [f32], grad: &[f32], m: &mut [f32], v: &mut [f32], step: u32, lr: f32) {
    let (b1, b2, eps) = (0.9f32, 0.999f32, 1e-8f32);
    let c1 = 1.0 - b1.powi(step as i32);
    let c2 = 1.0 - b2.powi(step as i32);
    for i in 0..param.len() {
        m[i] = b1 * m[i] + (1.0 - b1) * grad[i];
        v[i] = b2 * v[i] + (1.0 - b2) * grad[i] * grad[i];
        param[i] -= lr * (m[i] / c1) / ((v[i] / c2).sqrt() + eps);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let label = args.get(1).cloned().unwrap_or_else(|| "web".into());
    let d: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(64);
    let layers: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(2);
    let heads: usize = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(4);
    let context: usize = args.get(5).and_then(|a| a.parse().ok()).unwrap_or(32);
    let steps: usize = args.get(6).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let batch: usize = args.get(7).and_then(|a| a.parse().ok()).unwrap_or(8);
    let kind = args.get(8).cloned().unwrap_or_else(|| "softmax".into());
    let epsilon: f32 = args.get(9).and_then(|a| a.parse().ok()).unwrap_or(f32::INFINITY);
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
    let _chars = test_letters.len();

    let mut model = Transformer::new(Config { d, layers, heads, context, vocab: 256 }, 12345);
    model.weight = match kind.as_str() { "det" => Weight::DetFilter, "prune" => Weight::Prune, "signed" => Weight::Signed, "table" => Weight::Table, _ => Weight::Softmax };
    model.epsilon = epsilon;
    model.keep = args.get(10).and_then(|a| a.parse().ok()).unwrap_or(0);
    if kind == "table" {
        // the score of a pair is how often the two symbols stood beside each other in the training
        // text, read straight out. Nothing here is learned.
        // a bitmap: one bit a pair, possible or impossible, and nothing in between
        let mut bitmap = vec![f32::NEG_INFINITY; 256 * 256];
        for position in 1..train.len() {
            bitmap[usize::from(train[position]) * 256 + usize::from(train[position - 1])] = 0.0;
        }
        let filled = bitmap.iter().filter(|v| v.is_finite()).count();
        let possible = alphabet.len() * alphabet.len();
        println!("# the bitmap: {filled} of {} pairs set, {:.2}% of the {} pairs the alphabet allows, {} bytes",
            256 * 256, 100.0 * filled as f64 / possible as f64, possible, bitmap.len() / 8);
        model.table = bitmap;
    }
    model.coupling = args.get(11).and_then(|a| a.parse().ok()).unwrap_or(0);
    let mut opt_m: Vec<Vec<f32>> = Vec::new();
    let mut opt_v: Vec<Vec<f32>> = Vec::new();
    let mut sizes: Vec<usize> = vec![model.embed.len(), model.norm.len()];
    for layer in &model.layers {
        sizes.extend_from_slice(&[layer.norm1.len(), layer.wq.len(), layer.wk.len(), layer.wv.len(), layer.wo.len(), layer.norm2.len(), layer.w1.len(), layer.b1.len(), layer.w2.len(), layer.b2.len()]);
    }
    for size in &sizes {
        opt_m.push(vec![0f32; *size]);
        opt_v.push(vec![0f32; *size]);
    }
    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let started = std::time::Instant::now();
    let mut opt_step = 0u32;
    for step in 1..=steps {
        let warmup = 100.0f32;
        let lr = 3e-3 * if (step as f32) < warmup { step as f32 / warmup } else { 0.5 * (1.0 + ((step as f32 - warmup) / (steps as f32) * std::f32::consts::PI).cos()) }.max(0.05);
        let mut accumulated: Option<TransformerGrad> = None;
        for _ in 0..batch {
            let start = (next() as usize) % (train.len() - context - 1);
            let (_, grad) = model.loss_and_grad(&train[start..start + context], train[start + context]);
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
        opt_step += 1;
        if let Some(sum) = accumulated {
            let mut all: Vec<&mut Vec<f32>> = vec![&mut model.embed, &mut model.norm];
            for layer in model.layers.iter_mut() {
                all.push(&mut layer.norm1);
                all.push(&mut layer.wq);
                all.push(&mut layer.wk);
                all.push(&mut layer.wv);
                all.push(&mut layer.wo);
                all.push(&mut layer.norm2);
                all.push(&mut layer.w1);
                all.push(&mut layer.b1);
                all.push(&mut layer.w2);
                all.push(&mut layer.b2);
            }
            let grads: Vec<&Vec<f32>> = std::iter::once(&sum.embed).chain(std::iter::once(&sum.norm))
                .chain(sum.layers.iter().flat_map(|l| [&l.norm1, &l.wq, &l.wk, &l.wv, &l.wo, &l.norm2, &l.w1, &l.b1, &l.w2, &l.b2]))
                .collect();
            for (slot, tensor) in all.iter_mut().enumerate() {
                adam(tensor, grads[slot], &mut opt_m[slot], &mut opt_v[slot], opt_step, lr);
            }
        }
    }
    let trained = started.elapsed().as_secs_f64();

    let predict = |model: &Transformer, window: &[u8]| -> u8 {
        let logits = model.logits(window);
        let row = &logits[logits.len() - 256..];
        let mut best = 0usize;
        for byte in 1..256 {
            if row[byte] > row[best] {
                best = byte;
            }
        }
        best as u8
    };

    let mut nll = 0f64;
    let mut right = 0usize;
    let mut scored = 0usize;
    for position in context..(test.len() - 1).min(context + 3000) {
        let logits = model.logits(&test[position - context..position]);
        let row = &logits[logits.len() - 256..];
        let top = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
        let total: f32 = row.iter().map(|value| (value - top).exp()).sum();
        let target = usize::from(test[position]);
        nll -= f64::from((row[target] - top).exp() / total).ln() / std::f64::consts::LN_2;
        scored += 1;
        if predict(&model, &test[position - context..position]) == test[position] {
            right += 1;
        }
    }

    let mut written: Vec<u8> = Vec::new();
    let mut window: Vec<u8> = alphabet.encode(&"أعلنت وزارة التربية والتعليم نتائج".chars().map(|c| c as u32).collect::<Vec<u32>>());
    while window.len() < context {
        window.insert(0, 0);
    }
    for _ in 0..600 {
        let token = predict(&model, &window[window.len() - context..]);
        written.push(token);
        window.push(token);
    }
    let seen = grams(&train, 12);
    let copied = written.windows(12).filter(|w| seen.contains(&fold(w))).count();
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
    for token in &written {
        distinct[usize::from(*token)] = true;
    }
    let (kept, alone, empty) = model.attention_stats(&test[..context.max(64)]);
    let (cell_size, extra_size) = model.coupling_stats(&test[..context.max(64)]);
    let text: String = written.iter().map(|t| char::from_u32(alphabet.tokens[usize::from(*t)]).unwrap_or('?')).collect();
    let accuracy = 100.0 * right as f64 / scored as f64;
    let bits = nll / scored as f64;
    let copy = 100.0 * copied as f64 / (written.len() - 11) as f64;
    let longest = longest_match(&written, &train);
    let distinct_share = 100.0 * distinct.iter().filter(|s| **s).count() as f64 / 600.0;
    println!("RESULT|{label}|{kind}|{d}|{layers}|{context}|{steps}|{accuracy:.2}|{bits:.4}|{copy:.2}|{period}|{longest}|{distinct_share:.1}|{kept:.3}|{alone:.3}|{empty:.3}|{cell_size:.4}|{extra_size:.4}|{trained:.0}");
    println!("RAW {}", &text[..text.char_indices().nth(200).map(|(i, _)| i).unwrap_or(text.len())]);
}
