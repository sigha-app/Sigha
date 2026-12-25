//! The ladder teaches, the transformer learns: can the table's function fit in a network?
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::{Alphabet, LetterLadder};
use rutrix::transformer::{Config, Transformer, TransformerGrad};

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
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

fn add_into(sum: &mut TransformerGrad, grad: &TransformerGrad, scale: f32) {
    for (a, b) in sum.embed.iter_mut().zip(grad.embed.iter()) { *a += b * scale; }
    for (a, b) in sum.norm.iter_mut().zip(grad.norm.iter()) { *a += b * scale; }
    for (la, lb) in sum.layers.iter_mut().zip(grad.layers.iter()) {
        for (a, b) in la.norm1.iter_mut().zip(lb.norm1.iter()) { *a += b * scale; }
        for (a, b) in la.wq.iter_mut().zip(lb.wq.iter()) { *a += b * scale; }
        for (a, b) in la.wk.iter_mut().zip(lb.wk.iter()) { *a += b * scale; }
        for (a, b) in la.wv.iter_mut().zip(lb.wv.iter()) { *a += b * scale; }
        for (a, b) in la.wo.iter_mut().zip(lb.wo.iter()) { *a += b * scale; }
        for (a, b) in la.norm2.iter_mut().zip(lb.norm2.iter()) { *a += b * scale; }
        for (a, b) in la.w1.iter_mut().zip(lb.w1.iter()) { *a += b * scale; }
        for (a, b) in la.b1.iter_mut().zip(lb.b1.iter()) { *a += b * scale; }
        for (a, b) in la.w2.iter_mut().zip(lb.w2.iter()) { *a += b * scale; }
        for (a, b) in la.b2.iter_mut().zip(lb.b2.iter()) { *a += b * scale; }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let d: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(64);
    let layers: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(2);
    let context: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(32);
    let steps: usize = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(4000);
    let batch: usize = args.get(5).and_then(|a| a.parse().ok()).unwrap_or(8);

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);

    let mut tally = vec![0f64; 256];
    for token in &train {
        tally[usize::from(*token)] += 1.0;
    }
    let all: f64 = tally.iter().sum();
    let unigram: Vec<f64> = tally.iter().map(|count| (count + 0.5) / (all + 0.5 * 256.0)).collect();

    let widths = [32usize, 16, 8, 4, 2];
    let ladder = LetterLadder::build(&train, &widths);
    let mut contexts = 0usize;
    let mut entries = 0usize;
    for slot in 0..widths.len() {
        contexts += ladder.table(slot).len();
        entries += ladder.table(slot).values().map(|v| v.len()).sum::<usize>();
    }
    println!("# the teacher: {} contexts over five widths, {} entries, about {:.1} MB as a hash table with a vector a context", contexts, entries, (contexts * 24 + entries * 6) as f64 / 1e6);

    // the teacher's distribution for the next symbol, its own backoff, mixed with the unigram
    let teacher = |window: &[u8]| -> Vec<f32> {
        let mut out = vec![0f32; 256];
        for (slot, width) in widths.iter().enumerate() {
            if window.len() < *width {
                continue;
            }
            if let Some(cell) = ladder.table(slot).get(&fold(&window[window.len() - *width..])) {
                let mut total = 0.0f64;
                for (_, count) in cell {
                    total += f64::from(*count);
                }
                // every symbol keeps its unigram share, so nothing is ever impossible
                for symbol in 0..256 {
                    out[symbol] = (unigram[symbol] / (total + 1.0)) as f32;
                }
                for (symbol, count) in cell {
                    out[usize::from(*symbol)] += (f64::from(*count) / (total + 1.0)) as f32;
                }
                return out;
            }
        }
        for symbol in 0..256 {
            out[symbol] = unigram[symbol] as f32;
        }
        out
    };

    let mut model = Transformer::new(Config { d, layers, heads: 4, context, vocab: 256 }, 12345);
    let params = model.parameters();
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
    for step in 1..=steps {
        let warmup = 100.0f32;
        let lr = 3e-3 * if (step as f32) < warmup { step as f32 / warmup } else { 0.5 * (1.0 + ((step as f32 - warmup) / (steps as f32) * std::f32::consts::PI).cos()) }.max(0.05);
        let mut accumulated: Option<TransformerGrad> = None;
        for _ in 0..batch {
            let start = (next() as usize) % (train.len() - context - 1);
            let window = &train[start..start + context];
            let target = teacher(window);
            let (_, grad) = model.loss_and_grad_soft(window, &target);
            match &mut accumulated {
                None => accumulated = Some(grad),
                Some(sum) => add_into(sum, &grad, 1.0 / batch as f32),
            }
        }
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
                adam(tensor, grads[slot], &mut opt_m[slot], &mut opt_v[slot], step as u32, lr);
            }
        }
    }
    let trained = started.elapsed().as_secs_f64();

    // what a character costs the student, against the true next one, on the two sets
    let measure = |text: &[u8], limit: usize| -> (f64, f64, usize) {
        let mut nll = 0f64;
        let mut teacher_nll = 0f64;
        let mut scored = 0usize;
        for position in context..(text.len() - 1).min(context + limit) {
            let window = &text[position - context..position];
            let logits = model.logits(window);
            let row = &logits[logits.len() - 256..];
            let top = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let weights: Vec<f64> = row.iter().map(|v| f64::from((v - top).exp())).collect();
            let total: f64 = weights.iter().sum();
            let target = usize::from(text[position]);
            nll -= (weights[target] / total).ln() / std::f64::consts::LN_2;
            let theirs = teacher(window);
            teacher_nll -= f64::from(theirs[target]).ln() / std::f64::consts::LN_2;
            scored += 1;
        }
        (nll / scored as f64, teacher_nll / scored as f64, scored)
    };
    let (held, teacher_held, scored) = measure(&test, 1000);
    let (seen, teacher_seen, _) = measure(&train, 1000);
    println!("RESULT|d {d}|layers {layers}|context {context}|{steps} steps|student params {params}|ladder contexts {contexts}|held out {held:.4}|teacher on the same {teacher_held:.4}|trained on {seen:.4}|teacher there {teacher_seen:.4}|{scored} letters|{trained:.0}s");
}
