//! The training, and only the training: warmup, decay, clipping, and the best point kept by
//! held-out rather than by step count. Everything else today changed the architecture; this
//! changes how the weights are walked.
//!
//! Run: `cargo run --release --example train_fix -- <d> <layers> <steps> <batch> <context> <clip> <warmup>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::time::Instant;

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer, TransformerGrad};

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

fn gradient_tensors(grad: &mut TransformerGrad) -> Vec<&mut Vec<f32>> {
    let mut out: Vec<&mut Vec<f32>> = vec![&mut grad.embed, &mut grad.norm];
    for layer in grad.layers.iter_mut() {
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

fn adam(param: &mut [f32], grad: &[f32], m: &mut [f32], v: &mut [f32], step: u32, lr: f32, decay: f32) {
    let (b1, b2, eps) = (0.9f32, 0.999f32, 1e-8f32);
    let c1 = 1.0 - b1.powi(step as i32);
    let c2 = 1.0 - b2.powi(step as i32);
    for at in 0..param.len() {
        m[at] = b1 * m[at] + (1.0 - b1) * grad[at];
        v[at] = b2 * v[at] + (1.0 - b2) * grad[at] * grad[at];
        // the decay pulls every weight back towards zero, which is the term that keeps a run
        // from walking off after its best point
        param[at] -= lr * ((m[at] / c1) / ((v[at] / c2).sqrt() + eps) + decay * param[at]);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let d: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(64);
    let layers: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(2);
    let steps: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let batch: usize = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(8);
    let context: usize = args.get(5).and_then(|a| a.parse().ok()).unwrap_or(32);
    let clip: f32 = args.get(6).and_then(|a| a.parse().ok()).unwrap_or(1.0);
    let warmup: usize = args.get(7).and_then(|a| a.parse().ok()).unwrap_or(200);
    let decay: f32 = args.get(8).and_then(|a| a.parse().ok()).unwrap_or(0.0);

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);

    let mut model = Transformer::new(Config { d, layers, heads: 4, context, vocab: 256 }, 12345);
    let mut first: Vec<Vec<f32>> = Vec::new();
    let mut second: Vec<Vec<f32>> = Vec::new();
    for tensor in tensors(&mut model) {
        first.push(vec![0f32; tensor.len()]);
        second.push(vec![0f32; tensor.len()]);
    }

    // the held-out measure, the same one every arm today was read through
    let measure = |model: &mut Transformer| -> (f64, f64) {
        let end = (context + 1500).min(test.len() - 1);
        let mut nll = 0f64;
        let mut right = 0usize;
        let mut scored = 0usize;
        for position in context..end {
            let logits = model.logits(&test[position - context..position]);
            let row = &logits[logits.len() - 256..];
            let top = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let total: f32 = row.iter().map(|value| (value - top).exp()).sum();
            let target = usize::from(test[position]);
            nll -= f64::from((row[target] - top).exp() / total).ln() / std::f64::consts::LN_2;
            let mut best = 0usize;
            for byte in 1..256 {
                if row[byte] > row[best] {
                    best = byte;
                }
            }
            if best == target {
                right += 1;
            }
            scored += 1;
        }
        (nll / scored as f64, 100.0 * right as f64 / scored as f64)
    };

    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut best = (f64::INFINITY, 0usize, 0f64);
    let mut best_weights: Vec<Vec<f32>> = Vec::new();
    let mut norms: Vec<f32> = Vec::new();
    let mut last_norm = 0f32;
    let started = Instant::now();
    for step in 1..=steps {
        // warmup then a cosine decay to a tenth, so the weights settle before they travel
        let progress = step as f32 / steps as f32;
        let warm = (step as f32 / warmup.max(1) as f32).min(1.0);
        let schedule = 0.1 + 0.9 * 0.5 * (1.0 + (std::f32::consts::PI * progress).cos());
        let lr = 3e-3 * warm * schedule;

        let mut sum: Option<TransformerGrad> = None;
        for _ in 0..batch {
            let at = context + (next() as usize) % (train.len() - context - 1);
            let (_, grad) = model.loss_and_grad(&train[at - context..at], train[at]);
            match &mut sum {
                None => sum = Some(grad),
                Some(total) => {
                    let mut grad = grad;
                    let pieces = gradient_tensors(&mut grad);
                    let mut into = gradient_tensors(total);
                    for (piece, slot) in pieces.iter().zip(into.iter_mut()) {
                        for (value, target) in piece.iter().zip(slot.iter_mut()) {
                            *target += value;
                        }
                    }
                }
            }
        }
        if let Some(mut total) = sum {
            let mut pieces = gradient_tensors(&mut total);
            let norm: f32 = pieces
                .iter()
                .map(|piece| piece.iter().map(|value| value * value).sum::<f32>())
                .sum::<f32>()
                .sqrt()
                / batch as f32;
            norms.push(norm);
            last_norm = norm;
            let scale = if norm > clip { clip / norm } else { 1.0 };
            for piece in pieces.iter_mut() {
                for value in piece.iter_mut() {
                    *value *= scale / batch as f32;
                }
            }
            let mut parameters = tensors(&mut model);
            for (slot, parameter) in parameters.iter_mut().enumerate() {
                adam(parameter, pieces[slot], &mut first[slot], &mut second[slot], step as u32, lr, decay);
            }
        }
        if step % 250 == 0 || step == 1 || step == steps {
            let (bits, accuracy) = measure(&mut model);
            if bits < best.0 {
                best = (bits, step, accuracy);
                best_weights = tensors(&mut model).iter().map(|tensor| tensor.to_vec()).collect();
            }
            let recent: f32 = norms.iter().rev().take(50).sum::<f32>() / 50.0f32.min(norms.len() as f32);
            println!(
                "CURVE|d {d}|step {step}|lr {lr:.6}|gradient norm {last_norm:.4}|mean of the last fifty {recent:.4}|held out {bits:.4} bits {accuracy:.2}%|best {:.4} at step {}",
                best.0, best.1
            );
        }
    }
    let trained = started.elapsed().as_secs_f64();
    let (final_bits, final_accuracy) = measure(&mut model);
    println!(
        "SUMMARY|d {d}|{steps} steps in {trained:.0}s|best {:.4} bits at step {} ({:.2}%)|final {final_bits:.4} ({final_accuracy:.2}%)|the gap best to final {:.4}|gradient norm largest {:.4} median {:.4}|{} bytes of parameter",
        best.0,
        best.1,
        best.2,
        final_bits - best.0,
        norms.iter().cloned().fold(0f32, f32::max),
        {
            let mut sorted = norms.clone();
            sorted.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
            sorted[sorted.len() / 2]
        },
        best_weights.iter().map(|tensor| tensor.len() * 4).sum::<usize>()
    );
}
