//! Does the FFN carry the difference? Two runs of the same transformer, same seed, same data,
//! same positions, same parameter count: one with the feed-forward live, one with it dead.
//!
//! The FFN is the 4*d hidden layer every transformer block has. `rutrix::model` has no FFN at
//! all (its block is attention and a distance bias); `rutrix::transformer` has one. This probe
//! uses the transformer and switches the FFN off by zeroing `w1,b1,w2,b2` and freezing their
//! gradients, so the two runs differ in nothing but whether the FFN contributes.
//!
//! Run: `cargo run --release --example ffn_probe -- <steps>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads `arabic_train.txt` and
//! `arabic_test.txt` from `/downloads`, which is not in this repository.

use std::collections::HashMap;

use rutrix::transformer::{Config, Transformer, TransformerGrad};

const D: usize = 64;
const LAYERS: usize = 2;
const HEADS: usize = 4;
const CONTEXT: usize = 64;
const VOCAB: usize = 256;
const SEED: u64 = 424_242;

fn alphabet(text: &[u8]) -> Vec<u8> {
    // 153 symbols ranked by (-count, codepoint), the ranking the numbers file uses
    let mut count: HashMap<u8, usize> = HashMap::new();
    for b in text {
        *count.entry(*b).or_insert(0) += 1;
    }
    let mut symbols: Vec<(u8, usize)> = count.into_iter().collect();
    symbols.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    symbols.into_iter().take(VOCAB).map(|(s, _)| s).collect()
}

fn encode(text: &[u8], _alpha: &[u8]) -> Vec<u8> {
    text.to_vec()
}

/// 32 windows of 64: `at = w*(L-66)/32`, the target is the symbol after each position.
fn ground(test: &[u8], alpha: &[u8]) -> Vec<(usize, u8)> {
    let encoded = encode(test, alpha);
    let l = encoded.len();
    let mut out = Vec::with_capacity(2048);
    for w in 0..32usize {
        let at = w * (l - 66) / 32;
        for p in 0..CONTEXT {
            if at + p + 1 >= l {
                break;
            }
            out.push((at + p, encoded[at + p + 1]));
        }
    }
    out
}

fn bits(model: &Transformer, encoded: &[u8], positions: &[(usize, u8)]) -> (f64, f64) {
    let (b, a, _) = bits_vec(model, encoded, positions);
    (b, a)
}

fn bits_vec(model: &Transformer, encoded: &[u8], positions: &[(usize, u8)]) -> (f64, f64, Vec<f64>) {
    let mut sum = 0f64;
    let mut hits = 0usize;
    let mut per: Vec<f64> = Vec::with_capacity(positions.len());
    for (at, target) in positions {
        let window = &encoded[at + 1 - CONTEXT.min(at + 1)..at + 1];
        let full = model.logits(window);
        let row = &full[full.len() - 256..];
        let top = row.iter().cloned().fold(f32::MIN, f32::max);
        let total: f64 = row.iter().map(|v| f64::from((v - top).exp())).sum();
        let p = f64::from((row[usize::from(*target)] - top).exp()) / total;
        let cost = -p.ln() / std::f64::consts::LN_2;
        sum += cost;
        per.push(cost);
        let best = row
            .iter()
            .enumerate()
            .max_by(|a, b| a.1.partial_cmp(b.1).unwrap())
            .map(|(i, _)| i)
            .unwrap_or(0);
        if best == usize::from(*target) {
            hits += 1;
        }
    }
    let n = positions.len() as f64;
    (sum / n, 100.0 * hits as f64 / n, per)
}

fn dead_ffn(model: &mut Transformer) {
    for layer in model.layers.iter_mut() {
        for w in layer.w1.iter_mut() {
            *w = 0.0;
        }
        for w in layer.b1.iter_mut() {
            *w = 0.0;
        }
        for w in layer.w2.iter_mut() {
            *w = 0.0;
        }
        for w in layer.b2.iter_mut() {
            *w = 0.0;
        }
    }
}

fn freeze_ffn(grad: &mut TransformerGrad) {
    for layer in grad.layers.iter_mut() {
        for w in layer.w1.iter_mut() {
            *w = 0.0;
        }
        for w in layer.b1.iter_mut() {
            *w = 0.0;
        }
        for w in layer.w2.iter_mut() {
            *w = 0.0;
        }
        for w in layer.b2.iter_mut() {
            *w = 0.0;
        }
    }
}

fn train(steps: usize, ffn: bool, train_text: &[u8], encoded: &[u8], test_encoded: &[u8], positions: &[(usize, u8)]) -> (f64, f64, usize, Vec<f64>) {
    let mut model = Transformer::new(
        Config { d: D, layers: LAYERS, heads: HEADS, context: CONTEXT, vocab: VOCAB },
        SEED,
    );
    if !ffn {
        dead_ffn(&mut model);
    }
    let parameters = model.parameters();

    // Adam state, one pair per parameter vector
    let mut sizes: Vec<usize> = vec![model.embed.len(), model.norm.len()];
    for layer in model.layers.iter() {
        for v in [&layer.norm1, &layer.wq, &layer.wk, &layer.wv, &layer.wo, &layer.norm2, &layer.w1, &layer.b1, &layer.w2, &layer.b2] {
            sizes.push(v.len());
        }
    }
    let mut m: Vec<Vec<f32>> = sizes.iter().map(|s| vec![0f32; *s]).collect();
    let mut v: Vec<Vec<f32>> = sizes.iter().map(|s| vec![0f32; *s]).collect();

    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let batch = 4usize;
    let _ = train_text;
    for step in 1..=steps {
        let mut sum: Option<TransformerGrad> = None;
        for _ in 0..batch {
            let start = (next() as usize) % (encoded.len() - CONTEXT - 1);
            let (_, grad) = model.loss_and_grad(&encoded[start..start + CONTEXT], encoded[start + CONTEXT]);
            match &mut sum {
                None => sum = Some(grad),
                Some(acc) => {
                    let s = 1.0 / batch as f32;
                    for (a, b) in acc.embed.iter_mut().zip(grad.embed.iter()) { *a += *b * s; }
                    for (a, b) in acc.norm.iter_mut().zip(grad.norm.iter()) { *a += *b * s; }
                    for (la, lb) in acc.layers.iter_mut().zip(grad.layers.iter()) {
                        for (a, b) in la.norm1.iter_mut().zip(lb.norm1.iter()) { *a += *b * s; }
                        for (a, b) in la.wq.iter_mut().zip(lb.wq.iter()) { *a += *b * s; }
                        for (a, b) in la.wk.iter_mut().zip(lb.wk.iter()) { *a += *b * s; }
                        for (a, b) in la.wv.iter_mut().zip(lb.wv.iter()) { *a += *b * s; }
                        for (a, b) in la.wo.iter_mut().zip(lb.wo.iter()) { *a += *b * s; }
                        for (a, b) in la.norm2.iter_mut().zip(lb.norm2.iter()) { *a += *b * s; }
                        for (a, b) in la.w1.iter_mut().zip(lb.w1.iter()) { *a += *b * s; }
                        for (a, b) in la.b1.iter_mut().zip(lb.b1.iter()) { *a += *b * s; }
                        for (a, b) in la.w2.iter_mut().zip(lb.w2.iter()) { *a += *b * s; }
                        for (a, b) in la.b2.iter_mut().zip(lb.b2.iter()) { *a += *b * s; }
                    }
                }
            }
        }
        if let Some(mut grad) = sum {
            if !ffn {
                freeze_ffn(&mut grad);
            }
            {
                let mut norm2 = 0f64;
                for v in grad.embed.iter() { norm2 += f64::from(*v) * f64::from(*v); }
                for v in grad.norm.iter() { norm2 += f64::from(*v) * f64::from(*v); }
                for layer in grad.layers.iter() {
                    for tensor in [&layer.norm1, &layer.wq, &layer.wk, &layer.wv, &layer.wo, &layer.norm2, &layer.w1, &layer.b1, &layer.w2, &layer.b2] {
                        for v in tensor.iter() { norm2 += f64::from(*v) * f64::from(*v); }
                    }
                }
                if std::env::var("PROBE_NORM").is_ok() {
                    let (nb, _) = bits(&model, test_encoded, positions);
                    println!("NORM|{step}|{ffn}|{:.6}|{nb:.4}", norm2.sqrt());
                }
            }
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
            let mut grads: Vec<&mut Vec<f32>> = vec![&mut grad.embed, &mut grad.norm];
            for layer in grad.layers.iter_mut() {
                grads.push(&mut layer.norm1);
                grads.push(&mut layer.wq);
                grads.push(&mut layer.wk);
                grads.push(&mut layer.wv);
                grads.push(&mut layer.wo);
                grads.push(&mut layer.norm2);
                grads.push(&mut layer.w1);
                grads.push(&mut layer.b1);
                grads.push(&mut layer.w2);
                grads.push(&mut layer.b2);
            }
            let base_lr: f32 = std::env::var("PROBE_LR").ok().and_then(|v| v.parse().ok()).unwrap_or(3e-3f32);
            let warmup = 100.0f32;
            let lr = base_lr
                * if (step as f32) < warmup {
                    step as f32 / warmup
                } else {
                    0.5 * (1.0 + ((step as f32 - warmup) / (steps as f32) * std::f32::consts::PI).cos())
                }
                .max(0.05);
            let b1c = 0.9f32;
            let b2c = 0.999f32;
            let eps = 1e-8f32;
            for (i, (param, g)) in all.iter_mut().zip(grads.iter()).enumerate() {
                for (j, (p, gj)) in param.iter_mut().zip(g.iter()).enumerate() {
                    m[i][j] = b1c * m[i][j] + (1.0 - b1c) * gj;
                    v[i][j] = b2c * v[i][j] + (1.0 - b2c) * gj * gj;
                    let mh = m[i][j] / (1.0 - b1c.powi(step as i32));
                    let vh = v[i][j] / (1.0 - b2c.powi(step as i32));
                    *p -= lr * mh / (vh.sqrt() + eps);
                }
            }
        }
        if step % 100 == 0 {
            let (b, a) = bits(&model, test_encoded, positions);
            println!("step {step} ffn={ffn} {b:.4} bits {a:.2}%");
        }
    }
    let (b, a, per) = bits_vec(&model, test_encoded, positions);
    (b, a, parameters, per)
}

fn main() {
    let steps: usize = std::env::args()
        .nth(1)
        .and_then(|a| a.parse().ok())
        .unwrap_or(400);
    let train_text = std::fs::read("/downloads/arabic_train.txt").expect("arabic_train.txt");
    let test_text = std::fs::read("/downloads/arabic_test.txt").expect("arabic_test.txt");
    let alpha = alphabet(&train_text);
    let encoded = encode(&train_text, &alpha);
    let test_encoded = encode(&test_text, &alpha);
    let positions = ground(&test_text, &alpha);
    println!("PROBE|steps {steps}|d {D}|layers {LAYERS}|heads {HEADS}|context {CONTEXT}|positions {}", positions.len());
    let (b_on, a_on, p, per_on) = train(steps, true, &train_text, &encoded, &test_encoded, &positions);
    let (b_off, a_off, _, per_off) = train(steps, false, &train_text, &encoded, &test_encoded, &positions);
    // paired difference: same data, same positions, so the bar is its own standard error
    let n = per_on.len() as f64;
    let diffs: Vec<f64> = per_off.iter().zip(per_on.iter()).map(|(a, b)| a - b).collect();
    let mean = diffs.iter().sum::<f64>() / n;
    let var = diffs.iter().map(|d| (d - mean) * (d - mean)).sum::<f64>() / (n - 1.0);
    let se = (var / n).sqrt();
    println!("RESULT|ffn on {b_on:.4} bits {a_on:.2}%|ffn off {b_off:.4} bits {a_off:.2}%|difference {mean:+.4} bits|paired se {se:.4}|t {:.2}|parameters {p}",
        if se > 0.0 { mean / se } else { 0.0 });
}
