//! The transformer as a parser, the cell as the evaluator, and the answer as the only thing asked.

use rutrix::cell::Ensemble;
use rutrix::transformer::{Config, Transformer, TransformerGrad};

const FACTORS: [(u32, bool); 4] = [(7, false), (123, false), (3, true), (11, true)];

fn window_of(value: u32) -> Vec<u8> {
    value.to_be_bytes().to_vec()
}

fn answer_of(a: u32, factor: u32, multiply: bool) -> u32 {
    if multiply { a * factor } else { a + factor }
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
    let mode = args.get(1).cloned().unwrap_or_else(|| "parse".into());
    let d: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(64);
    let layers: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(2);
    let steps: usize = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(4000);
    let batch: usize = args.get(5).and_then(|a| a.parse().ok()).unwrap_or(16);

    // the cell, exactly as the 1200/1200 measurement built it
    let mut cells: Vec<Ensemble> = Vec::new();
    for (factor, multiply) in FACTORS {
        let mut model = Ensemble::new(4, 16384);
        for a in 0..600u32 {
            model.learn(&window_of(a), (answer_of(a, factor, multiply) & 0xff) as u8);
        }
        // the learning is done, so the cells sort into the plan the reads run on
        model.seal();
        cells.push(model);
    }
    let mut cell_right = 0usize;
    let mut cell_asked = 0usize;
    for (slot, (factor, multiply)) in FACTORS.iter().enumerate() {
        for a in 600..900u32 {
            if cells[slot].read(&window_of(a)) == (answer_of(a, *factor, *multiply) & 0xff) as u8 {
                cell_right += 1;
            }
            cell_asked += 1;
        }
    }
    println!("the cell alone on unseen inputs: {cell_right}/{cell_asked} exact");

    // one problem: four program tokens, and the answer after them
    let tokens_of = |a: u32, slot: usize| -> Vec<u8> {
        let (factor, _) = FACTORS[slot];
        vec![(a >> 8) as u8, (a & 0xff) as u8, factor as u8, slot as u8]
    };
    let answer_byte = |a: u32, slot: usize| -> u8 {
        let (factor, multiply) = FACTORS[slot];
        (answer_of(a, factor, multiply) & 0xff) as u8
    };

    let context = 10usize;
    let mut model = Transformer::new(Config { d, layers, heads: 4, context, vocab: 256 }, 12345);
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
            let a = (next() as u32) % 600;
            let slot = (next() as usize) % 4;
            let program = tokens_of(a, slot);
            // the problem, then the program written out after it
            let mut window: Vec<u8> = vec![0u8];
            window.extend_from_slice(&program);
            window.push(255);
            let last = if mode == "direct" {
                answer_byte(a, slot)
            } else {
                window.extend_from_slice(&program);
                255
            };
            let (_, grad) = model.loss_and_grad(&window, last);
            // the answer is the only thing asked, and the cell is hard, so the answer's verdict
            // is passed straight through to the program tokens
            let weight = if mode == "through" {
                let logits = model.logits(&window);
                let mut named: Vec<u8> = Vec::new();
                for position in 1..5 {
                    let row = &logits[position * 256..][..256];
                    let mut best = 0usize;
                    for byte in 1..256 {
                        if row[byte] > row[best] {
                            best = byte;
                        }
                    }
                    named.push(best as u8);
                }
                let read = ((u32::from(named[0]) << 8) | u32::from(named[1])) % 600;
                let correct = cells[usize::from(named[3]) % 4].read(&window_of(read)) == answer_byte(a, slot);
                if correct { 3.0 } else { 0.25 }
            } else {
                1.0
            };
            match &mut accumulated {
                None => {
                    let mut grad = grad;
                    scale(&mut grad, weight / batch as f32);
                    accumulated = Some(grad);
                }
                Some(sum) => {
                    let mut grad = grad;
                    scale(&mut grad, weight / batch as f32);
                    add(sum, &grad);
                }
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
    let _trained = started.elapsed().as_secs_f64();

    // the program field by field, on the range it trained on and on the range it did not
    for (name, from, to) in [("seen 0..600", 0u32, 600u32), ("unseen 600..900", 600, 900)] {
        let mut field_right = [0usize; 4];
        let mut field_seen = [0usize; 4];
        let mut right = 0usize;
        let mut asked = 0usize;
        let mut program_right = 0usize;
        let mut op_guess = [0usize; 4];
        for slot in 0..4usize {
            for a in from..to {
                let program = tokens_of(a, slot);
                let mut window: Vec<u8> = vec![0u8];
                window.extend_from_slice(&program);
                window.push(255);
                let mut named: Vec<u8> = Vec::new();
                for _ in 0..4 {
                    let logits = model.logits(&window);
                    let row = &logits[logits.len() - 256..];
                    let mut best = 0usize;
                    for byte in 1..256 {
                        if row[byte] > row[best] {
                            best = byte;
                        }
                    }
                    named.push(best as u8);
                    window.push(best as u8);
                }
                for field in 0..4 {
                    if named[field] == program[field] {
                        field_right[field] += 1;
                    }
                    field_seen[field] += 1;
                }
                op_guess[usize::from(named[3]) % 4] += 1;
                if named == program {
                    program_right += 1;
                }
                let verdict = if mode == "direct" {
                    named[3] == answer_byte(a, slot)
                } else {
                    let read = ((u32::from(named[0]) << 8) | u32::from(named[1])) % 600;
                    cells[usize::from(named[3]) % 4].read(&window_of(read)) == answer_byte(a, slot)
                };
                if verdict {
                    right += 1;
                }
                asked += 1;
            }
        }
        println!("RESULT|{mode}|{d}|{layers}|{steps}|{name}|end to end {right}/{asked} = {:.2}%|program {program_right}/{asked} = {:.2}%|a_hi {:.1}%|a_lo {:.1}%|factor {:.1}%|op {:.1}%|op guessed {op_guess:?}",
            100.0 * right as f64 / asked as f64,
            100.0 * program_right as f64 / asked as f64,
            100.0 * field_right[0] as f64 / field_seen[0] as f64,
            100.0 * field_right[1] as f64 / field_seen[1] as f64,
            100.0 * field_right[2] as f64 / field_seen[2] as f64,
            100.0 * field_right[3] as f64 / field_seen[3] as f64);
    }
}

fn scale(grad: &mut TransformerGrad, factor: f32) {
    for value in grad.embed.iter_mut() { *value *= factor; }
    for value in grad.norm.iter_mut() { *value *= factor; }
    for layer in grad.layers.iter_mut() {
        for value in layer.norm1.iter_mut() { *value *= factor; }
        for value in layer.wq.iter_mut() { *value *= factor; }
        for value in layer.wk.iter_mut() { *value *= factor; }
        for value in layer.wv.iter_mut() { *value *= factor; }
        for value in layer.wo.iter_mut() { *value *= factor; }
        for value in layer.norm2.iter_mut() { *value *= factor; }
        for value in layer.w1.iter_mut() { *value *= factor; }
        for value in layer.b1.iter_mut() { *value *= factor; }
        for value in layer.w2.iter_mut() { *value *= factor; }
        for value in layer.b2.iter_mut() { *value *= factor; }
    }
}

fn add(sum: &mut TransformerGrad, grad: &TransformerGrad) {
    for (a, b) in sum.embed.iter_mut().zip(grad.embed.iter()) { *a += *b; }
    for (a, b) in sum.norm.iter_mut().zip(grad.norm.iter()) { *a += *b; }
    for (la, lb) in sum.layers.iter_mut().zip(grad.layers.iter()) {
        for (a, b) in la.norm1.iter_mut().zip(lb.norm1.iter()) { *a += *b; }
        for (a, b) in la.wq.iter_mut().zip(lb.wq.iter()) { *a += *b; }
        for (a, b) in la.wk.iter_mut().zip(lb.wk.iter()) { *a += *b; }
        for (a, b) in la.wv.iter_mut().zip(lb.wv.iter()) { *a += *b; }
        for (a, b) in la.wo.iter_mut().zip(lb.wo.iter()) { *a += *b; }
        for (a, b) in la.norm2.iter_mut().zip(lb.norm2.iter()) { *a += *b; }
        for (a, b) in la.w1.iter_mut().zip(lb.w1.iter()) { *a += *b; }
        for (a, b) in la.b1.iter_mut().zip(lb.b1.iter()) { *a += *b; }
        for (a, b) in la.w2.iter_mut().zip(lb.w2.iter()) { *a += *b; }
        for (a, b) in la.b2.iter_mut().zip(lb.b2.iter()) { *a += *b; }
    }
}
