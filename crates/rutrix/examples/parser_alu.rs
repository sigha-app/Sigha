//! The parser with the exact cell, and the same parser with the XOR and AND calculator in its
//! place. Same trained parser, same problems, two cells, so the swap is the only difference.
//!
//! Run: `cargo run --release --example parser_alu -- <d> <layers> <steps> <batch>`

use std::time::Instant;

use rutrix::cell::Ensemble;
use rutrix::transformer::{Config, Transformer, TransformerGrad};

const FACTORS: [(u32, bool); 4] = [(7, false), (123, false), (3, true), (11, true)];
const WIDTH: usize = 32;

fn window_of(value: u32) -> Vec<u8> {
    value.to_be_bytes().to_vec()
}

fn answer_of(a: u32, factor: u32, multiply: bool) -> u32 {
    if multiply { a * factor } else { a + factor }
}

/// The adder of `xor_alu`, one lane wide: the same circuit, one problem instead of sixty four.
fn ripple(a: u64, b: u64, carry_in: u64) -> (u64, u64) {
    let (mut sum, mut carry) = (0u64, carry_in);
    for bit in 0..WIDTH {
        let (x, y) = ((a >> bit) & 1, (b >> bit) & 1);
        let both = x ^ y;
        if both ^ carry == 1 {
            sum |= 1 << bit;
        }
        let held = x & y;
        let taken = both & carry;
        carry = (held ^ taken) ^ (held & taken);
    }
    (sum, carry)
}

/// The multiplier of `xor_alu`, one lane wide: shift, mask, add.
fn times(a: u64, b: u64) -> (u64, u64) {
    let (mut total, mut overflow) = (0u64, 0u64);
    for bit in 0..WIDTH {
        let mask = (b >> bit) & 1;
        let partial = if mask == 1 { (a << bit) & 0xffff_ffff } else { 0 };
        if mask == 1 && bit > 0 && (a >> (WIDTH - bit)) != 0 {
            overflow = 1;
        }
        let (sum, carry) = ripple(total, partial, 0);
        total = sum;
        overflow |= carry;
    }
    (total, overflow)
}

/// What the calculator answers for one problem: the byte the cell used to be asked for.
fn alu_answer(a: u32, slot: usize) -> u8 {
    let (factor, multiply) = FACTORS[slot];
    let (value, _) = if multiply {
        times(u64::from(a), u64::from(factor))
    } else {
        ripple(u64::from(a), u64::from(factor), 0)
    };
    (value & 0xff) as u8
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

fn add(sum: &mut TransformerGrad, other: &TransformerGrad) {
    for (a, b) in sum.embed.iter_mut().zip(&other.embed) { *a += *b; }
    for (a, b) in sum.norm.iter_mut().zip(&other.norm) { *a += *b; }
    for (left, right) in sum.layers.iter_mut().zip(&other.layers) {
        for (a, b) in left.norm1.iter_mut().zip(&right.norm1) { *a += *b; }
        for (a, b) in left.wq.iter_mut().zip(&right.wq) { *a += *b; }
        for (a, b) in left.wk.iter_mut().zip(&right.wk) { *a += *b; }
        for (a, b) in left.wv.iter_mut().zip(&right.wv) { *a += *b; }
        for (a, b) in left.wo.iter_mut().zip(&right.wo) { *a += *b; }
        for (a, b) in left.norm2.iter_mut().zip(&right.norm2) { *a += *b; }
        for (a, b) in left.w1.iter_mut().zip(&right.w1) { *a += *b; }
        for (a, b) in left.b1.iter_mut().zip(&right.b1) { *a += *b; }
        for (a, b) in left.w2.iter_mut().zip(&right.w2) { *a += *b; }
        for (a, b) in left.b2.iter_mut().zip(&right.b2) { *a += *b; }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let d: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(64);
    let layers: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(2);
    let steps: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(4000);
    let batch: usize = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(16);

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
    let started = Instant::now();
    for step in 1..=steps {
        let warmup = 100.0f32;
        let lr = 3e-3 * if (step as f32) < warmup { step as f32 / warmup } else { 0.5 * (1.0 + ((step as f32 - warmup) / (steps as f32) * std::f32::consts::PI).cos()) }.max(0.05);
        let mut accumulated: Option<TransformerGrad> = None;
        for _ in 0..batch {
            let a = (next() as u32) % 600;
            let slot = (next() as usize) % 4;
            let program = tokens_of(a, slot);
            let mut window: Vec<u8> = vec![0u8];
            window.extend_from_slice(&program);
            window.push(255);
            window.extend_from_slice(&program);
            let (_, grad) = model.loss_and_grad(&window, 255);
            // the answer is the only thing asked, and both cells are exact, so the weight this
            // training sees is the same either way
            let weight = {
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
    println!("TRAIN|{d}|{layers}|{steps}|{:.1}s", started.elapsed().as_secs_f64());

    // first the cell alone, the program given rather than parsed: both must be exact
    let mut cell_right = [0usize; 2];
    let mut cell_ns = [0f64; 2];
    let mut cell_asked = 0usize;
    for (slot, (factor, multiply)) in FACTORS.iter().enumerate() {
        for a in 600..900u32 {
            let wanted = (answer_of(a, *factor, *multiply) & 0xff) as u8;
            let started = Instant::now();
            let read = cells[slot].read(&window_of(a)) == wanted;
            cell_ns[0] += started.elapsed().as_secs_f64();
            let started = Instant::now();
            let computed = alu_answer(a, slot) == wanted;
            cell_ns[1] += started.elapsed().as_secs_f64();
            if read {
                cell_right[0] += 1;
            }
            if computed {
                cell_right[1] += 1;
            }
            cell_asked += 1;
        }
    }
    println!(
        "CELL|the program given, {cell_asked} unseen problems|exact cell {}|calculator {}|float {:.0} ns a problem|calculator {:.0} ns a problem",
        cell_right[0],
        cell_right[1],
        cell_ns[0] * 1e9 / cell_asked as f64,
        cell_ns[1] * 1e9 / cell_asked as f64
    );

    // the same parser, two cells, on the range it never saw
    for (name, from, to) in [("seen 0..600", 0u32, 600u32), ("unseen 600..900", 600, 900)] {
        let mut right = [0usize; 2];
        let mut asked = 0usize;
        let mut parse_time = 0f64;
        let mut cell_time = [0f64; 2];
        for slot in 0..4usize {
            for a in from..to {
                let program = tokens_of(a, slot);
                let mut window: Vec<u8> = vec![0u8];
                window.extend_from_slice(&program);
                window.push(255);
                let mut named: Vec<u8> = Vec::new();
                let started = Instant::now();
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
                parse_time += started.elapsed().as_secs_f64();
                let read = ((u32::from(named[0]) << 8) | u32::from(named[1])) % 600;
                let op = usize::from(named[3]) % 4;
                let wanted = answer_byte(a, slot);
                let started = Instant::now();
                if cells[op].read(&window_of(read)) == wanted {
                    right[0] += 1;
                }
                cell_time[0] += started.elapsed().as_secs_f64();
                let started = Instant::now();
                if alu_answer(read, op) == wanted {
                    right[1] += 1;
                }
                cell_time[1] += started.elapsed().as_secs_f64();
                asked += 1;
            }
        }
        println!(
            "RESULT|{name}|{asked} asked|exact cell {}|calculator {}|parse {:.1} us a problem|cell float {:.0} ns a problem|cell calculator {:.0} ns a problem|parse share {:.2}% float, {:.2}% calculator|total {:.0} ns a problem float, {:.0} ns calculator",
            right[0],
            right[1],
            parse_time * 1e6 / asked as f64,
            cell_time[0] * 1e9 / asked as f64,
            cell_time[1] * 1e9 / asked as f64,
            100.0 * parse_time / (parse_time + cell_time[0]),
            100.0 * parse_time / (parse_time + cell_time[1]),
            (parse_time + cell_time[0]) * 1e9 / asked as f64,
            (parse_time + cell_time[1]) * 1e9 / asked as f64,
        );
    }
}
