//! Decode speed: the window path against the cached one, and what a token costs to read.
use std::time::Instant;

use rutrix::model::{generate, load, Model, Shape, D, RANK, T, V};

fn main() {
    let shape = Shape { pair: true, shift: false, state: false, ..Shape::default() };
    let path = std::env::var("CKPT").unwrap_or_else(|_| "/tmp/train_binary_attn.ckpt".to_string());
    let model = match load(&path) {
        Some(saved) => Model::restore(&saved, shape),
        None => Model::new(424242, shape),
    };
    let params = V * D + D * V + (1 + 64 + 1 + 2 * D * D) + 512 * V + 3 * V * RANK;
    println!("PARAMS|{params}|{:.2} MiB a token|measured", params as f64 * 4.0 / (1024.0 * 1024.0));
    let prompt: Vec<u8> = (0..16u8).collect();
    let _ = generate(&model, &prompt, 8, 0.8, 1);
    let _ = model.generate_cached(&prompt, 8, 0.8, 1);
    for length in [64usize, 256, 512] {
        let started = Instant::now();
        let _ = generate(&model, &prompt, length, 0.8, 1);
        let window = started.elapsed().as_secs_f64();
        let started = Instant::now();
        let _ = model.generate_cached(&prompt, length, 0.8, 1);
        let cached = started.elapsed().as_secs_f64();
        println!(
            "DECODE|{length} tokens|window {:.1} tokens/s|{:.3} ms|CACHED {:.1} tokens/s|{:.3} ms|measured",
            length as f64 / window,
            1000.0 * window / length as f64,
            length as f64 / cached,
            1000.0 * cached / length as f64
        );
    }
    // where the 0.177 ms goes: one step through the block, and one readout row
    let mut cache = rutrix::model::Cache::new(&model);
    let prompt: Vec<u8> = (0..T as u8).map(|i| i % 40).collect();
    for token in &prompt {
        model.forward_step(&mut cache, *token);
    }
    let rounds = 2000;
    let started = Instant::now();
    for _ in 0..rounds {
        let hidden = model.forward_step(&mut cache, 7);
        std::hint::black_box(hidden);
    }
    let step = started.elapsed().as_secs_f64() / rounds as f64;
    let hidden = model.forward_step(&mut cache, 7);
    let started = Instant::now();
    for _ in 0..rounds {
        let row = model.logits_position(&hidden, &prompt);
        std::hint::black_box(row);
    }
    let readout = started.elapsed().as_secs_f64() / rounds as f64;
    println!(
        "BREAKDOWN|block step {:.4} ms|readout {:.4} ms|total {:.4} ms|measured",
        1000.0 * step,
        1000.0 * readout,
        1000.0 * (step + readout)
    );
}
