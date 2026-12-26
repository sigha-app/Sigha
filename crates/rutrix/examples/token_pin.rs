//! The bytes the model writes and what a token costs, printed so a change to the hot loop can
//! be compared to them: the bytes must match, and the rate must not fall.

use std::time::Instant;

use rutrix::model::{generate, Model, Shape};

fn main() {
    let shape = Shape { pair: true, shift: false, state: false, ..Shape::default() };
    let mut model = Model::new(424242, shape);
    model.add_block(11);
    model.add_block(12);
    let prompt: Vec<u8> = (0..16u8).collect();
    for (length, temperature, seed) in [(64usize, 0.8f32, 1u64), (64, 0.0, 7), (128, 1.3, 99)] {
        let out = generate(&model, &prompt, length, temperature, seed);
        let hex: Vec<String> = out.iter().map(|b| format!("{b:02x}")).collect();
        println!("BYTES|{}", hex.join(""));
    }
    let mut best = f64::INFINITY;
    for _ in 0..5 {
        let started = Instant::now();
        let out = model.generate_cached(&prompt, 512, 0.8, 1);
        std::hint::black_box(&out);
        best = best.min(started.elapsed().as_secs_f64() / 512.0);
    }
    println!("RATE|{:.1} tokens/s|{:.4} ms a token", 1.0 / best, best * 1e3);
}
