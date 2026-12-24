//! What this machine does on one core and on all of them, and what the model costs.

use rutrix::transformer::{Config, Transformer};

/// A block of a matrix product: `out = a b`, rows `from..to` only.
fn rows(a: &[f32], b: &[f32], n: usize, from: usize, to: usize, out: &mut [f32]) {
    for row in from..to {
        for col in 0..n {
            let mut sum = 0f32;
            for k in 0..n {
                sum += a[row * n + k] * b[k * n + col];
            }
            out[row * n + col] = sum;
        }
    }
}

fn main() {
    let n = 384usize;
    let flops = 2.0 * (n as f64).powi(3);
    let mut a = vec![0f32; n * n];
    let mut b = vec![0f32; n * n];
    let mut out = vec![0f32; n * n];
    for (at, value) in a.iter_mut().enumerate() {
        *value = ((at * 17 % 31) as f32 - 15.0) * 0.01;
    }
    for (at, value) in b.iter_mut().enumerate() {
        *value = ((at * 13 % 29) as f32 - 14.0) * 0.01;
    }

    let mut one = f64::INFINITY;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        rows(&a, &b, n, 0, n, &mut out);
        one = one.min(started.elapsed().as_secs_f64());
    }
    println!("one core: {:.2} GFLOP/s  ({n}x{n} times {n}x{n} in {:.1} ms)", flops / one / 1e9, one * 1e3);

    let threads = std::thread::available_parallelism().map(|v| v.get()).unwrap_or(1);
    if threads > 1 {
        let mut many = f64::INFINITY;
        for _ in 0..3 {
            let started = std::time::Instant::now();
            let chunk = n.div_ceil(threads);
            std::thread::scope(|scope| {
                for (index, piece) in out.chunks_mut(chunk * n).enumerate() {
                    let from = index * chunk;
                    let to = (from + chunk).min(n);
                    let a = &a;
                    let b = &b;
                    scope.spawn(move || rows(a, b, n, from, to, piece));
                }
            });
            many = many.min(started.elapsed().as_secs_f64());
        }
        println!("{threads} threads: {:.2} GFLOP/s  ({:.2}x one core)", flops / many / 1e9, one / many);
    } else {
        println!("this machine reports one core, so no multi-core number is given");
    }

    // what the model itself costs, counted rather than guessed at from the clock
    for (d, context, layers, heads) in [(64usize, 32usize, 2usize, 4usize), (64, 128, 2, 4)] {
        let model = Transformer::new(Config { d, layers, heads, context, vocab: 256 }, 12345);
        let window: Vec<u8> = (0..context).map(|i| (i * 37 % 256) as u8).collect();
        let head_dim = d / heads;
        let per_layer = 3.0 * (d * d) as f64 * 2.0 * context as f64
            + 2.0 * (heads * context * context * head_dim) as f64 * 2.0
            + 2.0 * (d * d) as f64 * 2.0 * context as f64
            + 2.0 * (context * d * 4 * d) as f64 * 2.0;
        let arithmetic = per_layer * layers as f64 + 2.0 * (context * 256 * d) as f64;
        let mut forward = f64::INFINITY;
        let mut step = f64::INFINITY;
        for _ in 0..5 {
            let started = std::time::Instant::now();
            for _ in 0..50 {
                let _ = model.logits(&window);
            }
            forward = forward.min(started.elapsed().as_secs_f64() / 50.0);
            let started = std::time::Instant::now();
            for _ in 0..10 {
                let _ = model.loss_and_grad(&window, 7);
            }
            step = step.min(started.elapsed().as_secs_f64() / 10.0);
        }
        println!("d {d}, context {context}: a forward {:.3} ms = {:.2} GFLOP/s, a training step {:.3} ms = {:.2} GFLOP/s (about three times the forward's arithmetic)",
            forward * 1e3, arithmetic / forward / 1e9, step * 1e3, 3.0 * arithmetic / step / 1e9);
    }
}
