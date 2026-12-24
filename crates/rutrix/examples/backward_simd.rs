//! Where the backward's time goes, and what the strided pattern costs.

use rutrix::transformer::{Config, Transformer};

fn best<F: FnMut()>(mut body: F, reps: usize) -> f64 {
    let mut fastest = f64::INFINITY;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        for _ in 0..reps {
            body();
        }
        fastest = fastest.min(started.elapsed().as_secs_f64() / reps as f64);
    }
    fastest
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let d: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(64);
    let context: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(32);
    let model = Transformer::new(Config { d, layers: 2, heads: 4, context, vocab: 256 }, 12345);
    let window: Vec<u8> = (0..context).map(|i| (i * 37 % 256) as u8).collect();

    let forward = best(|| {
        let _ = model.logits(&window);
    }, 200);
    let step = best(|| {
        let _ = model.loss_and_grad(&window, 7);
    }, 20);
    let backward = step - forward;
    println!("# d {d}, context {context}: forward {:.3} ms, backward {:.3} ms, step {:.3} ms, the backward is {:.0}% of a step and {:.2}x the forward",
        forward * 1e3, backward * 1e3, step * 1e3, 100.0 * backward / step, backward / forward);

    // the embedding gradient: a column of the table, one row of the table, and the same work on a
    // transposed copy, which is what a layout change would buy
    let vocab = 256usize;
    let grad = vec![0f32; vocab * d];
    let dlogits: Vec<f32> = (0..vocab).map(|i| ((i * 13 % 29) as f32 - 14.0) * 0.01).collect();
    let normed: Vec<f32> = (0..d).map(|i| ((i * 7 % 11) as f32 - 5.0) * 0.1).collect();
    let reps = 2000;

    let mut out = vec![0f32; vocab * d];
    let strided = best(|| {
        // what the code does now: for each row of the activation, walk the whole table down a
        // column, which is a stride of d between the words it touches
        for row in 0..d {
            let mut sum = 0f32;
            for byte in 0..vocab {
                let g = dlogits[byte];
                sum += g * model.embed[byte * d + row];
                out[byte * d + row] += g * normed[row];
            }
            std::hint::black_box(sum);
        }
    }, reps);

    // the same work with the table transposed, so a row of the activation walks contiguous words
    let mut transposed = vec![0f32; vocab * d];
    for byte in 0..vocab {
        for row in 0..d {
            transposed[row * vocab + byte] = model.embed[byte * d + row];
        }
    }
    let transposed_time = best(|| {
        for row in 0..d {
            let mut sum = 0f32;
            let base = row * vocab;
            for byte in 0..vocab {
                sum += dlogits[byte] * transposed[base + byte];
            }
            std::hint::black_box(sum);
        }
    }, reps);

    println!("RESULT|the embedding gradient strided {:.1} us|transposed {:.1} us|{:.2}x|of a {:.3} ms step",
        strided * 1e6, transposed_time * 1e6, strided / transposed_time, step * 1e3);
    let _ = &mut out;
    let _ = &grad;
}
