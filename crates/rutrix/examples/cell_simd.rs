//! One small independent calculator a cell, eight cells a lane, and what the normalisation costs.

use rutrix::transformer::{Config, Transformer};

const CELLS: usize = 256;

fn scalar_cells(weights: &[f32], x: &[f32], d: usize, out: &mut [f32]) {
    for row in 0..CELLS {
        let mut sum = 0f32;
        for col in 0..d {
            sum += weights[row * d + col] * x[col];
        }
        out[row] = sum;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma")]
unsafe fn lanes_cells(weights: &[f32], x: &[f32], d: usize, out: &mut [f32]) {
    use std::arch::x86_64::{_mm256_fmadd_ps, _mm256_loadu_ps, _mm256_set1_ps, _mm256_setzero_ps, _mm256_storeu_ps};
    let mut row = 0usize;
    while row + 8 <= CELLS {
        let mut acc = _mm256_setzero_ps();
        for col in 0..d {
            // SAFETY: every cell of this block is inside CELLS, and col is inside d, which the
            // caller guarantees is the stride of `weights`.
            let w = unsafe { _mm256_loadu_ps(weights.as_ptr().add(row * d + col)) };
            let xv = _mm256_set1_ps(*unsafe { x.get_unchecked(col) });
            acc = _mm256_fmadd_ps(w, xv, acc);
        }
        // SAFETY: the block of eight lands inside `out`, which holds CELLS.
        unsafe { _mm256_storeu_ps(out.as_mut_ptr().add(row), acc) };
        row += 8;
    }
    for row in row..CELLS {
        let mut sum = 0f32;
        for col in 0..d {
            sum += weights[row * d + col] * x[col];
        }
        out[row] = sum;
    }
}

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
    let x: Vec<f32> = (0..d).map(|i| ((i * 17 % 23) as f32 - 11.0) * 0.1).collect();

    // the whole forward, and one training step
    let forward = best(|| {
        let _ = model.logits(&window);
    }, 200);
    let step = best(|| {
        let _ = model.loss_and_grad(&window, 7);
    }, 20);
    println!("# d {d}, context {context}: a forward {:.3} ms, a training step {:.3} ms", forward * 1e3, step * 1e3);

    let mut out = vec![0f32; CELLS];
    let mut scratch = vec![0f32; CELLS];
    let scalar = best(|| {
        scalar_cells(&model.embed, &x, d, &mut out);
    }, 2000);
    // The eight-lane path is AVX2 and FMA, which exist on x86_64 and nowhere else: off that
    // architecture the function is not compiled at all, so the measurement is absent rather
    // than a number nothing measured. A machine that has the architecture and not the two
    // features is the same case, and this is the check the note below used to claim without one.
    #[cfg(target_arch = "x86_64")]
    let lanes = (std::arch::is_x86_feature_detected!("avx2")
        && std::arch::is_x86_feature_detected!("fma"))
        .then(|| {
            best(|| {
                // SAFETY: the two features the function needs were checked on the line above,
                // and the buffers are CELLS long.
                unsafe { lanes_cells(&model.embed, &x, d, &mut out) };
            }, 2000)
        });
    #[cfg(not(target_arch = "x86_64"))]
    let lanes: Option<f64> = None;
    let exponential = best(|| {
        for row in 0..CELLS {
            scratch[row] = out[row].exp();
        }
    }, 2000);
    let reduce = best(|| {
        let mut total = 0f32;
        for value in scratch.iter().take(CELLS) {
            total += value;
        }
        std::hint::black_box(total);
    }, 2000);
    let divide = best(|| {
        let total: f32 = scratch.iter().sum::<f32>() + 1e-6;
        for value in scratch.iter_mut().take(CELLS) {
            *value /= total;
        }
    }, 2000);

    match lanes {
        Some(lanes) => {
            let without = lanes + exponential;
            let with = lanes + exponential + reduce + divide;
            let serial = (reduce + divide) / with;
            println!("RESULT|d {d}|cells {CELLS}|scalar cells {:.1} us|eight lanes a cell {:.1} us|speedup {:.2}x|exp {:.1} us|reduce {:.1} us|divide {:.1} us",
                scalar * 1e6, lanes * 1e6, scalar / lanes, exponential * 1e6, reduce * 1e6, divide * 1e6);
            println!("RESULT|without normalisation {:.1} us|with {:.1} us|the normalisation is {:.2}% of the work|a forward is {:.3} ms and the output layer is {:.2}% of it",
                without * 1e6, with * 1e6, 100.0 * serial,
                forward * 1e3,
                100.0 * with / forward);
        }
        None => {
            // Both lines above are the lane's: without it there is no baseline to put the
            // normalisation against, so what was measured is printed and the rest is not.
            println!("RESULT|d {d}|cells {CELLS}|scalar cells {:.1} us|no eight-lane path: AVX2 and FMA exist on x86_64 only|exp {:.1} us|reduce {:.1} us|divide {:.1} us",
                scalar * 1e6, exponential * 1e6, reduce * 1e6, divide * 1e6);
        }
    }
}
