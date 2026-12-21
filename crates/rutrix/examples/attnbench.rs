//! What one causal attention layer costs at the shape the plan names: ctx=128,
//! d=128, 4 heads, one thread.
//!
//! The number this prints is the one the training plan has to live on. The estimate
//! that came before it was derived from an MLP probe; this is the operation itself,
//! naive (no flash, no blocking beyond the GEMM), which is the shape a first
//! implementation has.

use rutrix::gemm;
use std::time::Instant;

fn fill(v: &mut [f32], seed: u64) {
    let mut s = seed;
    for x in v.iter_mut() {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x = ((s >> 40) as f32 / (1u64 << 24) as f32) - 0.5;
    }
}

fn main() {
    let (ctx, d, heads) = (128usize, 128usize, 4usize);
    let hd = d / heads;
    let threads = 1usize;

    let mut x = vec![0.0f32; ctx * d];
    let mut wq = vec![0.0f32; d * d];
    let mut wk = vec![0.0f32; d * d];
    let mut wv = vec![0.0f32; d * d];
    let mut wo = vec![0.0f32; d * d];
    fill(&mut x, 1);
    fill(&mut wq, 2);
    fill(&mut wk, 3);
    fill(&mut wv, 4);
    fill(&mut wo, 5);

    let mut q = vec![0.0f32; ctx * d];
    let mut k = vec![0.0f32; ctx * d];
    let mut v = vec![0.0f32; ctx * d];
    let mut scores = vec![0.0f32; ctx * ctx];
    let mut out = vec![0.0f32; ctx * d];
    let mut proj = vec![0.0f32; ctx * d];

    let avx2 = gemm::avx2_available();
    let mm = |a: &[f32], b: &[f32], c: &mut [f32], m: usize, k: usize, n: usize| {
        if avx2 {
            gemm::sgemm_blocked_avx2(a, b, c, m, k, n, threads)
        } else {
            gemm::sgemm_blocked_scalar(a, b, c, m, k, n, threads)
        }
    };
    let mut run = || {
        // The three projections, then per head: scores = q h k^T, mask, softmax, out = p v.
        mm(&x, &wq, &mut q, ctx, d, d);
        mm(&x, &wk, &mut k, ctx, d, d);
        mm(&x, &wv, &mut v, ctx, d, d);
        for head in 0..heads {
            let base = head * hd;
            for i in 0..ctx {
                for j in 0..ctx {
                    let mut sum = 0.0f32;
                    for t in 0..hd {
                        sum += q[i * d + base + t] * k[j * d + base + t];
                    }
                    scores[i * ctx + j] = if j > i { f32::NEG_INFINITY } else { sum };
                }
                let row = &mut scores[i * ctx..(i + 1) * ctx];
                let mut max = f32::NEG_INFINITY;
                for &s in row.iter() {
                    if s > max {
                        max = s;
                    }
                }
                let mut total = 0.0f32;
                for s in row.iter_mut() {
                    *s = (*s - max).exp();
                    total += *s;
                }
                for s in row.iter_mut() {
                    *s /= total;
                }
                for t in 0..hd {
                    let mut sum = 0.0f32;
                    for j in 0..ctx {
                        sum += scores[i * ctx + j] * v[j * d + base + t];
                    }
                    out[i * d + base + t] = sum;
                }
            }
        }
        mm(&out, &wo, &mut proj, ctx, d, d);
    };

    run();
    let mut best = f64::MAX;
    for _ in 0..50 {
        let t = Instant::now();
        run();
        best = best.min(t.elapsed().as_secs_f64());
    }
    let tokens = ctx as f64;
    println!(
        "attention ctx={ctx} d={d} heads={heads} threads={threads} avx2={avx2}: {:.2} ms/sequence = {:.0} tokens/s (forward only)",
        best * 1e3,
        tokens / best
    );
    println!(
        "  a training step is about three of these (forward, backward, update): {:.0} tokens/s",
        tokens / (3.0 * best)
    );
    println!("sink {}", proj[0] + proj[ctx * d - 1]);
}
