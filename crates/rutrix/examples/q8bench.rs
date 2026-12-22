//! Q8 dot kernel variants on the 0.5B model's shapes: the shipped kernel, v2 (deferred
//! horizontal reduction, in the tree), v3 (v2 plus an i16 activation built once per
//! matvec). Reports GB/s of weight bytes read, one thread.
use rutrix::quant::{q8_dot_xq8, q8_dot_xq8_v2, Q8Block, Q8_BLOCK, Q8_BLOCK_BYTES};
use rutrix::q4;
use std::time::Instant;

fn make(rows: usize, cols: usize) -> Vec<Q8Block> {
    let bpr = cols / Q8_BLOCK;
    let mut v = Vec::with_capacity(rows * bpr);
    let mut s: u32 = 12345;
    for _ in 0..rows * bpr {
        let mut qs = [0i8; Q8_BLOCK];
        for j in 0..Q8_BLOCK {
            s = s.wrapping_mul(1664525).wrapping_add(1013904223);
            qs[j] = ((s >> 24) as i32 - 128) as i8;
        }
        v.push(Q8Block { scale: 0x2E66, qs });
    }
    v
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_v3(blocks: &[Q8Block], x16: &[i16], xsc: &[f32]) -> f32 {
    use std::arch::x86_64::*;
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    let nb = blocks.len();
    let mut bi = 0;
    while bi + 2 <= nb {
        let b0 = &blocks[bi];
        let b1 = &blocks[bi + 1];
        let w0 = _mm256_loadu_si256(b0.qs.as_ptr() as *const __m256i);
        let w1 = _mm256_loadu_si256(b1.qs.as_ptr() as *const __m256i);
        let x0 = _mm256_loadu_si256(x16.as_ptr().add(bi * 32) as *const __m256i);
        let x0h = _mm256_loadu_si256(x16.as_ptr().add(bi * 32 + 16) as *const __m256i);
        let x1 = _mm256_loadu_si256(x16.as_ptr().add((bi + 1) * 32) as *const __m256i);
        let x1h = _mm256_loadu_si256(x16.as_ptr().add((bi + 1) * 32 + 16) as *const __m256i);
        let s0 = _mm256_add_epi32(
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w0)), x0),
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w0, 1)), x0h),
        );
        let s1 = _mm256_add_epi32(
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w1)), x1),
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w1, 1)), x1h),
        );
        acc0 = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s0), _mm256_set1_ps(rutrix::f16::hw(b0.scale) * xsc[bi]), acc0);
        acc1 = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s1), _mm256_set1_ps(rutrix::f16::hw(b1.scale) * xsc[bi + 1]), acc1);
        bi += 2;
    }
    if bi < nb {
        let b0 = &blocks[bi];
        let w0 = _mm256_loadu_si256(b0.qs.as_ptr() as *const __m256i);
        let x0 = _mm256_loadu_si256(x16.as_ptr().add(bi * 32) as *const __m256i);
        let x0h = _mm256_loadu_si256(x16.as_ptr().add(bi * 32 + 16) as *const __m256i);
        let s0 = _mm256_add_epi32(
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w0)), x0),
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w0, 1)), x0h),
        );
        acc0 = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s0), _mm256_set1_ps(rutrix::f16::hw(b0.scale) * xsc[bi]), acc0);
    }
    let mut t = [0.0f32; 8];
    _mm256_storeu_ps(t.as_mut_ptr(), _mm256_add_ps(acc0, acc1));
    t.iter().sum()
}

fn run(name: &str, rows: usize, cols: usize) {
    let blocks = make(rows, cols);
    let bpr = cols / Q8_BLOCK;
    let x: Vec<f32> = (0..cols).map(|i| ((i as f32) * 0.01).sin()).collect();
    let xq = q4::quantize_x(&x);
    let x16: Vec<i16> = xq.qs.iter().map(|&v| v as i16).collect();
    let bytes = (rows * bpr * Q8_BLOCK_BYTES) as f64;

    let mut worst = 0.0f32;
    for r in 0..8 {
        let row = &blocks[r * bpr..(r + 1) * bpr];
        let a = q8_dot_xq8(row, &xq);
        let b = unsafe { q8_dot_xq8_v2(row, &xq) };
        let c = unsafe { dot_v3(row, &x16, &xq.scales) };
        worst = worst.max((a - b).abs()).max((a - c).abs());
    }
    let mut out = vec![0.0f32; rows];
    let mut best_v3 = f64::MAX;
    let mut best_v2 = f64::MAX;
    let mut best_v1 = f64::MAX;
    let mut dot0 = 0.0f32;
    for _ in 0..3 {
        let t = Instant::now();
        for r in 0..rows {
            out[r] = unsafe { dot_v3(&blocks[r * bpr..(r + 1) * bpr], &x16, &xq.scales) };
        }
        best_v3 = best_v3.min(t.elapsed().as_secs_f64());
        dot0 = out[0];
    }
    for _ in 0..3 {
        let t = Instant::now();
        for r in 0..rows {
            out[r] = unsafe { q8_dot_xq8_v2(&blocks[r * bpr..(r + 1) * bpr], &xq) };
        }
        best_v2 = best_v2.min(t.elapsed().as_secs_f64());
    }
    for _ in 0..3 {
        let t = Instant::now();
        for r in 0..rows {
            out[r] = q8_dot_xq8(&blocks[r * bpr..(r + 1) * bpr], &xq);
        }
        best_v1 = best_v1.min(t.elapsed().as_secs_f64());
    }
    println!(
        "{name:<9} {rows:>6}x{cols:<5} shipped {:>6.2}ms {:>5.1} GB/s | v2 {:>6.2}ms {:>5.1} GB/s | v3 {:>6.2}ms {:>5.1} GB/s | v3/v2 {:.2}x | |d| {:.1e} dot0 {:.3}",
        best_v1 * 1e3, bytes / best_v1 / 1e9,
        best_v2 * 1e3, bytes / best_v2 / 1e9,
        best_v3 * 1e3, bytes / best_v3 / 1e9,
        best_v2 / best_v3, worst, dot0
    );
}

fn main() {
    if !rutrix::gemm::avx2_available() {
        println!("no avx2");
        return;
    }
    println!("Q8 dot kernels, 1 thread, best of 3 passes over the whole matrix");
    run("head", 151936, 896);
    run("mlp-up", 4864, 896);
    run("mlp-down", 896, 4864);
    run("qkv", 1792, 896);
}
