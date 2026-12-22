//! Where the Q5_0 decode dot's time goes: the shipped kernel, the same kernel with the
//! fifth-bit plane hoisted out (no unpack), and a loads-only pass over the same bytes.
//! One thread, best of 3, GB/s of weight bytes read.
use rutrix::kquant::{q5_dot_xq8, Q5Block, Q5_BLOCK, Q5_BLOCK_BYTES};
use rutrix::q4;
use std::time::Instant;

fn make(n: usize) -> Vec<Q5Block> {
    let mut s: u32 = 7;
    (0..n)
        .map(|_| {
            let mut qh = [0u8; 4];
            let mut qs = [0u8; 16];
            for b in qh.iter_mut() {
                s = s.wrapping_mul(1664525).wrapping_add(1013904223);
                *b = (s >> 24) as u8;
            }
            for b in qs.iter_mut() {
                s = s.wrapping_mul(1664525).wrapping_add(1013904223);
                *b = (s >> 24) as u8;
            }
            Q5Block { d: 0x2E66, qh, qs }
        })
        .collect()
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_no_plane(blocks: &[Q5Block], xq: &q4::XQ8, plane: &[u8; 32]) -> f32 {
    use std::arch::x86_64::*;
    let ones16 = _mm256_set1_epi16(1);
    let nib = _mm_set1_epi8(0x0F);
    let plane_v = _mm256_loadu_si256(plane.as_ptr() as *const __m256i);
    let xh_lo = _mm256_castsi256_si128(plane_v);
    let xh_hi = _mm256_extracti128_si256(plane_v, 1);
    let mut acc = _mm256_setzero_ps();
    let mut corr = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let d = blk.scale_f32() * xq.scales[bi];
        let qs = _mm_loadu_si128(blk.qs.as_ptr() as *const __m128i);
        let lo = _mm_or_si128(_mm_and_si128(qs, nib), xh_lo);
        let hi = _mm_or_si128(_mm_and_si128(_mm_srli_epi16(qs, 4), nib), xh_hi);
        let q = _mm256_set_m128i(hi, lo);
        let x = _mm256_loadu_si256(xq.qs.as_ptr().add(bi * Q5_BLOCK) as *const __m256i);
        let s = _mm256_madd_epi16(_mm256_maddubs_epi16(q, x), ones16);
        acc = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s), _mm256_set1_ps(d), acc);
        corr -= d * 16.0 * (-xq.corr[bi] / 8.0);
    }
    let mut t = [0.0f32; 8];
    _mm256_storeu_ps(t.as_mut_ptr(), acc);
    t.iter().sum::<f32>() + corr
}

#[target_feature(enable = "avx2")]
unsafe fn loads_only(blocks: &[Q5Block]) -> u32 {
    use std::arch::x86_64::*;
    let mut acc = _mm256_setzero_si256();
    for blk in blocks {
        let qs = _mm_loadu_si128(blk.qs.as_ptr() as *const __m128i);
        let qh = _mm_loadu_si128(blk.qh.as_ptr() as *const __m128i);
        acc = _mm256_add_epi32(acc, _mm256_add_epi32(_mm256_cvtepu8_epi32(qs), _mm256_cvtepu8_epi32(qh)));
    }
    let mut t = [0u32; 8];
    _mm256_storeu_si256(t.as_mut_ptr() as *mut __m256i, acc);
    t.iter().sum()
}

fn main() {
    if !rutrix::gemm::avx2_available() {
        println!("no avx2");
        return;
    }
    // 16 copies of the ffn shape: 48 MB of weights, so the pass is out of the 32 MiB L3
    // and reads DRAM the way a decode step does.
    let rows = 4864usize * 16;
    let cols = 896usize;
    let bpr = cols / Q5_BLOCK;
    let blocks = make(rows * bpr);
    let bytes = (blocks.len() * Q5_BLOCK_BYTES) as f64;
    let x: Vec<f32> = (0..cols).map(|i| ((i as f32) * 0.017).sin()).collect();
    let xq = q4::quantize_x(&x);
    let plane = [0u8; 32];
    println!(
        "Q5_0 dot, {rows}x{cols}, {:.2} MB of weights, one thread, best of 3 passes",
        bytes / 1e6
    );

    let mut best = f64::MAX;
    let mut sink = 0.0f32;
    for _ in 0..3 {
        let t = Instant::now();
        for r in 0..rows {
            sink += q5_dot_xq8(&blocks[r * bpr..(r + 1) * bpr], &xq);
        }
        best = best.min(t.elapsed().as_secs_f64());
    }
    println!("  shipped kernel   {:>7.2} ms  {:>6.2} GB/s", best * 1e3, bytes / best / 1e9);

    let mut best2 = f64::MAX;
    for _ in 0..3 {
        let t = Instant::now();
        for r in 0..rows {
            sink += unsafe { dot_no_plane(&blocks[r * bpr..(r + 1) * bpr], &xq, &plane) };
        }
        best2 = best2.min(t.elapsed().as_secs_f64());
    }
    println!("  no unpack        {:>7.2} ms  {:>6.2} GB/s", best2 * 1e3, bytes / best2 / 1e9);

    let mut best3 = f64::MAX;
    let mut isink = 0u32;
    for _ in 0..3 {
        let t = Instant::now();
        for r in 0..rows {
            isink = isink.wrapping_add(unsafe { loads_only(&blocks[r * bpr..(r + 1) * bpr]) });
        }
        best3 = best3.min(t.elapsed().as_secs_f64());
    }
    println!("  loads only       {:>7.2} ms  {:>6.2} GB/s", best3 * 1e3, bytes / best3 / 1e9);

    println!("  (sinks {sink:.3} {isink})");
}
