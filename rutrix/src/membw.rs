//! Memory bandwidth ceilings: streaming read and memcpy over buffers far larger than L3.
//! Used to judge how close the Q4 matvec is to what the RAM can deliver.

use crate::pool::Pool;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

/// Fill with a cheap pattern so every page is touched (and mapped) before timing.
pub fn make_buf(words: usize) -> Vec<u64> {
    (0..words as u64).map(|i| i.wrapping_mul(0x9E3779B97F4A7C15)).collect()
}

#[target_feature(enable = "avx2")]
unsafe fn sum_chunk_avx2(c: &[u64]) -> u64 {
    use std::arch::x86_64::*;
    let mut a0 = _mm256_setzero_si256();
    let mut a1 = _mm256_setzero_si256();
    let mut a2 = _mm256_setzero_si256();
    let mut a3 = _mm256_setzero_si256();
    let mut it = c.chunks_exact(16); // 16 u64 = 128 bytes per iteration
    for ch in &mut it {
        let p = ch.as_ptr() as *const __m256i;
        a0 = _mm256_add_epi64(a0, _mm256_loadu_si256(p));
        a1 = _mm256_add_epi64(a1, _mm256_loadu_si256(p.add(1)));
        a2 = _mm256_add_epi64(a2, _mm256_loadu_si256(p.add(2)));
        a3 = _mm256_add_epi64(a3, _mm256_loadu_si256(p.add(3)));
    }
    let s = _mm256_add_epi64(_mm256_add_epi64(a0, a1), _mm256_add_epi64(a2, a3));
    let mut lanes = [0u64; 4];
    _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, s);
    let mut t = lanes.iter().fold(0u64, |x, y| x.wrapping_add(*y));
    for v in it.remainder() {
        t = t.wrapping_add(*v);
    }
    t
}

fn sum_chunk(c: &[u64]) -> u64 {
    if crate::gemm::avx2_available() {
        // SAFETY: avx2 checked at runtime.
        return unsafe { sum_chunk_avx2(c) };
    }
    sum_chunk_scalar(c)
}

fn sum_chunk_scalar(c: &[u64]) -> u64 {
    // 8 independent accumulators so the loop vectorizes and does not wait on one add chain.
    let mut a = [0u64; 8];
    let mut it = c.chunks_exact(8);
    for ch in &mut it {
        for k in 0..8 {
            a[k] = a[k].wrapping_add(ch[k]);
        }
    }
    let mut s = a.iter().fold(0u64, |x, y| x.wrapping_add(*y));
    for v in it.remainder() {
        s = s.wrapping_add(*v);
    }
    s
}

/// Sum of all words using the pool's threads (each reads its own contiguous slice).
pub fn read_sum(pool: &Pool, buf: &[u64]) -> u64 {
    let n = pool.threads();
    let per = (buf.len() + n - 1) / n;
    let total = AtomicU64::new(0);
    pool.run(&|i: usize| {
        let lo = (i * per).min(buf.len());
        let hi = ((i + 1) * per).min(buf.len());
        total.fetch_add(sum_chunk(&buf[lo..hi]), Ordering::Relaxed);
    });
    total.load(Ordering::Relaxed)
}

/// memcpy src -> dst using the pool's threads (disjoint slices).
pub fn copy(pool: &Pool, src: &[u64], dst: &mut [u64]) {
    assert_eq!(src.len(), dst.len());
    let n = pool.threads();
    let per = (src.len() + n - 1) / n;
    let dst_addr = dst.as_mut_ptr() as usize;
    let len = src.len();
    pool.run(&|i: usize| {
        let lo = (i * per).min(len);
        let hi = ((i + 1) * per).min(len);
        // SAFETY: each thread gets a disjoint range of dst, which outlives the call.
        let d = unsafe { std::slice::from_raw_parts_mut((dst_addr as *mut u64).add(lo), hi - lo) };
        d.copy_from_slice(&src[lo..hi]);
    });
}

fn median(mut v: Vec<f64>) -> f64 {
    if v.is_empty() {
        // reps == 0 used to index an empty Vec
        return 0.0;
    }
    v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    v[v.len() / 2]
}

/// Median GB/s of streaming read over `buf` (bytes read / time).
pub fn bench_read(pool: &Pool, buf: &[u64], reps: usize) -> f64 {
    std::hint::black_box(read_sum(pool, buf));
    let mut v = Vec::new();
    for _ in 0..reps {
        let t = Instant::now();
        std::hint::black_box(read_sum(pool, buf));
        v.push((buf.len() * 8) as f64 / t.elapsed().as_secs_f64() / 1e9);
    }
    median(v)
}

/// Median GB/s of memcpy. Counts bytes read PLUS bytes written (2x the buffer), the way
/// RAM traffic is usually quoted; many tools quote copy as 1x, so divide by 2 to compare.
pub fn bench_copy(pool: &Pool, src: &[u64], dst: &mut [u64], reps: usize) -> f64 {
    copy(pool, src, dst);
    let mut v = Vec::new();
    for _ in 0..reps {
        let t = Instant::now();
        copy(pool, src, dst);
        if !dst.is_empty() {
            std::hint::black_box(&dst[0]);
        }
        v.push((src.len() * 8 * 2) as f64 / t.elapsed().as_secs_f64() / 1e9);
    }
    median(v)
}
