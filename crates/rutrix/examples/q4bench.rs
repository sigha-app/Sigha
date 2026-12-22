//! The Q4_0 repacked decode kernel against a loads-only pass over the same lines: is
//! 22.9 GB/s the kernel or the memory system? One thread, best of 3.
use rutrix::q4;
use std::time::Instant;

#[target_feature(enable = "avx2")]
unsafe fn loads_only(lines: &[q4::Q4Line], scales: &[[u16; 4]]) -> u32 {
    use std::arch::x86_64::*;
    let mut acc = _mm256_setzero_si256();
    for (l, s) in lines.iter().zip(scales.iter()) {
        acc = _mm256_add_epi32(acc, _mm256_loadu_si256(l.0.as_ptr() as *const __m256i));
        acc = _mm256_add_epi32(acc, _mm256_loadu_si256(s.as_ptr() as *const __m256i));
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
    let cols = 896usize;
    let rows = 4864usize * 16;
    let bpr = cols / 32;
    let nblocks = rows * bpr;
    let mut s: u32 = 3;
    let blocks: Vec<q4::Q4Block> = (0..nblocks)
        .map(|_| {
            let mut qs = [0u8; 16];
            for b in qs.iter_mut() {
                s = s.wrapping_mul(1664525).wrapping_add(1013904223);
                *b = (s >> 24) as u8;
            }
            q4::Q4Block { scale: 0x2E66, qs }
        })
        .collect();
    let rep = q4::repack4(&blocks, bpr);
    let bytes = (blocks.len() * 18) as f64;
    let x: Vec<f32> = (0..cols).map(|i| ((i as f32) * 0.017).sin()).collect();
    let xq = q4::quantize_x(&x);
    let groups = rep.groups;
    let mut out = vec![0.0f32; rows];
    let mut best = f64::MAX;
    for _ in 0..3 {
        let t = Instant::now();
        q4::dot_rep4(&rep, 0, groups, &xq, &mut out);
        best = best.min(t.elapsed().as_secs_f64());
    }
    println!(
        "Q4_0 repacked dot, {rows}x{cols}, {:.2} MB, one thread, best of 3",
        bytes / 1e6
    );
    println!("  kernel      {:>7.2} ms  {:>6.2} GB/s", best * 1e3, bytes / best / 1e9);
    let mut best2 = f64::MAX;
    let mut sink = 0u32;
    for _ in 0..3 {
        let t = Instant::now();
        sink = sink.wrapping_add(unsafe { loads_only(&rep.lines, &rep.scales) });
        best2 = best2.min(t.elapsed().as_secs_f64());
    }
    println!("  loads only  {:>7.2} ms  {:>6.2} GB/s", best2 * 1e3, bytes / best2 / 1e9);
    println!("  (sink {sink})");
}
