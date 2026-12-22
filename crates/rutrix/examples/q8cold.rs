//! Cold-pass Q8 comparison on the head shape: the shipped 34-byte block stride against a
//! row-padded layout whose 32-byte weight loads are aligned.
//!
//! The old q8bench took the best of three passes over one 144.6 MB buffer with 32 MB of L3,
//! so later passes read partly-cached bytes and the number was 1.45x too high. Here every
//! timed pass runs on its own freshly filled buffer, one pass each, median of three.
//!
//! `cargo run --release --example q8cold`
use rutrix::quant::{Q8Block, Q8_BLOCK, Q8_BLOCK_BYTES};
use std::arch::x86_64::*;
use std::time::Instant;

const ROWS: usize = 151936;
const COLS: usize = 896;
const NB: usize = COLS / Q8_BLOCK;

fn make_plain() -> Vec<Q8Block> {
    let mut v = Vec::with_capacity(ROWS * NB);
    let mut s: u32 = 12345;
    for _ in 0..ROWS * NB {
        let mut qs = [0i8; Q8_BLOCK];
        for q in qs.iter_mut() {
            s = s.wrapping_mul(1664525).wrapping_add(1013904223);
            *q = ((s >> 24) as i32 - 128) as i8;
        }
        v.push(Q8Block { scale: 0x2E66, qs });
    }
    v
}

/// Row-padded Q8: `cols` bytes of weights, then one f16 scale per block, padded to a
/// multiple of 32 bytes. 896 + 56 = 952 -> 960, so every row starts 32-byte aligned and
/// every weight load is aligned. 8 extra bytes a row on 952 is +0.84% of the tensor.
const ROW_BYTES: usize = 960;

fn make_padded() -> Vec<u8> {
    let mut v = vec![0u8; ROWS * ROW_BYTES];
    let mut s: u32 = 12345;
    for r in 0..ROWS {
        let row = &mut v[r * ROW_BYTES..(r + 1) * ROW_BYTES];
        for bi in 0..NB {
            for j in 0..32 {
                s = s.wrapping_mul(1664525).wrapping_add(1013904223);
                row[bi * 32 + j] = ((s >> 24) as i32 - 128) as i8 as u8;
            }
            let sc: u16 = 0x2E66;
            row[COLS + bi * 2] = sc as u8;
            row[COLS + bi * 2 + 1] = (sc >> 8) as u8;
        }
    }
    v
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_plain(row: &[Q8Block], x16: &[i16], xsc: &[f32]) -> f32 {
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    let mut bi = 0;
    while bi + 2 <= NB {
        let w0 = _mm256_loadu_si256(row[bi].qs.as_ptr() as *const __m256i);
        let w1 = _mm256_loadu_si256(row[bi + 1].qs.as_ptr() as *const __m256i);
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
        acc0 = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s0), _mm256_set1_ps(rutrix::f16::hw(row[bi].scale) * xsc[bi]), acc0);
        acc1 = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s1), _mm256_set1_ps(rutrix::f16::hw(row[bi + 1].scale) * xsc[bi + 1]), acc1);
        bi += 2;
    }
    let mut t = [0.0f32; 8];
    _mm256_storeu_ps(t.as_mut_ptr(), _mm256_add_ps(acc0, acc1));
    t.iter().sum()
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_padded(row: &[u8], x16: &[i16], xsc: &[f32]) -> f32 {
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    let p = row.as_ptr();
    let mut bi = 0;
    while bi + 2 <= NB {
        // aligned: row starts on 32 and every weight chunk is 32 bytes
        let w0 = _mm256_load_si256(p.add(bi * 32) as *const __m256i);
        let w1 = _mm256_load_si256(p.add((bi + 1) * 32) as *const __m256i);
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
        let sc0 = std::ptr::read_unaligned(p.add(COLS + bi * 2) as *const u16);
        let sc1 = std::ptr::read_unaligned(p.add(COLS + (bi + 1) * 2) as *const u16);
        acc0 = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s0), _mm256_set1_ps(rutrix::f16::hw(sc0) * xsc[bi]), acc0);
        acc1 = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s1), _mm256_set1_ps(rutrix::f16::hw(sc1) * xsc[bi + 1]), acc1);
        bi += 2;
    }
    let mut t = [0.0f32; 8];
    _mm256_storeu_ps(t.as_mut_ptr(), _mm256_add_ps(acc0, acc1));
    t.iter().sum()
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn main() {
    let x: Vec<f32> = (0..COLS).map(|i| ((i as f32) * 0.01).sin()).collect();
    let xq = rutrix::q4::quantize_x(&x);
    let x16: Vec<i16> = xq.qs.iter().map(|&v| v as i16).collect();

    // one buffer per timed pass: nothing is reused, so nothing is cached
    let mut plain_t = Vec::new();
    for _ in 0..3 {
        let buf = make_plain();
        let mut acc = 0.0f32;
        let t = Instant::now();
        for r in 0..ROWS {
            acc += unsafe { dot_plain(&buf[r * NB..(r + 1) * NB], &x16, &xq.scales) };
        }
        plain_t.push(t.elapsed().as_secs_f64());
        std::hint::black_box(acc);
        drop(buf);
    }
    let mut pad_t = Vec::new();
    for _ in 0..3 {
        let buf = make_padded();
        let mut acc = 0.0f32;
        let t = Instant::now();
        for r in 0..ROWS {
            acc += unsafe { dot_padded(&buf[r * ROW_BYTES..(r + 1) * ROW_BYTES], &x16, &xq.scales) };
        }
        pad_t.push(t.elapsed().as_secs_f64());
        std::hint::black_box(acc);
        drop(buf);
    }
    let plain_bytes = (ROWS * NB * Q8_BLOCK_BYTES) as f64;
    let pad_bytes = (ROWS * ROW_BYTES) as f64;
    println!(
        "cold, one pass per buffer, median of 3 (1 thread, L3 = 32 MB, buffer 145 MB):"
    );
    println!(
        "  34-byte blocks  {:.2} ms  {:.1} GB/s   ({:.1} MB)",
        median(plain_t.clone()) * 1e3,
        plain_bytes / median(plain_t) / 1e9,
        plain_bytes / 1e6
    );
    println!(
        "  padded rows     {:.2} ms  {:.1} GB/s   ({:.1} MB, +{:.1}%)",
        median(pad_t.clone()) * 1e3,
        pad_bytes / median(pad_t) / 1e9,
        pad_bytes / 1e6,
        100.0 * (pad_bytes / plain_bytes - 1.0)
    );

    // Same measurement with a 600 MB resident block, to mimic the model process's
    // footprint: 428 MB of weights plus the page cache of the gguf.
    let hog = {
        let mut h = vec![0u8; 600 << 20];
        for (i, b) in h.iter_mut().enumerate() {
            if i % 4096 == 0 {
                *b = (i & 0xFF) as u8;
            }
        }
        h
    };
    let mut hog_t = Vec::new();
    for _ in 0..3 {
        let buf = make_plain();
        let mut acc = 0.0f32;
        let t = Instant::now();
        for r in 0..ROWS {
            acc += unsafe { dot_plain(&buf[r * NB..(r + 1) * NB], &x16, &xq.scales) };
        }
        hog_t.push(t.elapsed().as_secs_f64());
        std::hint::black_box(acc);
        drop(buf);
    }
    println!(
        "  34-byte blocks with 600 MB resident  {:.2} ms  {:.1} GB/s",
        median(hog_t.clone()) * 1e3,
        plain_bytes / median(hog_t) / 1e9
    );
    drop(hog);

    // Mimic the model process's memory state: 491 MB read from the gguf into a Vec (so both
    // the page cache and an anonymous copy are resident) before a fresh head buffer.
    // **Reads the whole model file on purpose**, and this is the one site where that is the
    // measurement: the point is to have the gguf's bytes resident while the kernel is timed, so
    // streaming them would measure something else. The largest file it takes is the 1.07 GB
    // 1.5B target, which needs more memory than a 1.9 GB box has - on such a box this example
    // is killed rather than slow, and that is worth knowing before running it there.
    let model_bytes = std::fs::read(std::env::var("GGUF").unwrap_or_else(|_| "/home/sandbox/models/qwen05-q4_0.gguf".into()))
        .unwrap_or_default();
    let mut mm_t = Vec::new();
    for _ in 0..3 {
        let buf = make_plain();
        let mut acc = 0.0f32;
        let t = Instant::now();
        for r in 0..ROWS {
            acc += unsafe { dot_plain(&buf[r * NB..(r + 1) * NB], &x16, &xq.scales) };
        }
        mm_t.push(t.elapsed().as_secs_f64());
        std::hint::black_box(acc);
        drop(buf);
    }
    println!(
        "  34-byte blocks with a {} MB file resident  {:.2} ms  {:.1} GB/s",
        model_bytes.len() / 1_000_000,
        median(mm_t.clone()) * 1e3,
        plain_bytes / median(mm_t) / 1e9
    );
    drop(model_bytes);

    // the two kernels must agree: same block sums, same scales, same order
    let buf = make_plain();
    let padded = make_padded();
    let mut worst = 0.0f32;
    for r in 0..8 {
        let a = unsafe { dot_plain(&buf[r * NB..(r + 1) * NB], &x16, &xq.scales) };
        let b = unsafe { dot_padded(&padded[r * ROW_BYTES..(r + 1) * ROW_BYTES], &x16, &xq.scales) };
        worst = worst.max((a - b).abs());
    }
    println!("  |padded - plain| over 8 rows: {worst:.3e}");
}
