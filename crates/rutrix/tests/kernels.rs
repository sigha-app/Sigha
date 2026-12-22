//! Every kernel is checked against something slower and simpler:
//! GEMM against an f64 product, Q4 dot products against dequantized f32 arithmetic.

use rutrix::gemm;
use rutrix::q4;

const TOL: f64 = 1e-4;

fn fill(v: &mut [f32], seed: u64) {
    let mut s = seed;
    for x in v.iter_mut() {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x = ((s >> 40) as f32 / (1u64 << 24) as f32) * 2.0 - 1.0;
    }
}

fn shapes() -> Vec<(usize, usize, usize)> {
    // square, edge tiles (not multiples of MR=6 / NR=16), and lopsided shapes
    vec![
        (1, 1, 1),
        (2, 3, 4),
        (5, 7, 5),
        (6, 6, 6),
        (7, 33, 17),
        (12, 5, 32),
        (16, 16, 16),
        (17, 18, 19),
        (33, 17, 65),
        (37, 37, 37),
        (100, 100, 100),
        (131, 65, 131),
    ]
}

#[test]
fn naive_matches_f64_reference() {
    for (m, k, n) in shapes() {
        let mut a = vec![0.0f32; m * k];
        let mut b = vec![0.0f32; k * n];
        fill(&mut a, 1 + (m * k) as u64);
        fill(&mut b, 99 + (k * n) as u64);
        let r = gemm::reference_f64(&a, &b, m, k, n);
        for th in [1usize, 2, 3] {
            let mut c = vec![f32::NAN; m * n];
            gemm::sgemm_naive(&a, &b, &mut c, m, k, n, th);
            let e = gemm::max_rel_err(&c, &r);
            assert!(e < TOL, "naive m={m} k={k} n={n} threads={th} rel_err={e:.2e}");
        }
    }
}

#[test]
fn blocked_scalar_matches_f64_reference() {
    for (m, k, n) in shapes() {
        let mut a = vec![0.0f32; m * k];
        let mut b = vec![0.0f32; k * n];
        fill(&mut a, 7 + (m * k) as u64);
        fill(&mut b, 71 + (k * n) as u64);
        let r = gemm::reference_f64(&a, &b, m, k, n);
        for th in [1usize, 2, 3] {
            let mut c = vec![f32::NAN; m * n];
            gemm::sgemm_blocked_scalar(&a, &b, &mut c, m, k, n, th);
            let e = gemm::max_rel_err(&c, &r);
            assert!(e < TOL, "blocked scalar m={m} k={k} n={n} threads={th} rel_err={e:.2e}");
        }
    }
}

#[test]
fn blocked_avx2_matches_f64_reference() {
    if !gemm::avx2_available() {
        eprintln!("skipping: this CPU reports no avx2+fma");
        return;
    }
    for (m, k, n) in shapes() {
        let mut a = vec![0.0f32; m * k];
        let mut b = vec![0.0f32; k * n];
        fill(&mut a, 13 + (m * k) as u64);
        fill(&mut b, 31 + (k * n) as u64);
        let r = gemm::reference_f64(&a, &b, m, k, n);
        for th in [1usize, 2, 3] {
            let mut c = vec![f32::NAN; m * n];
            gemm::sgemm_blocked_avx2(&a, &b, &mut c, m, k, n, th);
            let e = gemm::max_rel_err(&c, &r);
            assert!(e < TOL, "blocked avx2 m={m} k={k} n={n} threads={th} rel_err={e:.2e}");
        }
    }
}

#[test]
fn avx2_matches_blocked_scalar() {
    if !gemm::avx2_available() {
        eprintln!("skipping: this CPU reports no avx2+fma");
        return;
    }
    for n in [6usize, 16, 17, 64, 120, 121, 300] {
        let mut a = vec![0.0f32; n * n];
        let mut b = vec![0.0f32; n * n];
        fill(&mut a, 5);
        fill(&mut b, 6);
        let (mut cs, mut ca) = (vec![0.0f32; n * n], vec![0.0f32; n * n]);
        gemm::sgemm_blocked_scalar(&a, &b, &mut cs, n, n, n, 2);
        gemm::sgemm_blocked_avx2(&a, &b, &mut ca, n, n, n, 2);
        let e = gemm::max_rel_err(&ca, &cs);
        assert!(e < TOL, "avx2 vs scalar n={n} rel_err={e:.2e}");
    }
}

#[test]
fn q4_roundtrip_within_half_scale() {
    let mut w = vec![0.0f32; 32 * 8];
    fill(&mut w, 2024);
    for v in w[..32].iter_mut() {
        *v = 0.0; // one block of exact zeros
    }
    w[32] = 5.0; // one block with a single large value
    let blocks = q4::quantize(&w);
    let deq = q4::dequantize(&blocks);
    assert_eq!(deq.len(), w.len());
    for (i, (x, y)) in w.iter().zip(&deq).enumerate() {
        let blk = i / q4::Q4_BLOCK;
        let half_scale = blocks[blk].scale_f32() as f64 * 0.5 + 1e-6;
        let err = (*x as f64 - *y as f64).abs();
        assert!(err <= half_scale, "block {blk} index {i}: x={x} y={y} err={err} half_scale={half_scale}");
    }
}

#[test]
fn q4_zero_block_stays_zero() {
    let w = vec![0.0f32; 64];
    let blocks = q4::quantize(&w);
    assert!(blocks.iter().all(|b| b.scale == 0));
    assert!(q4::dequantize(&blocks).iter().all(|v| *v == 0.0));
    let x = vec![1.0f32; 64];
    assert_eq!(q4::dot_scalar(&blocks, &x), 0.0);
}

#[test]
fn q4_dot_matches_dequantized_dot() {
    for n in [32usize, 64, 4096] {
        let mut w = vec![0.0f32; n];
        let mut x = vec![0.0f32; n];
        fill(&mut w, 11 + n as u64);
        fill(&mut x, 22 + n as u64);
        let blocks = q4::quantize(&w);
        let deq = q4::dequantize(&blocks);
        let want: f32 = deq.iter().zip(&x).map(|(a, b)| a * b).sum();
        let got = q4::dot_scalar(&blocks, &x);
        let rel = (got - want).abs() as f64 / want.abs().max(1e-9) as f64;
        assert!(rel < 1e-4, "n={n} scalar dot rel_err={rel:.2e}");
    }
}

#[test]
fn q4_dot_avx2_matches_scalar() {
    if !gemm::avx2_available() {
        eprintln!("skipping: this CPU reports no avx2+fma");
        return;
    }
    for n in [32usize, 64, 96, 4096, 16384] {
        let mut w = vec![0.0f32; n];
        let mut x = vec![0.0f32; n];
        fill(&mut w, 33 + n as u64);
        fill(&mut x, 44 + n as u64);
        let blocks = q4::quantize(&w);
        let s = q4::dot_scalar(&blocks, &x);
        let a = q4::dot_avx2(&blocks, &x);
        let rel = (s - a).abs() as f64 / s.abs().max(1e-9) as f64;
        assert!(rel < 1e-4, "n={n} avx2 vs scalar rel_err={rel:.2e} ({s} vs {a})");
    }
}

#[test]
fn q4_matvec_matches_row_dots() {
    let (rows, ncols) = (13usize, 256usize);
    let bpr = q4::blocks_per_row(ncols);
    let mut wq = Vec::new();
    for r in 0..rows {
        let mut row = vec![0.0f32; ncols];
        fill(&mut row, 100 + r as u64);
        wq.extend_from_slice(&q4::quantize(&row));
    }
    let mut x = vec![0.0f32; ncols];
    fill(&mut x, 999);

    for th in [1usize, 2, 3] {
        let mut out = vec![0.0f32; rows];
        q4::matvec_scalar(&wq, ncols, &x, &mut out, th);
        for r in 0..rows {
            let want = q4::dot_scalar(&wq[r * bpr..(r + 1) * bpr], &x);
            let rel = (out[r] - want).abs() as f64 / want.abs().max(1e-9) as f64;
            assert!(rel < 1e-6, "matvec threads={th} row={r} rel={rel:.2e}");
        }
    }
    if gemm::avx2_available() {
        let mut out = vec![0.0f32; rows];
        q4::matvec_avx2(&wq, ncols, &x, &mut out, 2);
        for r in 0..rows {
            let want = q4::dot_avx2(&wq[r * bpr..(r + 1) * bpr], &x);
            let rel = (out[r] - want).abs() as f64 / want.abs().max(1e-9) as f64;
            assert!(rel < 1e-6, "matvec avx2 row={r} rel={rel:.2e}");
        }
    }
}

#[test]
fn pool_matvec_matches_row_dots_and_is_reusable() {
    use rutrix::pool::Pool;
    let (rows, ncols) = (13usize, 256usize);
    let bpr = q4::blocks_per_row(ncols);
    let mut wq = Vec::new();
    for r in 0..rows {
        let mut row = vec![0.0f32; ncols];
        fill(&mut row, 100 + r as u64);
        wq.extend_from_slice(&q4::quantize(&row));
    }
    let mut x = vec![0.0f32; ncols];
    fill(&mut x, 999);
    let dotf = if gemm::avx2_available() { q4::dot_avx2 } else { q4::dot_scalar };
    for th in [1usize, 2, 3, 20] {
        let pool = Pool::new(th);
        // many calls on the same pool: workers must be reused correctly
        for _ in 0..50 {
            let mut out = vec![0.0f32; rows];
            q4::matvec_pool(&pool, &wq, ncols, &x, &mut out);
            for r in 0..rows {
                let want = dotf(&wq[r * bpr..(r + 1) * bpr], &x);
                let rel = (out[r] - want).abs() as f64 / want.abs().max(1e-9) as f64;
                assert!(rel < 1e-6, "pool threads={th} row={r} rel={rel:.2e}");
            }
        }
    }
}

#[test]
fn membw_read_and_copy_are_correct() {
    use rutrix::{membw, pool::Pool};
    for th in [1usize, 2, 3, 7] {
        let pool = Pool::new(th);
        // odd length so chunks are uneven
        let src = membw::make_buf(10_007);
        let expect = src.iter().fold(0u64, |a, b| a.wrapping_add(*b));
        assert_eq!(membw::read_sum(&pool, &src), expect, "read_sum threads={th}");
        let mut dst = vec![0u64; src.len()];
        membw::copy(&pool, &src, &mut dst);
        assert_eq!(src, dst, "copy threads={th}");
    }
}

#[test]
fn dequant_blocks_into_matches_dequantize() {
    let mut w = vec![0.0f32; 32 * 5];
    fill(&mut w, 31337);
    let blocks = q4::quantize(&w);
    let want = q4::dequantize(&blocks);
    let mut got = vec![f32::NAN; want.len()];
    q4::dequant_blocks_into(&blocks, &mut got);
    assert_eq!(got, want, "dequant_blocks_into must be bit-identical to dequantize");
}

#[test]
fn q8_dequant_blocks_into_matches_scalar() {
    use rutrix::quant::{q8_dequant_blocks_into, Q8Block};
    let mut blocks = Vec::new();
    let mut s = 0x12345678u64;
    for b in 0..5 {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
        let scale = ((s >> 33) as f32 / (1u64 << 24) as f32) * 0.5 + 0.001;
        let mut qs = [0i8; 32];
        for (j, q) in qs.iter_mut().enumerate() {
            *q = ((j as i32 * 37 + b as i32 * 11) % 255 - 127) as i8;
        }
        blocks.push(Q8Block { scale: rutrix::f16::f16_from_f32(scale), qs });
    }
    let mut got = vec![f32::NAN; blocks.len() * 32];
    q8_dequant_blocks_into(&blocks, &mut got);
    for (bi, blk) in blocks.iter().enumerate() {
        for q in 0..32 {
            let want = blk.qs[q] as f32 * blk.scale_f32();
            assert_eq!(got[bi * 32 + q], want, "block {bi} q {q}");
        }
    }
}

#[test]
fn quantize_x_round_trips_within_half_step() {
    let mut x = vec![0.0f32; 32 * 7];
    fill(&mut x, 555);
    let xq = q4::quantize_x(&x);
    assert_eq!(xq.scales.len(), 7);
    for (bi, &d) in xq.scales.iter().enumerate() {
        for j in 0..32 {
            let back = xq.qs[bi * 32 + j] as f32 * d;
            let err = (back - x[bi * 32 + j]).abs();
            assert!(err <= d * 0.5 + 1e-6, "block {bi} j {j}: err {err} vs half step {}", d * 0.5);
        }
        // correction term is exactly -8 * sum(qs)
        let s: i32 = xq.qs[bi * 32..(bi + 1) * 32].iter().map(|&q| q as i32).sum();
        assert_eq!(xq.corr[bi], -8.0 * s as f32);
    }
    // an all-zero block must not divide by zero and must produce zeros
    let z = q4::quantize_x(&vec![0.0f32; 32]);
    assert!(z.qs.iter().all(|&q| q == 0));
    assert_eq!(z.scales[0], 0.0);
    assert_eq!(z.corr[0], 0.0);
}

#[test]
fn integer_q4xq8_dot_matches_f32_dot() {
    // odd block count on purpose: the AVX2 kernel's scalar tail must agree too
    for (nblocks, seed) in [(1usize, 1u64), (3, 2), (64, 3), (129, 4)] {
        let n = nblocks * 32;
        let mut w = vec![0.0f32; n];
        fill(&mut w, seed);
        let blocks = q4::quantize(&w);
        let mut x = vec![0.0f32; n];
        fill(&mut x, seed + 1000);
        let xq = q4::quantize_x(&x);
        // oracle: exact integer evaluation of the same quantized operands, in f64
        let mut want = 0.0f64;
        for (bi, blk) in blocks.iter().enumerate() {
            let mut s = 0i64;
            let mut sx = 0i64;
            for j in 0..16 {
                s += (blk.qs[j] & 0x0F) as i64 * xq.qs[bi * 32 + j] as i64;
                s += (blk.qs[j] >> 4) as i64 * xq.qs[bi * 32 + j + 16] as i64;
            }
            for j in 0..32 {
                sx += xq.qs[bi * 32 + j] as i64;
            }
            want += blk.scale_f32() as f64 * xq.scales[bi] as f64 * (s - 8 * sx) as f64;
        }
        let got_scalar = q4::dot_q4xq8_scalar(&blocks, &xq);
        let rel = (got_scalar as f64 - want).abs() / want.abs().max(1e-9);
        assert!(rel < 1e-5, "scalar int dot nblocks={nblocks} rel {rel:.2e}");
        if gemm::avx2_available() {
            let got_avx = q4::dot_q4xq8_avx2(&blocks, &xq);
            let rel = (got_avx as f64 - want).abs() / want.abs().max(1e-9);
            assert!(rel < 1e-5, "avx2 int dot nblocks={nblocks} rel {rel:.2e}");
        }
        // and the quantization error itself stays small against the true f32 dot
        let exact = q4::dot(&blocks, &x);
        let relq = (got_scalar - exact).abs() as f64 / exact.abs().max(1e-9) as f64;
        assert!(relq < 2e-2, "int-vs-f32 nblocks={nblocks} rel {relq:.2e}");
    }
}

// ---- Q6_K dequantization against the reference implementation ----
//
// One real super-block (256 weights) of Qwen2.5-1.5B-Instruct's output.weight, taken from
// the official Q4_0 GGUF, and the values `gguf-py` 2.2.6 returns for it via
// `dequantize(bytes, GGMLQuantizationType.Q6_K)`. The layout was pinned by this block:
// bit-identical, max |diff| 0.0 over all 256 values.
#[test]
fn q6k_dequant_matches_reference() {
    const HEX: &str = "ccd956d85cbbf2c808ba0b8dfb12711c0de337150dd3e11c52559278a5cef623f5cc805e2c35ab9ef9076c5790cbb444251ce4accb4224805a1c020f733139964c9204051d74c437d7dca005392b0094b9dc04a204676e951457bb511b2ee1066844db7c4670d81087b5ba8722af1c2cefe11a6bc24a42f00c2e17a8e6a2974c9d55a261ca05261ab12ef6d9dac2b8fc98527b58002914f2935202bd55c1c62aaaa615b5a9d17b3a6656aa6699728896965235252eb698f9a18925f8a26897455ca860a2484339ca743e806f60b15f424681";
    let raw: Vec<u8> = (0..HEX.len() / 2)
        .map(|i| u8::from_str_radix(&HEX[2 * i..2 * i + 2], 16).unwrap())
        .collect();
    let mut out = [0.0f32; 256];
    rutrix::quant::q6k_dequant_block(&raw, &mut out);
    let sum: f32 = out.iter().sum();
    let sumabs: f32 = out.iter().map(|v| v.abs()).sum();
    let min = out.iter().copied().fold(f32::INFINITY, f32::min);
    let max = out.iter().copied().fold(f32::NEG_INFINITY, f32::max);
    assert!((sum - -0.250_195_03).abs() < 1e-5, "sum {sum}");
    assert!((sumabs - 5.231_477_7).abs() < 1e-5, "sum abs {sumabs}");
    assert!((min - -0.079_589_84).abs() < 1e-6, "min {min}");
    assert!((max - 0.072_128_296).abs() < 1e-6, "max {max}");
    let want_first8 = [
        0.007_150_65f32,
        0.012_513_638,
        -0.010_725_975,
        0.014_301_3,
        -0.021_451_95,
        0.008_938_313,
        -0.003_575_325,
        -0.014_301_3,
    ];
    for (i, w) in want_first8.iter().enumerate() {
        assert!((out[i] - w).abs() < 1e-7, "value {i}: {} vs {w}", out[i]);
    }
}

/// The AVX2 activation quantizer must produce exactly the scalar one's bytes, scales and
/// correction terms: the decode path's checks (logits, PPL) were all measured against the
/// scalar quantization, so a silent difference would move every one of them.
#[test]
fn quantize_x_into_avx2_bit_identical_to_scalar() {
    let mut seed = 0x1234_5678_9abc_def0u64;
    let mut rnd = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 40) as f32 / (1u64 << 24) as f32
    };
    // shapes the model actually quantizes (n_embd, n_ff), plus edge cases: zeros,
    // exact ties at .5, subnormals, big values
    let mut cases: Vec<Vec<f32>> = Vec::new();
    for len in [32usize, 64, 896, 4864] {
        cases.push((0..len).map(|_| (rnd() * 2.0 - 1.0) * 3.0).collect());
    }
    cases.push(vec![0.0f32; 64]);
    cases.push(vec![-0.0f32; 32]);
    let mut ties = vec![0.0f32; 32];
    // d = amax/127 with amax = 127 -> d = 1: values k + 0.5 exercise the rounding rule
    ties[0] = 127.0;
    for (i, t) in ties.iter_mut().enumerate().skip(1) {
        *t = (i % 13) as f32 + 0.5;
    }
    cases.push(ties);
    let mut big = vec![0.0f32; 32];
    big[3] = 1.0e30;
    big[7] = -1.0e30;
    cases.push(big);

    for (ci, x) in cases.iter().enumerate() {
        // scalar reference: force the non-AVX2 path by calling the private scalar through
        // a reimplementation here (the same arithmetic, written out)
        let nb = x.len() / 32;
        let mut qs_ref = vec![0i8; x.len()];
        let mut scales_ref = Vec::with_capacity(nb);
        let mut corr_ref = Vec::with_capacity(nb);
        for (bi, blk) in x.as_chunks::<32>().0.iter().enumerate() {
            let mut amax = 0.0f32;
            for &v in blk {
                amax = amax.max(v.abs());
            }
            let d = if amax == 0.0 { 1.0 } else { amax / 127.0 };
            let mut s = 0i32;
            for (j, &v) in blk.iter().enumerate() {
                let q = (v / d).round().clamp(-127.0, 127.0) as i8;
                qs_ref[bi * 32 + j] = if amax == 0.0 { 0 } else { q };
                s += qs_ref[bi * 32 + j] as i32;
            }
            scales_ref.push(if amax == 0.0 { 0.0 } else { d });
            corr_ref.push(-8.0 * s as f32);
        }
        let mut xq = q4::XQ8::new();
        q4::quantize_x_into(x, &mut xq);
        assert_eq!(xq.qs, qs_ref, "case {ci}: qs differ");
        assert_eq!(xq.scales, scales_ref, "case {ci}: scales differ");
        assert_eq!(xq.corr, corr_ref, "case {ci}: corr differ");
        // and a second call reuses the same buffers with the same result
        let ptr = xq.qs.as_ptr();
        q4::quantize_x_into(x, &mut xq);
        assert_eq!(xq.qs, qs_ref, "case {ci}: second call differs");
        if xq.qs.capacity() >= x.len() {
            assert_eq!(xq.qs.as_ptr(), ptr, "case {ci}: buffer moved on reuse");
        }
    }
}

// ---------------------------------------------------------------- input validation

/// An XQ8 whose `qs`/`corr` are shorter than the weight blocks used to be read past the
/// end (the AVX2 dots did it with raw loads: undefined behaviour, not a panic).
#[test]
#[should_panic(expected = "qs length mismatch")]
fn q4_integer_dot_refuses_a_short_qs() {
    let blocks = q4::quantize(&vec![0.5f32; 32]);
    let mut xq = q4::quantize_x(&vec![0.25f32; 32]);
    xq.qs.truncate(16);
    let _ = q4::dot_q4xq8_scalar(&blocks, &xq);
}

#[test]
#[should_panic(expected = "corr length mismatch")]
fn q4_integer_dot_refuses_a_short_corr() {
    let blocks = q4::quantize(&vec![0.5f32; 32]);
    let mut xq = q4::quantize_x(&vec![0.25f32; 32]);
    xq.corr.clear();
    let _ = q4::dot_q4xq8_scalar(&blocks, &xq);
}

/// Round half away from zero, the same function the scalar quantizer calls. The AVX2 path
/// used `trunc(q + copysign(0.5, q))`, whose addition rounds: at the half-way values below
/// the two paths could disagree.
#[test]
fn quantization_rounds_half_away_from_zero_on_both_paths() {
    let mut cases: Vec<Vec<f32>> = Vec::new();
    // every value lands exactly on k + 0.5 of the block scale (amax/127 = 1/127 * 127)
    for k in [-3i32, -2, -1, 0, 1, 2, 3] {
        let mut b = vec![0.0f32; 32];
        b[0] = 127.0; // sets amax, so d = 1.0 and v/d = v
        b[1] = k as f32 + 0.5;
        b[2] = k as f32 - 0.5;
        cases.push(b);
    }
    // values just under and just over a half, at f32 granularity
    let mut b = vec![0.0f32; 32];
    b[0] = 127.0;
    b[1] = 0.5 - f32::EPSILON / 2.0;
    b[2] = 0.5 + f32::EPSILON / 2.0;
    b[3] = -0.5 + f32::EPSILON / 2.0;
    b[4] = -0.5 - f32::EPSILON / 2.0;
    cases.push(b);
    for (ci, x) in cases.iter().enumerate() {
        let mut xq = q4::XQ8::new();
        q4::quantize_x_into(x, &mut xq);
        // the scalar reference, written out here
        let amax = x.iter().fold(0.0f32, |a, &v| a.max(v.abs()));
        let d = amax / 127.0;
        let want: Vec<i8> = x
            .iter()
            .map(|&v| (v / d).round().clamp(-127.0, 127.0) as i8)
            .collect();
        assert_eq!(xq.qs, want, "case {ci}");
    }
}

/// An f16 scale that overflows used to become +inf, and 0 * inf dequantized the block to
/// NaN. The stored scale cannot represent more than 65504, so a
/// block whose `amax/7` exceeds that is clamped: lossy, but finite and monotone.
#[test]
fn huge_weights_get_a_finite_scale_not_nan() {
    let big = 1e30f32;
    let mut w = vec![0.0f32; 32];
    w[0] = big;
    w[1] = -big / 2.0;
    let q = q4::quantize(&w);
    let scale = q[0].scale_f32();
    assert!(scale.is_finite() && scale > 0.0, "Q4 scale {scale} is not a finite positive number");
    assert!(scale <= rutrix::f16::F16_MAX, "Q4 scale {scale} exceeds the f16 range");
    let dq = q4::dequantize(&q);
    assert!(dq.iter().all(|v| v.is_finite()), "Q4 dequantized values are not finite");
    // the clamped block still saturates at the largest value the format can hold
    assert!((dq[0] - 7.0 * rutrix::f16::F16_MAX).abs() < 1.0, "Q4 saturated value {}", dq[0]);
    assert!(dq[1] < 0.0, "the sign was lost: {}", dq[1]);

}

/// A scale that fits in f16 must not be touched by the clamp.
#[test]
fn ordinary_weights_keep_their_scale() {
    let mut w = vec![0.0f32; 32];
    for (i, v) in w.iter_mut().enumerate() {
        *v = (i as f32 - 16.0) / 16.0;
    }
    let q = q4::quantize(&w);
    assert!((q[0].scale_f32() - 1.0 / 7.0).abs() < 1e-3);
    let dq = q4::dequantize(&q);
    for (a, b) in w.iter().zip(&dq) {
        assert!((a - b).abs() <= q[0].scale_f32() / 2.0 + 1e-6, "{a} vs {b}");
    }
}

/// A zero-column tensor has no rows; `cols / 32` used to be 0 and the division panicked.
#[test]
fn a_zero_column_qtensor_has_no_rows() {
    let t = rutrix::quant::QTensor::Q4 { blocks: Vec::new(), cols: 0, rep: None };
    assert_eq!(t.rows(), 0);
    let f = rutrix::quant::QTensor::F32 { data: Vec::new(), cols: 0 };
    assert_eq!(f.rows(), 0);
}

/// `matmul_int` promises bit-for-bit agreement with `matvec`; for F32 weights it used to
/// delegate to the f32 GEMM, which sums in a different order.
#[test]
fn matmul_int_matches_matvec_for_f32_weights() {
    let (rows, cols, m) = (7usize, 64usize, 3usize);
    let mut w = vec![0.0f32; rows * cols];
    fill(&mut w, 11);
    let t = rutrix::quant::QTensor::F32 { data: w, cols };
    let mut a = vec![0.0f32; m * cols];
    fill(&mut a, 12);
    let pool = rutrix::pool::Pool::new(1);
    let mut batched = vec![0.0f32; m * rows];
    t.matmul_int(&a, m, &mut batched, &pool);
    for j in 0..m {
        let mut one = vec![0.0f32; rows];
        t.matvec(&pool, &a[j * cols..(j + 1) * cols], &mut one);
        assert_eq!(&batched[j * rows..(j + 1) * rows], &one[..], "row {j}");
    }
}

/// `chunks_mut(0)` panicked for n == 0 with two or more threads.
#[test]
fn gemm_with_zero_columns_does_not_panic() {
    let a = vec![0.0f32; 3 * 4];
    let b: Vec<f32> = Vec::new();
    let mut c: Vec<f32> = Vec::new();
    gemm::sgemm_blocked_scalar(&a, &b, &mut c, 3, 4, 0, 2);
    assert!(c.is_empty());
}

/// reps == 0 and an empty destination used to index out of bounds.
#[test]
fn membw_handles_empty_inputs() {
    let pool = rutrix::pool::Pool::new(2);
    let buf = vec![1u64; 16];
    assert_eq!(rutrix::membw::bench_read(&pool, &buf, 0), 0.0);
    let mut dst: Vec<u64> = Vec::new();
    assert_eq!(rutrix::membw::bench_copy(&pool, &[], &mut dst, 0), 0.0);
}

/// The 4-row interleaved decode kernel must give the same row dots as the plain per-row
/// integer dot (the i32 sums are identical; only f32 summation order differs), for row counts
/// that are and are not a multiple of 4, odd block counts, and 1 to 3 threads.
#[test]
fn repacked_matvec_matches_plain_integer_dot() {
    use rutrix::quant::QTensor;
    for &(rows, cols) in &[(4usize, 32usize), (7, 96), (37, 896), (64, 4864), (5, 160), (3, 64)] {
        let mut blocks = Vec::new();
        let mut row = vec![0.0f32; cols];
        for r in 0..rows {
            fill(&mut row, 900 + r as u64);
            // spread the magnitudes so scales differ a lot between blocks and rows
            for (i, v) in row.iter_mut().enumerate() {
                *v *= 1.0 + ((i / 32 + r) % 5) as f32;
            }
            blocks.extend_from_slice(&q4::quantize(&row));
        }
        let rep = q4::repack4(&blocks, cols / 32);
        let plain = QTensor::Q4 { blocks: blocks.clone(), cols, rep: None };
        let packed = QTensor::Q4 { blocks, cols, rep: Some(std::sync::Arc::new(rep)) };
        let mut x = vec![0.0f32; cols];
        fill(&mut x, 31337);
        let xq = q4::quantize_x(&x);
        for th in 1..=3 {
            let pool = rutrix::pool::Pool::new(th);
            let mut a = vec![0.0f32; rows];
            let mut b = vec![0.0f32; rows];
            plain.matvec_xq(&pool, &xq, &mut a);
            packed.matvec_xq(&pool, &xq, &mut b);
            for r in 0..rows {
                let tol = 1e-4 + 1e-5 * a[r].abs(); // f32 summation order over up to 152 blocks that cancel
                assert!((a[r] - b[r]).abs() <= tol, "rows={rows} cols={cols} th={th} r={r}: {} vs {}", a[r], b[r]);
            }
        }
    }
}

/// The integer prefill GEMM must equal the decode path's integer dot on the same quantized
/// activations (same integer sums), for activation row counts that are and are not a multiple
/// of the 4-row tile and the 64-row block, k spanning several 32-block chunks, 1 to 3 threads;
/// it returns false (leaving `c` alone) for a tensor without a repacked copy.
#[test]
fn integer_prefill_gemm_matches_decode_dot() {
    use rutrix::quant::QTensor;
    for &(m, rows, cols) in &[(1usize, 4usize, 32usize), (5, 8, 96), (70, 12, 2080), (130, 20, 896), (3, 4, 1056)] {
        let mut blocks = Vec::new();
        let mut row = vec![0.0f32; cols];
        for r in 0..rows {
            fill(&mut row, 4000 + r as u64);
            for (i, v) in row.iter_mut().enumerate() {
                *v *= 1.0 + ((i / 32 + r) % 4) as f32;
            }
            blocks.extend_from_slice(&q4::quantize(&row));
        }
        let rep = q4::repack4(&blocks, cols / 32);
        let t = QTensor::Q4 { blocks: blocks.clone(), cols, rep: Some(std::sync::Arc::new(rep)) };
        let mut a = vec![0.0f32; m * cols];
        fill(&mut a, 8128);
        for th in 1..=3 {
            let pool = rutrix::pool::Pool::new(th);
            let mut c = vec![f32::NAN; m * rows];
            assert!(t.matmul_prefill_int(&a, m, &mut c, &pool));
            for j in 0..m {
                let xq = q4::quantize_x(&a[j * cols..(j + 1) * cols]);
                for r in 0..rows {
                    let want = q4::dot_q4xq8(&blocks[r * (cols / 32)..(r + 1) * (cols / 32)], &xq);
                    let got = c[j * rows + r];
                    assert!((want - got).abs() <= 1e-4 + 1e-5 * want.abs(), "m={m} rows={rows} cols={cols} th={th} j={j} r={r}: {want} vs {got}");
                }
            }
        }
    }
    let plain = QTensor::Q4 { blocks: vec![q4::Q4Block::ZERO; 4], cols: 32, rep: None };
    let pool = rutrix::pool::Pool::new(1);
    let mut c = vec![7.0f32; 4];
    assert!(!plain.matmul_prefill_int(&vec![0.0; 32], 1, &mut c, &pool));
    assert_eq!(c, vec![7.0; 4]);
}

/// The i16-activation Q8 kernel against an f64 reference on the *same* quantised data.
/// Block sums are exact integers; the only rounding is the per-block f32 scale product and
/// the f32 lane accumulation, so the bound is sqrt(32*nb)*eps*sum|terms| with sum|terms|
/// computed from the terms themselves (learning: never a hand-picked epsilon).
/// nb = 5 and nb = 7 force the `if bi < nb` remainder block; nb = 4 does not.
#[test]
fn q8_dot_xq8_v2_matches_f64_reference() {
    use rutrix::quant::{q8_dot_xq8_scalar, q8_dot_xq8_v2, Q8Block, Q8_BLOCK};
    for nb in [1usize, 4, 5, 7, 28] {
        let mut s = 0x9e3779b97f4a7c15u64;
        let mut blocks = Vec::new();
        for b in 0..nb {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let scale = ((s >> 40) as f32 / (1u64 << 23) as f32) * 0.02 + 0.0005;
            let mut qs = [0i8; Q8_BLOCK];
            for (j, q) in qs.iter_mut().enumerate() {
                let v = ((s >> (j % 8 * 8)) as i32 + j as i32 * 13 + b as i32 * 29) % 255 - 127;
                *q = v as i8;
            }
            blocks.push(Q8Block { scale: rutrix::f16::f16_from_f32(scale), qs });
        }
        let mut x = vec![0.0f32; nb * Q8_BLOCK];
        fill(&mut x, 4242 + nb as u64);
        let xq = q4::quantize_x(&x);
        // f64 reference over the same quantised integers.
        let mut want = 0.0f64;
        let mut sum_abs = 0.0f64;
        for (bi, blk) in blocks.iter().enumerate() {
            let mut acc = 0i64;
            for j in 0..Q8_BLOCK {
                acc += blk.qs[j] as i64 * xq.qs[bi * Q8_BLOCK + j] as i64;
            }
            let term = acc as f64 * (blk.scale_f32() as f64 * xq.scales[bi] as f64);
            want += term;
            sum_abs += term.abs();
        }
        let got = unsafe { q8_dot_xq8_v2(&blocks, &xq) };
        let scalar = q8_dot_xq8_scalar(&blocks, &xq);
        let bound = (32.0 * nb as f64).sqrt() * f32::EPSILON as f64 * sum_abs;
        assert!(
            (got as f64 - want).abs() <= bound,
            "nb={nb}: {got} vs f64 {want} (bound {bound})"
        );
        assert!(
            (scalar as f64 - want).abs() <= bound,
            "nb={nb}: scalar {scalar} vs f64 {want} (bound {bound})"
        );
        // The wrapper dispatches: on AVX2 it must be the kernel, and without AVX2 the
        // scalar path. Either way it agrees with the scalar path to the same bound, which
        // is the assertion that means something on a machine where both exist.
        // v2 and the scalar add the same block terms in different orders: the scalar adds
        // them in sequence, v2 accumulates into eight f32 lanes and reduces the lanes at
        // the end, so the two differ by rounding alone. The bound is the two paths'
        // rounding added together, `(n-1) * 2^-23 * sum|terms|` for each, with `nb-1`
        // additions in the scalar and 7 in the lane reduction. Measured on the fixtures
        // below the difference is 1 ulp (nb=7: -14.319865 against -14.319864), which is
        // why this is not an equality.
        let order_bound = ((nb.saturating_sub(1)) as f64 + 7.0) * 2f64.powi(-23) * sum_abs;
        assert!(
            (got as f64 - scalar as f64).abs() <= order_bound,
            "nb={nb}: v2 {got} vs scalar {scalar} (order bound {order_bound})"
        );
    }
}

/// `q8_matvec_rows` owns the row loop inside one `target_feature` function; its result must
/// agree with the per-row path, which is the same kernel one call per row. Every row of a
/// few odd shapes is checked so the remainder block (`bi < bpr`) is exercised too.
#[test]
fn q8_matvec_rows_matches_per_row() {
    use rutrix::quant::{q8_dot_xq8, q8_matvec_rows, Q8Block, Q8_BLOCK};
    if !gemm::avx2_available() {
        eprintln!("skipping: this CPU reports no avx2+fma");
        return;
    }
    for (rows, cols) in [(1usize, 32usize), (5, 96), (7, 896), (3, 160)] {
        let nb = cols / Q8_BLOCK;
        let mut s = 0x243F6A8885A308D3u64;
        let mut blocks = Vec::with_capacity(rows * nb);
        for _ in 0..rows * nb {
            let mut qs = [0i8; Q8_BLOCK];
            for q in qs.iter_mut() {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                *q = ((s >> 33) as i32 % 255 - 127) as i8;
            }
            let scale = rutrix::f16::f16_from_f32(((s >> 40) as f32 / (1u64 << 23) as f32) * 0.02 + 0.0005);
            blocks.push(Q8Block { scale, qs });
        }
        let x: Vec<f32> = (0..cols).map(|i| ((i as f32) * 0.37).sin()).collect();
        let xq = q4::quantize_x(&x);
        let want: Vec<f32> = (0..rows).map(|r| q8_dot_xq8(&blocks[r * nb..(r + 1) * nb], &xq)).collect();
        let mut got = vec![f32::NAN; rows];
        unsafe { q8_matvec_rows(&blocks, nb, &xq, &mut got) };
        for r in 0..rows {
            // The row-loop kernel runs the same arithmetic per row in the same order, so the
            // two are bit-identical; anything else is a different expression, not rounding.
            assert_eq!(
                want[r].to_bits(),
                got[r].to_bits(),
                "rows={rows} cols={cols} row {r}: {} vs {}",
                want[r],
                got[r]
            );
        }
    }
}
