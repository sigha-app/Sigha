//! A 4-bit weight format and the dot products a quantized LLM matvec needs.
//!
//! Block layout, 32 weights per block: GGUF's Q4_0 exactly, 18 bytes per block, so a
//! Q4_0 GGUF payload copies into memory unchanged and a decode step streams 11% fewer
//! bytes than the f32-scale layout this crate started with:
//!
//! ```text
//! scale: f16      one scale per block (converted to f32 inside the kernels: exact)
//! qs:    16 bytes low nibble  = q[i]      for i in 0..16
//!                 high nibble = q[i + 16] for i in 0..16
//! value(x) = (q - 8) * scale,   q in 0..15  =>  q - 8 in -8..7
//! ```
//!
//! Differences from llama.cpp Q4_0, on purpose:
//!   * no per-block minimum / offset (that is Q4_1 and friends);
//!   * quantize uses `scale = max|x| / 7`, so the extreme value lands exactly on +/-7.
//!
//! Everything here is checked against dequantized f32 arithmetic in `tests/kernels.rs`.

use std::arch::x86_64::*;

/// Weights per block.
pub const Q4_BLOCK: usize = 32;
/// Bytes per block: 2 for the f16 scale + 16 packed nibbles.
pub const Q4_BLOCK_BYTES: usize = 18;

/// One block of 32 four-bit weights sharing a scale. The scale is kept as IEEE half,
/// the bytes GGUF stores; kernels convert it with [`crate::f16::f16_to_f32`] (exact)
/// where they use it.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Q4Block {
    pub scale: u16,
    pub qs: [u8; 16],
}

impl Q4Block {
    pub const ZERO: Q4Block = Q4Block { scale: 0, qs: [0x88; 16] }; // q = 8 everywhere => value 0

    /// The block's scale as f32. f16 -> f32 is exact, so this is the value, widened.
    #[inline]
    pub fn scale_f32(&self) -> f32 {
        crate::f16::f16_to_f32(self.scale)
    }
}

/// Quantize f32 weights. `x.len()` must be a multiple of [`Q4_BLOCK`].
pub fn quantize(x: &[f32]) -> Vec<Q4Block> {
    assert!(
        x.len() % Q4_BLOCK == 0,
        "quantize: length {} is not a multiple of {Q4_BLOCK}",
        x.len()
    );
    let mut out = Vec::with_capacity(x.len() / Q4_BLOCK);
    for blk in x.as_chunks::<Q4_BLOCK>().0 {
        let mut amax = 0.0f32;
        for &v in blk {
            amax = amax.max(v.abs());
        }
        // the stored scale is f16: round first, then quantize against the value that
        // will actually be stored, so the rounding never adds to the quantization error
        // The stored scale is f16, whose largest finite value is 65504. An f32 scale
        // beyond that converted to +inf, and 0 * inf made the whole block NaN.
        let scale_h = if amax == 0.0 {
            0
        } else {
            crate::f16::f16_from_f32((amax / 7.0).min(crate::f16::F16_MAX))
        };
        let scale = crate::f16::f16_to_f32(scale_h);
        let mut q = [8i8; Q4_BLOCK];
        if scale != 0.0 {
            for (i, &v) in blk.iter().enumerate() {
                q[i] = (v / scale).round().clamp(-8.0, 7.0) as i8;
            }
        }
        // store q + 8 so every nibble is 0..15 and decodes back as (nibble - 8)
        let mut qs = [0u8; 16];
        for j in 0..16 {
            let lo = (q[j] + 8) as u8 & 0x0F;
            let hi = (q[j + 16] + 8) as u8 & 0x0F;
            qs[j] = lo | (hi << 4);
        }
        out.push(Q4Block { scale: scale_h, qs });
    }
    out
}

/// Expand blocks back to f32. Length is `blocks.len() * 32`.
pub fn dequantize(blocks: &[Q4Block]) -> Vec<f32> {
    let mut out = Vec::with_capacity(blocks.len() * Q4_BLOCK);
    for blk in blocks {
        let scale = blk.scale_f32();
        let mut vals = [0.0f32; Q4_BLOCK];
        for j in 0..16 {
            let lo = (blk.qs[j] & 0x0F) as i32 - 8;
            let hi = (blk.qs[j] >> 4) as i32 - 8;
            vals[j] = lo as f32 * scale;
            vals[j + 16] = hi as f32 * scale;
        }
        out.extend_from_slice(&vals);
    }
    out
}

/// `sum_i dequant(w_i) * x_i`, scalar. `x.len()` must be `blocks.len() * 32`.
pub fn dot_scalar(blocks: &[Q4Block], x: &[f32]) -> f32 {
    assert_eq!(x.len(), blocks.len() * Q4_BLOCK, "dot: x length must match blocks");
    let mut acc = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let xb = &x[bi * Q4_BLOCK..(bi + 1) * Q4_BLOCK];
        let mut s = 0.0f32;
        for j in 0..16 {
            let lo = (blk.qs[j] & 0x0F) as i32 - 8;
            let hi = (blk.qs[j] >> 4) as i32 - 8;
            s += lo as f32 * xb[j] + hi as f32 * xb[j + 16];
        }
        acc += s * blk.scale_f32();
    }
    acc
}

#[inline]
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn hsum_ps(v: __m256) -> f32 {
    let mut t = [0.0f32; 8];
    _mm256_storeu_ps(t.as_mut_ptr(), v);
    t.iter().sum()
}

/// `sum_i dequant(w_i) * x_i` with AVX2/FMA: one block per iteration, 32 weights at a time.
///
/// Panics if the CPU does not report avx2+fma.
pub fn dot_avx2(blocks: &[Q4Block], x: &[f32]) -> f32 {
    assert!(crate::gemm::avx2_available(), "AVX2+FMA not available on this CPU");
    assert_eq!(x.len(), blocks.len() * Q4_BLOCK, "dot: x length must match blocks");
    unsafe { dot_avx2_unchecked(blocks, x) }
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_avx2_unchecked(blocks: &[Q4Block], x: &[f32]) -> f32 {
    let nib = _mm_set1_epi8(0x0F);
    let eight = _mm_set1_epi8(8);
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    let mut acc2 = _mm256_setzero_ps();
    let mut acc3 = _mm256_setzero_ps();
    for (bi, blk) in blocks.iter().enumerate() {
        // 16 packed bytes -> 32 signed i8 in weight order (q[i], q[i+16] layout).
        let raw = _mm_loadu_si128(blk.qs.as_ptr() as *const __m128i);
        let lo = _mm_sub_epi8(_mm_and_si128(raw, nib), eight);
        let hi = _mm_sub_epi8(_mm_and_si128(_mm_srli_epi16(raw, 4), nib), eight);
        let q8 = _mm256_set_m128i(hi, lo);

        let xp = x.as_ptr().add(bi * Q4_BLOCK);
        let q0 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm256_castsi256_si128(q8)));
        let q1 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128(_mm256_castsi256_si128(q8), 8)));
        let q2 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm256_extracti128_si256(q8, 1)));
        let q3 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128(_mm256_extracti128_si256(q8, 1), 8)));

        let s = _mm256_cvtph_ps(_mm_set1_epi16(blk.scale as i16));
        acc0 = _mm256_fmadd_ps(_mm256_mul_ps(q0, s), _mm256_loadu_ps(xp), acc0);
        acc1 = _mm256_fmadd_ps(_mm256_mul_ps(q1, s), _mm256_loadu_ps(xp.add(8)), acc1);
        acc2 = _mm256_fmadd_ps(_mm256_mul_ps(q2, s), _mm256_loadu_ps(xp.add(16)), acc2);
        acc3 = _mm256_fmadd_ps(_mm256_mul_ps(q3, s), _mm256_loadu_ps(xp.add(24)), acc3);
    }
    hsum_ps(_mm256_add_ps(_mm256_add_ps(acc0, acc1), _mm256_add_ps(acc2, acc3)))
}

/// Dot product with the best kernel this CPU supports.
pub fn dot(blocks: &[Q4Block], x: &[f32]) -> f32 {
    if crate::gemm::avx2_available() {
        dot_avx2(blocks, x)
    } else {
        dot_scalar(blocks, x)
    }
}

/// Blocks per row for a row of `ncols` weights.
pub fn blocks_per_row(ncols: usize) -> usize {
    assert!(ncols % Q4_BLOCK == 0, "ncols must be a multiple of {Q4_BLOCK}");
    ncols / Q4_BLOCK
}

/// Expand `blocks` into `out` (length `blocks.len() * 32`), contiguous per block. This is
/// the hot decode of the prefill GEMM's B-panel packing: unlike [`dequantize`] it writes
/// into a caller buffer (no allocation) and uses AVX2 when this CPU has it.
pub fn dequant_blocks_into(blocks: &[Q4Block], out: &mut [f32]) {
    assert_eq!(out.len(), blocks.len() * Q4_BLOCK, "dequant_blocks_into: out length");
    if crate::gemm::avx2_available() {
        unsafe { dequant_blocks_avx2(blocks, out) }
    } else {
        for (bi, blk) in blocks.iter().enumerate() {
            let scale = blk.scale_f32();
            let o = &mut out[bi * Q4_BLOCK..(bi + 1) * Q4_BLOCK];
            for j in 0..16 {
                o[j] = ((blk.qs[j] & 0x0F) as i32 - 8) as f32 * scale;
                o[j + 16] = ((blk.qs[j] >> 4) as i32 - 8) as f32 * scale;
            }
        }
    }
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dequant_blocks_avx2(blocks: &[Q4Block], out: &mut [f32]) {
    let nib = _mm_set1_epi8(0x0F);
    let eight = _mm_set1_epi8(8);
    for (bi, blk) in blocks.iter().enumerate() {
        let raw = _mm_loadu_si128(blk.qs.as_ptr() as *const __m128i);
        let lo = _mm_sub_epi8(_mm_and_si128(raw, nib), eight); // w[0..16]
        let hi = _mm_sub_epi8(_mm_and_si128(_mm_srli_epi16(raw, 4), nib), eight); // w[16..32]
        let s = _mm256_cvtph_ps(_mm_set1_epi16(blk.scale as i16));
        let o = out.as_mut_ptr().add(bi * Q4_BLOCK);
        let f0 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(lo)), s);
        let f1 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128(lo, 8))), s);
        let f2 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(hi)), s);
        let f3 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128(hi, 8))), s);
        _mm256_storeu_ps(o, f0);
        _mm256_storeu_ps(o.add(8), f1);
        _mm256_storeu_ps(o.add(16), f2);
        _mm256_storeu_ps(o.add(24), f3);
    }
}

// ---------------------------------------------------------------- integer Q4 x Q8 dot
//
// The decode matvec above widens every weight nibble to f32 and multiplies by an f32
// scale per block. The integer path quantizes the *activation* once per matvec (to Q8,
// 32 values + scale per block, same shape as the weights) and then computes
//
//   sum_i dequant(w_i) * x_i  ~=  dw * dx * sum_i (u_i - 8) * qx_i
//                               = dw * dx * (sum_i u_i * qx_i  -  8 * sum_i qx_i)
//
// where u_i is the raw nibble (0..15, unsigned) and qx_i the signed 8-bit activation.
// `sum u*qx` is two `_mm256_maddubs_epi16` + one `_mm256_madd_epi16` for 32 weights, and
// the `-8 * sum qx` correction is precomputed at quantization time. That is the same
// trick llama.cpp's Q4_0 x Q8_0 kernel uses, and it is why this dot needs no f32 converts
// in the inner loop. The cost is a small quantization error on the activation, checked
// against the f32 dot in the tests and against logits/PPL in the run.

/// An f32 activation vector quantized to Q8 blocks (32 i8 + scale per block), plus the
/// per-block correction term the Q4 offset needs. Built once per matvec.
pub struct XQ8 {
    /// The same values as `qs`, widened once per activation. The Q8 kernel's weight side
    /// needs `vpmovsxbw` anyway; without this the activation pays for one per block too.
    pub qs16: Vec<i16>,
    pub qs: Vec<i8>,
    pub scales: Vec<f32>,
    /// `-8 * sum(qs of block)`, as f32 (exact: |sum| <= 32*127).
    pub corr: Vec<f32>,
}

impl XQ8 {
    /// An empty scratch, ready for [`quantize_x_into`]. Decode keeps one of these alive
    /// for the whole session so the per-matvec quantization never touches the heap.
    pub fn new() -> XQ8 {
        XQ8 { qs: Vec::new(), qs16: Vec::new(), scales: Vec::new(), corr: Vec::new() }
    }

    /// Expand the quantized activation back to f32 (`qs[i] * scales[i / 32]`). Only the
    /// F32-weight fallback needs this: it has no integer kernel to consume the blocks.
    pub fn dequantize(&self) -> Vec<f32> {
        assert_eq!(self.scales.len() * Q4_BLOCK, self.qs.len(), "dequantize: block count");
        let mut out = vec![0.0f32; self.qs.len()];
        for (i, &q) in self.qs.iter().enumerate() {
            out[i] = q as f32 * self.scales[i / Q4_BLOCK];
        }
        out
    }
}

impl Default for XQ8 {
    fn default() -> XQ8 {
        XQ8::new()
    }
}

/// Quantize an activation vector. `x.len()` must be a multiple of 32 (true for every
/// Q4/Q8 weight row in a GGUF: `cols % 32 == 0` is asserted at load).
pub fn quantize_x(x: &[f32]) -> XQ8 {
    let mut out = XQ8::new();
    quantize_x_into(x, &mut out);
    out
}

/// [`quantize_x`] into a caller-owned scratch: no allocation once `out` has the capacity.
/// The values written are identical to [`quantize_x`]; the AVX2 path is bit-identical to
/// the scalar one (checked in `tests/kernels.rs`).
pub fn quantize_x_into(x: &[f32], out: &mut XQ8) {
    assert!(x.len() % Q4_BLOCK == 0, "quantize_x: length {} not a multiple of 32", x.len());
    let nb = x.len() / Q4_BLOCK;
    out.qs.clear();
    out.scales.clear();
    out.corr.clear();
    out.qs.resize(x.len(), 0i8);
    out.qs16.clear();
    out.scales.resize(nb, 0.0f32);
    out.corr.resize(nb, 0.0f32);
    if crate::gemm::avx2_available() {
        unsafe { quantize_x_avx2(x, out) }
    } else {
        quantize_x_scalar(x, out);
    }
    out.qs16.clear();
    out.qs16.extend(out.qs.iter().map(|&v| v as i16));
}

fn quantize_x_scalar(x: &[f32], out: &mut XQ8) {
    for (bi, blk) in x.as_chunks::<Q4_BLOCK>().0.iter().enumerate() {
        let mut amax = 0.0f32;
        for &v in blk {
            amax = amax.max(v.abs());
        }
        let d = if amax == 0.0 { 1.0 } else { amax / 127.0 };
        let mut s = 0i32;
        for (j, &v) in blk.iter().enumerate() {
            let q = (v / d).round().clamp(-127.0, 127.0) as i8;
            out.qs[bi * Q4_BLOCK + j] = if amax == 0.0 { 0 } else { q };
            s += out.qs[bi * Q4_BLOCK + j] as i32;
        }
        out.scales[bi] = if amax == 0.0 { 0.0 } else { d };
        out.corr[bi] = -8.0 * s as f32;
    }
}

/// AVX2 quantizer, bit-identical to [`quantize_x_scalar`]:
/// * amax: max of |v| is exact under any reduction order, so the vector tree matches the
///   scalar left-to-right max;
/// * each q is the same IEEE divide `v / d` followed by round-half-away-from-zero. Rust's
///   `f32::round` is half-away; `_MM_FROUND_TO_NEAREST_INT` is half-to-even, so the
///   rounding is `trunc(v/d + copysign(0.5, v/d))`, which equals `round` for every value
///   in play (|v/d| <= 127 + eps, well inside the exactly-representable range);
/// * the correction sum is integer addition: associative, so the tree sum is exact too.
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn quantize_x_avx2(x: &[f32], out: &mut XQ8) {
    let sign = _mm256_set1_ps(-0.0);
    let half = _mm256_set1_ps(0.5);
    let lo_c = _mm256_set1_ps(-127.0);
    let hi_c = _mm256_set1_ps(127.0);
    for (bi, blk) in x.as_chunks::<Q4_BLOCK>().0.iter().enumerate() {
        let v0 = _mm256_loadu_ps(blk.as_ptr());
        let v1 = _mm256_loadu_ps(blk.as_ptr().add(8));
        let v2 = _mm256_loadu_ps(blk.as_ptr().add(16));
        let v3 = _mm256_loadu_ps(blk.as_ptr().add(24));
        let a0 = _mm256_andnot_ps(sign, v0);
        let a1 = _mm256_andnot_ps(sign, v1);
        let a2 = _mm256_andnot_ps(sign, v2);
        let a3 = _mm256_andnot_ps(sign, v3);
        let m = _mm256_max_ps(_mm256_max_ps(a0, a1), _mm256_max_ps(a2, a3));
        // exact max reduce (max is order-independent, no rounding)
        let m = _mm_max_ps(_mm256_castps256_ps128(m), _mm256_extractf128_ps(m, 1));
        let m = _mm_max_ps(m, _mm_movehl_ps(m, m));
        let m = _mm_max_ss(m, _mm_shuffle_ps(m, m, 1));
        let amax = _mm_cvtss_f32(m);
        if amax == 0.0 {
            // qs already zeroed by resize; scale 0 and corr 0
            out.scales[bi] = 0.0;
            out.corr[bi] = -8.0 * 0.0f32;
            continue;
        }
        if !amax.is_finite() {
            // `max` ignores a NaN in the scalar path but `_mm256_max_ps` propagates one,
            // so a block holding a NaN or an inf would quantize differently here than in
            // `quantize_x_scalar`. Hand that block to the scalar code.
            let mut s32 = 0i32;
            for (j, &v) in blk.iter().enumerate() {
                let q = if amax == 0.0 { 0.0 } else { (v / (amax / 127.0)).round().clamp(-127.0, 127.0) };
                let q = if q.is_nan() { 0 } else { q as i8 };
                out.qs[bi * Q4_BLOCK + j] = q;
                s32 += q as i32;
            }
            out.scales[bi] = amax / 127.0;
            out.corr[bi] = -8.0 * s32 as f32;
            continue;
        }
        let d = amax / 127.0;
        let dv = _mm256_set1_ps(d);
        let qf = |v: __m256| -> __m256i {
            let q = _mm256_div_ps(v, dv);
            // round half away from zero, exactly like f32::round: truncate, then move by
            // one where the fraction reaches a half. `trunc(q + copysign(0.5, q))` is not
            // the same function: the addition rounds, so values just under a half could
            // step up and the AVX2 codes diverged from the scalar ones.
            let t = _mm256_round_ps(q, _MM_FROUND_TO_ZERO);
            let f = _mm256_sub_ps(q, t);
            let up = _mm256_cmp_ps(f, half, _CMP_GE_OQ);
            let down = _mm256_cmp_ps(f, _mm256_sub_ps(_mm256_setzero_ps(), half), _CMP_LE_OQ);
            let one = _mm256_set1_ps(1.0);
            let adj = _mm256_sub_ps(_mm256_and_ps(up, one), _mm256_and_ps(down, one));
            let q = _mm256_add_ps(t, adj);
            let q = _mm256_min_ps(_mm256_max_ps(q, lo_c), hi_c);
            _mm256_cvtps_epi32(q) // values are already integral: conversion mode irrelevant
        };
        let q0 = qf(v0);
        let q1 = qf(v1);
        let q2 = qf(v2);
        let q3 = qf(v3);
        // pack 32 x i32 -> 32 x i8 (i32 -> i16 saturating is exact in -127..127)
        let p01 = _mm256_packs_epi32(q0, q1); // per-lane interleave: [q0 lo, q1 lo | q0 hi, q1 hi]
        let p23 = _mm256_packs_epi32(q2, q3);
        let pb = _mm256_packs_epi16(p01, p23); // i16 -> i8, exact in -127..127
        // undo the lane interleave of the two packs
        let bytes = _mm256_permutevar8x32_epi32(pb, _mm256_setr_epi32(0, 4, 1, 5, 2, 6, 3, 7));
        _mm256_storeu_si256(out.qs.as_mut_ptr().add(bi * Q4_BLOCK) as *mut __m256i, bytes);
        // integer sum of the block (associative: tree order is exact)
        let s32 = _mm256_add_epi32(_mm256_add_epi32(q0, q1), _mm256_add_epi32(q2, q3));
        let s = _mm_add_epi32(_mm256_castsi256_si128(s32), _mm256_extracti128_si256(s32, 1));
        let s = _mm_add_epi32(s, _mm_srli_si128(s, 8));
        let s = _mm_add_epi32(s, _mm_srli_si128(s, 4));
        let s = _mm_cvtsi128_si32(s);
        out.scales[bi] = d;
        out.corr[bi] = -8.0 * s as f32;
    }
}

/// Integer dot, scalar: `sum_i dequant(w_i) * x_i` with `xq = quantize_x(x)`.
pub fn dot_q4xq8_scalar(blocks: &[Q4Block], xq: &XQ8) -> f32 {
    assert_eq!(xq.scales.len(), blocks.len(), "dot_q4xq8: block count mismatch");
    // qs and corr are indexed per block: checking only the scales let a short buffer
    // read past the end (the AVX2 path did it with raw loads, which is UB).
    assert_eq!(xq.qs.len(), blocks.len() * Q4_BLOCK, "dot_q4xq8: qs length mismatch");
    assert_eq!(xq.corr.len(), blocks.len(), "dot_q4xq8: corr length mismatch");
    let mut acc = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let xb = &xq.qs[bi * Q4_BLOCK..(bi + 1) * Q4_BLOCK];
        let mut s = 0i32;
        for j in 0..16 {
            s += (blk.qs[j] & 0x0F) as i32 * xb[j] as i32;
            s += (blk.qs[j] >> 4) as i32 * xb[j + 16] as i32;
        }
        acc += blk.scale_f32() * xq.scales[bi] * (s as f32 + xq.corr[bi]);
    }
    acc
}

/// Integer dot with AVX2: two Q4 blocks (64 weights) per iteration. Panics without avx2.
pub fn dot_q4xq8_avx2(blocks: &[Q4Block], xq: &XQ8) -> f32 {
    assert!(crate::gemm::avx2_available(), "AVX2+FMA not available on this CPU");
    assert_eq!(xq.scales.len(), blocks.len(), "dot_q4xq8: block count mismatch");
    assert_eq!(xq.qs.len(), blocks.len() * Q4_BLOCK, "dot_q4xq8: qs length mismatch");
    assert_eq!(xq.corr.len(), blocks.len(), "dot_q4xq8: corr length mismatch");
    unsafe { dot_q4xq8_avx2_unchecked(blocks, xq) }
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_q4xq8_avx2_unchecked(blocks: &[Q4Block], xq: &XQ8) -> f32 {
    // Per block: nibbles -> signed i8 (w - 8), then maddubs(|w|, sign(x, w)) -> i16 pairs,
    // madd with ones -> 8 x i32, convert and FMA into a f32 vector accumulator scaled by
    // dw * dx. No horizontal adds and no correction term in the loop; one hsum at the end.
    let nib = _mm256_set1_epi8(0x0F);
    let eight = _mm256_set1_epi8(8);
    let ones16 = _mm256_set1_epi16(1);
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    let nb = blocks.len();
    let bp = blocks.as_ptr();
    let xp = xq.qs.as_ptr();
    let sp = xq.scales.as_ptr();
    let mut bi = 0;
    macro_rules! blk {
        ($i:expr, $d:expr, $acc:ident) => {{
            let b = &*bp.add($i);
            let raw = _mm_loadu_si128(b.qs.as_ptr() as *const __m128i);
            let w = _mm256_set_m128i(_mm_srli_epi16(raw, 4), raw);
            let w = _mm256_sub_epi8(_mm256_and_si256(w, nib), eight);
            let x = _mm256_loadu_si256(xp.add($i * Q4_BLOCK) as *const __m256i);
            let prod = _mm256_maddubs_epi16(_mm256_sign_epi8(w, w), _mm256_sign_epi8(x, w));
            let s32 = _mm256_madd_epi16(prod, ones16);
            $acc = _mm256_fmadd_ps(_mm256_broadcastss_ps($d), _mm256_cvtepi32_ps(s32), $acc);
        }};
    }
    // four blocks per iteration: the four f16 scales convert in one vcvtph2ps and multiply
    // the four activation scales in one op, instead of one scalar convert per block
    while bi + 4 <= nb {
        let ws = _mm_cvtph_ps(_mm_set_epi16(
            0, 0, 0, 0,
            (*bp.add(bi + 3)).scale as i16,
            (*bp.add(bi + 2)).scale as i16,
            (*bp.add(bi + 1)).scale as i16,
            (*bp.add(bi)).scale as i16,
        ));
        let d4 = _mm_mul_ps(ws, _mm_loadu_ps(sp.add(bi)));
        blk!(bi, d4, acc0);
        blk!(bi + 1, _mm_shuffle_ps(d4, d4, 0x55), acc1);
        blk!(bi + 2, _mm_shuffle_ps(d4, d4, 0xAA), acc0);
        blk!(bi + 3, _mm_shuffle_ps(d4, d4, 0xFF), acc1);
        bi += 4;
    }
    while bi < nb {
        let d = _mm_set1_ps(crate::f16::hw((*bp.add(bi)).scale) * *sp.add(bi));
        blk!(bi, d, acc0);
        bi += 1;
    }
    hsum_ps(_mm256_add_ps(acc0, acc1))
}


/// R rows against one quantized activation at once: the activation block is loaded once
/// and R independent weight streams are in flight, with a software prefetch ahead of each.
/// Same arithmetic per row as [`dot_q4xq8_avx2_unchecked`] (only the f32 summation order
/// of the 8 lanes differs), so results match to rounding.
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_q4xq8_rows_avx2<const R: usize, const PF: bool>(
    rows: *const Q4Block,
    bpr: usize,
    xq: &XQ8,
    out: &mut [f32; R],
) {
    let nib = _mm256_set1_epi8(0x0F);
    let eight = _mm256_set1_epi8(8);
    let ones16 = _mm256_set1_epi16(1);
    let mut acc = [_mm256_setzero_ps(); R];
    let xp = xq.qs.as_ptr();
    let sp = xq.scales.as_ptr();
    for i in 0..bpr {
        let x = _mm256_loadu_si256(xp.add(i * Q4_BLOCK) as *const __m256i);
        let xs = *sp.add(i);
        for r in 0..R {
            let b = rows.add(r * bpr + i);
            if PF && (i & 3) == 0 {
                _mm_prefetch(b.add(28) as *const i8, _MM_HINT_T0);
            }
            let raw = _mm_loadu_si128((*b).qs.as_ptr() as *const __m128i);
            let w = _mm256_set_m128i(_mm_srli_epi16(raw, 4), raw);
            let w = _mm256_sub_epi8(_mm256_and_si256(w, nib), eight);
            let prod = _mm256_maddubs_epi16(_mm256_sign_epi8(w, w), _mm256_sign_epi8(x, w));
            let s32 = _mm256_madd_epi16(prod, ones16);
            let d = _mm_cvtss_f32(_mm_cvtph_ps(_mm_cvtsi32_si128((*b).scale as i32))) * xs;
            acc[r] = _mm256_fmadd_ps(_mm256_set1_ps(d), _mm256_cvtepi32_ps(s32), acc[r]);
        }
    }
    for r in 0..R {
        out[r] = hsum_ps(acc[r]);
    }
}

/// `out.len()` rows (a multiple of nothing in particular) of a Q4 matrix against `xq`,
/// `group` rows at a time (1, 2 or 4), `prefetch` on or off. Used by the decode matvec and by
/// the `abdot` command that compares the variants on the same data in one process.
pub fn dot_rows_q4xq8(weights: &[Q4Block], bpr: usize, xq: &XQ8, out: &mut [f32], group: usize, prefetch: bool) {
    assert_eq!(weights.len(), out.len() * bpr);
    if !crate::gemm::avx2_available() {
        for (r, o) in out.iter_mut().enumerate() {
            *o = dot_q4xq8_scalar(&weights[r * bpr..(r + 1) * bpr], xq);
        }
        return;
    }
    assert!(xq.qs.len() >= bpr * Q4_BLOCK && xq.scales.len() >= bpr);
    let n = out.len();
    let mut r = 0;
    // SAFETY: AVX2/FMA/F16C verified above; every row pointer stays inside `weights`.
    unsafe {
        macro_rules! go {
            ($g:literal, $pf:literal) => {
                while r + $g <= n {
                    let mut o = [0.0f32; $g];
                    dot_q4xq8_rows_avx2::<$g, $pf>(weights.as_ptr().add(r * bpr), bpr, xq, &mut o);
                    out[r..r + $g].copy_from_slice(&o);
                    r += $g;
                }
            };
        }
        match (group, prefetch) {
            (4, true) => go!(4, true),
            (4, false) => go!(4, false),
            (2, true) => go!(2, true),
            (2, false) => go!(2, false),
            (_, true) => go!(1, true),
            (_, false) => go!(1, false),
        }
        while r < n {
            out[r] = dot_q4xq8_avx2(&weights[r * bpr..(r + 1) * bpr], xq);
            r += 1;
        }
    }
}


// ---- 4-row interleaved ("repacked") Q4 layout and its decode kernel -------------------------
//
// Decode reads every weight once, so the layout can be chosen for the kernel. Four rows are
// stored together: per block index, one 64-byte cache line holding the 16 nibble bytes of
// rows 0,1,2,3 back to back (two ymm loads, aligned, never split across lines), and the four
// f16 scales in a separate array. The kernel then
//   * uses the nibbles unsigned (0..15) against the signed activation with one maddubs per
//     16 weights, and removes the "-8" with an integer correction `8 * sum(x)` computed once per
//     block and shared by all four rows (no per-row subtract, no sign_epi8),
//   * loads the activation block once for four rows (broadcast loads),
//   * converts the four weight scales with one vcvtph2ps per block.
// The arithmetic is the same integer dot as [`dot_q4xq8_avx2`]: the i32 sums are identical, only
// the order of the final f32 summation differs (rounding level).

/// One cache line: rows 0..3 of one block, 16 packed nibble bytes each.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct Q4Line(pub [u8; 64]);

/// A Q4 matrix repacked in groups of four rows. Rows past the last full group are not stored
/// (callers use the plain blocks for them).
pub struct Q4Rep4 {
    pub lines: Vec<Q4Line>,
    pub scales: Vec<[u16; 4]>,
    pub groups: usize,
    pub bpr: usize,
}

/// Repack `blocks` (row-major, `bpr` blocks per row) into 4-row groups.
impl Q4Rep4 {
    /// The bytes this copy costs on top of the blocks it was built from: one 64-byte line per
    /// (group, block column), and the four rows' scales beside it. It is a second copy of the
    /// weights, not a view of them.
    pub fn nbytes(&self) -> usize {
        self.lines.len() * std::mem::size_of::<Q4Line>()
            + self.scales.len() * std::mem::size_of::<[u16; 4]>()
    }
}

pub fn repack4(blocks: &[Q4Block], bpr: usize) -> Q4Rep4 {
    assert!(bpr > 0 && blocks.len() % bpr == 0, "repack4: blocks must be whole rows");
    let rows = blocks.len() / bpr;
    let groups = rows / 4;
    let mut lines = Vec::with_capacity(groups * bpr);
    let mut scales = Vec::with_capacity(groups * bpr);
    for g in 0..groups {
        for b in 0..bpr {
            let mut l = [0u8; 64];
            let mut sc = [0u16; 4];
            for r in 0..4 {
                let blk = &blocks[(g * 4 + r) * bpr + b];
                l[r * 16..r * 16 + 16].copy_from_slice(&blk.qs);
                sc[r] = blk.scale;
            }
            lines.push(Q4Line(l));
            scales.push(sc);
        }
    }
    Q4Rep4 { lines, scales, groups, bpr }
}

/// Four rows of Q8_0, interleaved by block so the decode matvec can hold one activation
/// block in registers and spend it on four rows.
///
/// The single-row Q8 kernel loads 32 weight bytes, splits them into two 16-value halves,
/// widens both and runs `vpmaddwd` against the same two activation halves. That activation
/// work is identical for every row, so a group of four rows costs one activation load per
/// block instead of four: the repack is what buys the bandwidth, not a different sum.
#[derive(Clone, Debug)]
pub struct Q8Rep4 {
    /// One line per (group, block column): the four rows' 32 bytes each, side by side.
    pub lines: Vec<[i8; 128]>,
    /// The four rows' block scales, kept as the file's f16 bits.
    pub scales: Vec<[u16; 4]>,
    pub groups: usize,
    pub bpr: usize,
}

impl Q8Rep4 {
    /// The bytes this copy costs on top of the blocks it was built from: one 128-byte line per
    /// (group, block column) and the four rows' scales beside it.
    pub fn nbytes(&self) -> usize {
        self.lines.len() * std::mem::size_of::<[i8; 128]>()
            + self.scales.len() * std::mem::size_of::<[u16; 4]>()
    }
}

/// Repack `blocks` (row-major, `bpr` blocks per row) into groups of four rows.
pub fn repack4_q8(blocks: &[crate::quant::Q8Block], bpr: usize) -> Q8Rep4 {
    assert!(bpr > 0 && blocks.len() % bpr == 0, "repack4_q8: blocks must be whole rows");
    let rows = blocks.len() / bpr;
    let groups = rows / 4;
    let mut lines = Vec::with_capacity(groups * bpr);
    let mut scales = Vec::with_capacity(groups * bpr);
    for g in 0..groups {
        for b in 0..bpr {
            let mut line = [0i8; 128];
            let mut sc = [0u16; 4];
            for r in 0..4 {
                let blk = &blocks[(g * 4 + r) * bpr + b];
                line[r * 32..r * 32 + 32].copy_from_slice(&blk.qs);
                sc[r] = blk.scale;
            }
            lines.push(line);
            scales.push(sc);
        }
    }
    Q8Rep4 { lines, scales, groups, bpr }
}

/// Four rows of the Q8 matvec, with the activation loaded once per block.
///
/// The arithmetic per row is the one `q8_matvec_rows` does, in the same order and with the
/// same pairing of blocks into two accumulators, so the two paths produce the same bits
/// and not merely the same value to within a rounding.
#[target_feature(enable = "avx2,fma,f16c")]
pub unsafe fn dot_group_rep4_q8(rep: &Q8Rep4, g: usize, xq: &XQ8, out: &mut [f32; 4]) {
    let bpr = rep.bpr;
    let base = g * bpr;
    let xp = xq.qs16.as_ptr();
    let mut acc = [[_mm256_setzero_ps(); 2]; 4];
    let mut bi = 0;
    while bi + 2 <= bpr {
        let sc0 = rep.scales[base + bi];
        let sc1 = rep.scales[base + bi + 1];
        let x0 = _mm256_loadu_si256(xp.add(bi * 32) as *const __m256i);
        let x0h = _mm256_loadu_si256(xp.add(bi * 32 + 16) as *const __m256i);
        let x1 = _mm256_loadu_si256(xp.add((bi + 1) * 32) as *const __m256i);
        let x1h = _mm256_loadu_si256(xp.add((bi + 1) * 32 + 16) as *const __m256i);
        for r in 0..4 {
            let l0 = &rep.lines[base + bi][r * 32..r * 32 + 32];
            let l1 = &rep.lines[base + bi + 1][r * 32..r * 32 + 32];
            let w0 = _mm256_loadu_si256(l0.as_ptr() as *const __m256i);
            let w1 = _mm256_loadu_si256(l1.as_ptr() as *const __m256i);
            let s0 = _mm256_add_epi32(
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w0)), x0),
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w0, 1)), x0h),
            );
            let s1 = _mm256_add_epi32(
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w1)), x1),
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w1, 1)), x1h),
            );
            acc[r][0] = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(s0),
                _mm256_set1_ps(crate::f16::hw(sc0[r]) * xq.scales[bi]),
                acc[r][0],
            );
            acc[r][1] = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(s1),
                _mm256_set1_ps(crate::f16::hw(sc1[r]) * xq.scales[bi + 1]),
                acc[r][1],
            );
        }
        bi += 2;
    }
    if bi < bpr {
        let sc0 = rep.scales[base + bi];
        let x0 = _mm256_loadu_si256(xp.add(bi * 32) as *const __m256i);
        let x0h = _mm256_loadu_si256(xp.add(bi * 32 + 16) as *const __m256i);
        for r in 0..4 {
            let l0 = &rep.lines[base + bi][r * 32..r * 32 + 32];
            let w0 = _mm256_loadu_si256(l0.as_ptr() as *const __m256i);
            let s0 = _mm256_add_epi32(
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w0)), x0),
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w0, 1)), x0h),
            );
            acc[r][0] = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(s0),
                _mm256_set1_ps(crate::f16::hw(sc0[r]) * xq.scales[bi]),
                acc[r][0],
            );
        }
    }
    for r in 0..4 {
        out[r] = hsum_ps(_mm256_add_ps(acc[r][0], acc[r][1]));
    }
}

/// Walk the groups of four rows and write their dots.
pub unsafe fn dot_rep4_q8(rep: &Q8Rep4, g0: usize, g1: usize, xq: &XQ8, out: &mut [f32]) {
    assert_eq!(out.len(), (g1 - g0) * 4, "dot_rep4_q8: out length must be 4 per group");
    for g in g0..g1 {
        let mut v = [0f32; 4];
        dot_group_rep4_q8(rep, g, xq, &mut v);
        out[(g - g0) * 4..(g - g0) * 4 + 4].copy_from_slice(&v);
    }
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_group_rep4_avx2(rep: &Q4Rep4, g: usize, xq: &XQ8, out: &mut [f32; 4]) {
    let nib = _mm256_set1_epi8(0x0F);
    let ones8 = _mm256_set1_epi8(1);
    let ones16 = _mm256_set1_epi16(1);
    let idx01 = _mm256_setr_epi32(0, 0, 0, 0, 1, 1, 1, 1);
    let idx23 = _mm256_setr_epi32(2, 2, 2, 2, 3, 3, 3, 3);
    let bpr = rep.bpr;
    let lp = rep.lines.as_ptr().add(g * bpr);
    let sp = rep.scales.as_ptr().add(g * bpr);
    let xp = xq.qs.as_ptr();
    let xs = xq.scales.as_ptr();
    let mut a0 = _mm256_setzero_ps(); // rows 0 (low lane), 1 (high lane)
    let mut a1 = _mm256_setzero_ps(); // rows 2, 3
    macro_rules! blk {
        ($i:expr) => {{
            let i = $i;
            let line = lp.add(i) as *const __m256i;
            let v01 = _mm256_load_si256(line);
            let v23 = _mm256_load_si256(line.add(1));
            let xlo = _mm256_broadcastsi128_si256(_mm_loadu_si128(xp.add(i * Q4_BLOCK) as *const __m128i));
            let xhi = _mm256_broadcastsi128_si256(_mm_loadu_si128(xp.add(i * Q4_BLOCK + 16) as *const __m128i));
            // 8 * sum of the activation, per i32 lane (each lane covers its own 4 + 4 weights)
            let sx = _mm256_add_epi16(_mm256_maddubs_epi16(ones8, xlo), _mm256_maddubs_epi16(ones8, xhi));
            let c8 = _mm256_slli_epi32(_mm256_madd_epi16(sx, ones16), 3);
            let lo01 = _mm256_and_si256(v01, nib);
            let hi01 = _mm256_and_si256(_mm256_srli_epi16(v01, 4), nib);
            let lo23 = _mm256_and_si256(v23, nib);
            let hi23 = _mm256_and_si256(_mm256_srli_epi16(v23, 4), nib);
            let p01 = _mm256_add_epi16(_mm256_maddubs_epi16(lo01, xlo), _mm256_maddubs_epi16(hi01, xhi));
            let p23 = _mm256_add_epi16(_mm256_maddubs_epi16(lo23, xlo), _mm256_maddubs_epi16(hi23, xhi));
            let s01 = _mm256_sub_epi32(_mm256_madd_epi16(p01, ones16), c8);
            let s23 = _mm256_sub_epi32(_mm256_madd_epi16(p23, ones16), c8);
            let ws = _mm_cvtph_ps(_mm_loadl_epi64(sp.add(i) as *const __m128i));
            let d4 = _mm256_castps128_ps256(_mm_mul_ps(ws, _mm_set1_ps(*xs.add(i))));
            a0 = _mm256_fmadd_ps(_mm256_permutevar8x32_ps(d4, idx01), _mm256_cvtepi32_ps(s01), a0);
            a1 = _mm256_fmadd_ps(_mm256_permutevar8x32_ps(d4, idx23), _mm256_cvtepi32_ps(s23), a1);
        }};
    }
    for i in 0..bpr {
        blk!(i);
    }
    let h = _mm256_hadd_ps(a0, a1); // per lane: [a0 0+1, a0 2+3, a1 0+1, a1 2+3]
    let h = _mm256_hadd_ps(h, h); // low lane: [row0, row2, ..], high lane: [row1, row3, ..]
    let lo = _mm256_castps256_ps128(h);
    let hi = _mm256_extractf128_ps(h, 1);
    out[0] = _mm_cvtss_f32(lo);
    out[2] = _mm_cvtss_f32(_mm_shuffle_ps(lo, lo, 0x55));
    out[1] = _mm_cvtss_f32(hi);
    out[3] = _mm_cvtss_f32(_mm_shuffle_ps(hi, hi, 0x55));
}

/// Rows `4*g0 .. 4*g1` of a repacked matrix against `xq`: `out.len() == 4 * (g1 - g0)`.
pub fn dot_rep4(rep: &Q4Rep4, g0: usize, g1: usize, xq: &XQ8, out: &mut [f32]) {
    assert!(g0 <= g1 && g1 <= rep.groups);
    assert_eq!(out.len(), 4 * (g1 - g0));
    assert!(xq.qs.len() >= rep.bpr * Q4_BLOCK && xq.scales.len() >= rep.bpr);
    assert!(crate::gemm::avx2_available(), "dot_rep4 needs AVX2+FMA+F16C");
    for g in g0..g1 {
        let mut o = [0.0f32; 4];
        // SAFETY: AVX2/FMA/F16C verified above; g < groups and bpr blocks exist per group.
        unsafe { dot_group_rep4_avx2(rep, g, xq, &mut o) };
        out[(g - g0) * 4..(g - g0) * 4 + 4].copy_from_slice(&o);
    }
}


// ---- experimental: integer GEMM tile on the 4-row layout (prefill) ------------------------------

/// `m` activation rows quantized to Q8 per 32-block, with the `8 * sum(x)` correction per block.
pub struct ActQ8 {
    pub m: usize,
    pub k: usize,
    pub qs: Vec<i8>,
    pub scales: Vec<f32>,
    pub corr: Vec<[i32; 4]>,
}

pub fn quantize_acts(a: &[f32], m: usize, k: usize) -> ActQ8 {
    assert_eq!(a.len(), m * k);
    let nb = k / Q4_BLOCK;
    let mut out = ActQ8 { m, k, qs: Vec::with_capacity(m * k), scales: Vec::with_capacity(m * nb), corr: Vec::with_capacity(m * nb) };
    let mut x = XQ8::new();
    for r in 0..m {
        quantize_x_into(&a[r * k..(r + 1) * k], &mut x);
        out.qs.extend_from_slice(&x.qs);
        out.scales.extend_from_slice(&x.scales);
        for b in 0..nb {
            let sum: i32 = x.qs[b * Q4_BLOCK..(b + 1) * Q4_BLOCK].iter().map(|&q| q as i32).sum();
            out.corr.push([8 * sum, 0, 0, 0]);
        }
    }
    out
}

/// One 4-row weight group against activation rows `j0..j0+R`: `out[r][q]` = dot of weight row
/// `4g+q` with activation row `j0+r`.
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn gemm_group_rep4<const R: usize>(rep: &Q4Rep4, g: usize, act: &ActQ8, j0: usize, i0: usize, i1: usize, out: &mut [[f32; 4]; R]) {
    let nib = _mm256_set1_epi8(0x0F);
    let ones16 = _mm256_set1_epi16(1);
    let idx01 = _mm256_setr_epi32(0, 0, 0, 0, 1, 1, 1, 1);
    let idx23 = _mm256_setr_epi32(2, 2, 2, 2, 3, 3, 3, 3);
    let bpr = rep.bpr;
    let nb = act.k / Q4_BLOCK;
    debug_assert_eq!(nb, bpr);
    let lp = rep.lines.as_ptr().add(g * bpr);
    let sp = rep.scales.as_ptr().add(g * bpr);
    let mut a0 = [_mm256_setzero_ps(); R];
    let mut a1 = [_mm256_setzero_ps(); R];
    for i in i0..i1 {
        let line = lp.add(i) as *const __m256i;
        let v01 = _mm256_load_si256(line);
        let v23 = _mm256_load_si256(line.add(1));
        let lo01 = _mm256_and_si256(v01, nib);
        let hi01 = _mm256_and_si256(_mm256_srli_epi16(v01, 4), nib);
        let lo23 = _mm256_and_si256(v23, nib);
        let hi23 = _mm256_and_si256(_mm256_srli_epi16(v23, 4), nib);
        let ws = _mm256_castps128_ps256(_mm_cvtph_ps(_mm_loadl_epi64(sp.add(i) as *const __m128i)));
        let w01 = _mm256_permutevar8x32_ps(ws, idx01);
        let w23 = _mm256_permutevar8x32_ps(ws, idx23);
        for r in 0..R {
            let row = j0 + r;
            let xp = act.qs.as_ptr().add(row * act.k + i * Q4_BLOCK);
            let xlo = _mm256_broadcastsi128_si256(_mm_loadu_si128(xp as *const __m128i));
            let xhi = _mm256_broadcastsi128_si256(_mm_loadu_si128(xp.add(16) as *const __m128i));
            let cv = _mm256_broadcastsi128_si256(_mm_loadu_si128(act.corr.as_ptr().add(row * nb + i) as *const __m128i));
            let xs = _mm256_broadcast_ss(&*act.scales.as_ptr().add(row * nb + i));
            let p01 = _mm256_add_epi16(_mm256_maddubs_epi16(lo01, xlo), _mm256_maddubs_epi16(hi01, xhi));
            let p23 = _mm256_add_epi16(_mm256_maddubs_epi16(lo23, xlo), _mm256_maddubs_epi16(hi23, xhi));
            let s01 = _mm256_sub_epi32(_mm256_madd_epi16(p01, ones16), cv);
            let s23 = _mm256_sub_epi32(_mm256_madd_epi16(p23, ones16), cv);
            a0[r] = _mm256_fmadd_ps(w01, _mm256_mul_ps(_mm256_cvtepi32_ps(s01), xs), a0[r]);
            a1[r] = _mm256_fmadd_ps(w23, _mm256_mul_ps(_mm256_cvtepi32_ps(s23), xs), a1[r]);
        }
    }
    for r in 0..R {
        let h = _mm256_hadd_ps(a0[r], a1[r]);
        let h = _mm256_hadd_ps(h, h);
        let lo = _mm256_castps256_ps128(h);
        let hi = _mm256_extractf128_ps(h, 1);
        out[r][0] = _mm_cvtss_f32(lo);
        out[r][2] = _mm_cvtss_f32(_mm_shuffle_ps(lo, lo, 0x55));
        out[r][1] = _mm_cvtss_f32(hi);
        out[r][3] = _mm_cvtss_f32(_mm_shuffle_ps(hi, hi, 0x55));
    }
}

/// Experimental integer GEMM (single thread): `c[m x 4*groups] = act * rep^T`, `R` activation
/// rows per tile (2, 3 or 4). Used by the `abgemm` bench to decide whether it beats the f32 GEMM.
pub fn gemm_rep4_int(rep: &Q4Rep4, act: &ActQ8, c: &mut [f32], r_tile: usize) {
    let n = rep.groups * 4;
    assert_eq!(c.len(), act.m * n);
    assert!(crate::gemm::avx2_available());
    let m = act.m;
    macro_rules! run {
        ($r:literal) => {{
            let mut j = 0;
            while j + $r <= m {
                for g in 0..rep.groups {
                    let mut o = [[0.0f32; 4]; $r];
                    // SAFETY: AVX2/FMA/F16C verified; indices are in range by construction.
                    unsafe { gemm_group_rep4::<$r>(rep, g, act, j, 0, rep.bpr, &mut o) };
                    for r in 0..$r {
                        c[(j + r) * n + g * 4..(j + r) * n + g * 4 + 4].copy_from_slice(&o[r]);
                    }
                }
                j += $r;
            }
            j
        }};
    }
    let done = match r_tile {
        4 => run!(4),
        3 => run!(3),
        _ => run!(2),
    };
    for j in done..m {
        for g in 0..rep.groups {
            let mut o = [[0.0f32; 4]; 1];
            unsafe { gemm_group_rep4::<1>(rep, g, act, j, 0, rep.bpr, &mut o) };
            c[j * n + g * 4..j * n + g * 4 + 4].copy_from_slice(&o[0]);
        }
    }
}


/// Weight-row groups `g0..g1` of the integer prefill GEMM for all activation rows, accumulating
/// into `c` (`m x ldc`, row-major; the caller zeroed columns `4*g0 .. 4*g1`). Cache blocking:
/// 64 activation rows x 32 blocks of k (about 100 KB of activations) stay in L2 while the
/// groups stream by. `c_addr` is the address of `c[0]`; this call writes only its own columns.
pub fn gemm_rep4_int_groups(rep: &Q4Rep4, act: &ActQ8, c_addr: usize, ldc: usize, g0: usize, g1: usize) {
    const MB: usize = 64;
    const KB: usize = 32;
    assert!(g1 <= rep.groups && act.k / Q4_BLOCK == rep.bpr && crate::gemm::avx2_available());
    let cp = c_addr as *mut f32;
    let m = act.m;
    let mut mb = 0;
    while mb < m {
        let mend = (mb + MB).min(m);
        let mut i0 = 0;
        while i0 < rep.bpr {
            let i1 = (i0 + KB).min(rep.bpr);
            for g in g0..g1 {
                let mut j = mb;
                while j + 4 <= mend {
                    let mut o = [[0.0f32; 4]; 4];
                    // SAFETY: AVX2/FMA/F16C verified above; all indices are in range.
                    unsafe { gemm_group_rep4::<4>(rep, g, act, j, i0, i1, &mut o) };
                    for (r, row) in o.iter().enumerate() {
                        for (q, v) in row.iter().enumerate() {
                            // SAFETY: column 4g+q belongs to this caller only.
                            unsafe { *cp.add((j + r) * ldc + g * 4 + q) += *v };
                        }
                    }
                    j += 4;
                }
                while j < mend {
                    let mut o = [[0.0f32; 4]; 1];
                    unsafe { gemm_group_rep4::<1>(rep, g, act, j, i0, i1, &mut o) };
                    for (q, v) in o[0].iter().enumerate() {
                        unsafe { *cp.add(j * ldc + g * 4 + q) += *v };
                    }
                    j += 1;
                }
            }
            i0 = i1;
        }
        mb = mend;
    }
}

/// Rows per group in the decode matvec.
pub const ROWS_GROUP: usize = 1;

/// Integer dot with the best kernel this CPU supports.
///
/// **The ceiling this kernel works against, and whose it is.** A decode step reads the
/// weights once per row, so the floor here is the machine's streaming rate - and that rate is
/// not one number. The review box streams 44-57 GB/s (server memory); the owner's machine is
/// two channels at 20-25 GB/s. A rate measured on one is not a rate on the other, so every
/// number below names its machine and none of them is a property of the code.
///
/// **Q4_0 is stopped at the memory ceiling.** On the review box the repacked dot measured
/// 32.15 GB/s against 56.04 for the same bytes loaded and summed (`q4bench`, median of 3,
/// one thread): the arithmetic this kernel adds over a pure read is the nibble unpack, and
/// that is the gap. A round that rearranges this loop further has nothing left to win - the
/// next gain on Q4_0 has to come from reading fewer bytes, not from here. The same session's
/// numbers were 3x lower on a loaded box, which is why the session is named and the rate is
/// not repeated anywhere as if it were the kernel's.
pub fn dot_q4xq8(blocks: &[Q4Block], xq: &XQ8) -> f32 {
    if crate::gemm::avx2_available() {
        dot_q4xq8_avx2(blocks, xq)
    } else {
        dot_q4xq8_scalar(blocks, xq)
    }
}

/// Quantized matvec: `out[r] = dot(weights_row_r, x)` for a row-major quantized matrix.
///
/// `weights` holds `out.len() * blocks_per_row(ncols)` blocks; rows are split across
/// `threads` threads.
pub fn matvec_scalar(weights: &[Q4Block], ncols: usize, x: &[f32], out: &mut [f32], threads: usize) {
    matvec_with(dot_scalar, weights, ncols, x, out, threads)
}

/// Quantized matvec using the AVX2 dot kernel.
pub fn matvec_avx2(weights: &[Q4Block], ncols: usize, x: &[f32], out: &mut [f32], threads: usize) {
    assert!(crate::gemm::avx2_available(), "AVX2+FMA not available on this CPU");
    matvec_with(dot_avx2, weights, ncols, x, out, threads)
}

fn matvec_with(
    f: fn(&[Q4Block], &[f32]) -> f32,
    weights: &[Q4Block],
    ncols: usize,
    x: &[f32],
    out: &mut [f32],
    threads: usize,
) {
    let bpr = blocks_per_row(ncols);
    assert_eq!(x.len(), ncols, "matvec: x length must equal ncols");
    assert_eq!(weights.len(), out.len() * bpr, "matvec: weights length must be rows * blocks_per_row");
    let rows = out.len();
    if rows == 0 {
        return;
    }
    let threads = threads.max(1).min(rows);
    let rows_per = (rows + threads - 1) / threads;
    if threads == 1 {
        for r in 0..rows {
            out[r] = f(&weights[r * bpr..(r + 1) * bpr], x);
        }
        return;
    }
    std::thread::scope(|s| {
        for (t, chunk) in out.chunks_mut(rows_per).enumerate() {
            let r0 = t * rows_per;
            s.spawn(move || {
                for (i, o) in chunk.iter_mut().enumerate() {
                    let r = r0 + i;
                    *o = f(&weights[r * bpr..(r + 1) * bpr], x);
                }
            });
        }
    });
}

/// Quantized matvec on a persistent pool, integer Q4xQ8 dot (the decode path's kernel):
/// `x` is quantized to Q8 once, then each row is one integer dot.
pub fn matvec_pool_int(
    pool: &crate::pool::Pool,
    weights: &[Q4Block],
    ncols: usize,
    x: &[f32],
    out: &mut [f32],
) {
    let xq = quantize_x(x);
    let bpr = blocks_per_row(ncols);
    assert_eq!(x.len(), ncols, "matvec: x length must equal ncols");
    assert_eq!(weights.len(), out.len() * bpr, "matvec: weights length must be rows * blocks_per_row");
    let rows = out.len();
    if rows == 0 {
        return;
    }
    let t = pool.threads().min(rows);
    let rows_per = (rows + t - 1) / t;
    let out_addr = out.as_mut_ptr() as usize;
    pool.run(&|i: usize| {
        let r0 = i * rows_per;
        let r1 = ((i + 1) * rows_per).min(rows);
        if r0 < r1 {
            // SAFETY: each thread writes a disjoint row range of `out`.
            let o = unsafe { std::slice::from_raw_parts_mut((out_addr as *mut f32).add(r0), r1 - r0) };
            dot_rows_q4xq8(&weights[r0 * bpr..r1 * bpr], bpr, &xq, o, ROWS_GROUP, true);
        }
    });
}

/// Quantized matvec on a persistent [`crate::pool::Pool`] (no thread spawn per call).
/// Uses the AVX2 dot when available, otherwise the scalar dot.
pub fn matvec_pool(
    pool: &crate::pool::Pool,
    weights: &[Q4Block],
    ncols: usize,
    x: &[f32],
    out: &mut [f32],
) {
    let f: fn(&[Q4Block], &[f32]) -> f32 =
        if crate::gemm::avx2_available() { dot_avx2 } else { dot_scalar };
    let bpr = blocks_per_row(ncols);
    assert_eq!(x.len(), ncols, "matvec: x length must equal ncols");
    assert_eq!(weights.len(), out.len() * bpr, "matvec: weights length must be rows * blocks_per_row");
    let rows = out.len();
    if rows == 0 {
        return;
    }
    let t = pool.threads().min(rows);
    let rows_per = (rows + t - 1) / t;
    let out_addr = out.as_mut_ptr() as usize;
    pool.run(&|i: usize| {
        let r0 = i * rows_per;
        let r1 = ((i + 1) * rows_per).min(rows);
        for r in r0..r1 {
            let v = f(&weights[r * bpr..(r + 1) * bpr], x);
            // SAFETY: each thread writes a disjoint row range of `out`.
            unsafe { *(out_addr as *mut f32).add(r) = v };
        }
    });
}

#[cfg(test)]
mod q8_rep4_tests {
    use super::*;
    use crate::quant::Q8Block;

    /// A deterministic block set: the point is the two paths, not the data.
    fn blocks(rows: usize, bpr: usize) -> Vec<Q8Block> {
        let mut out = Vec::with_capacity(rows * bpr);
        let mut state: u32 = 0x1234_5678;
        for r in 0..rows * bpr {
            let mut qs = [0i8; 32];
            for q in qs.iter_mut() {
                state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                *q = (((state >> 16) % 255) as i32 - 127) as i8;
            }
            out.push(Q8Block { scale: 0x1c00u16.wrapping_add(((r % 8) as u16) * 0x10), qs });
        }
        out
    }

    /// The four-row interleaved kernel and the single-row kernel must produce the same
    /// bits, not the same value to within a rounding: the arithmetic per row is the same
    /// arithmetic, and the repack only changes where the weights sit in memory.
    #[test]
    fn the_interleaved_q8_kernel_matches_the_single_row_kernel() {
        if !crate::gemm::avx2_available() {
            // A pass that measured nothing is not a pass. Say so where the log shows it.
            eprintln!("SKIPPED: no AVX2, so the interleaved Q8 kernel was not compared");
            return;
        }
        let (bpr, rows) = (8usize, 16usize);
        let b = blocks(rows, bpr);
        let rep = repack4_q8(&b, bpr);
        assert_eq!(rep.groups, rows / 4);
        assert_eq!(rep.lines.len(), (rows / 4) * bpr);
        let cols = bpr * 32;
        let x: Vec<f32> = (0..cols).map(|i| ((i * 37 % 101) as f32 - 50.0) / 64.0).collect();
        let xq = quantize_x(&x);
        let mut single = vec![0f32; rows];
        unsafe { crate::quant::q8_matvec_rows(&b, bpr, &xq, &mut single) };
        let mut inter = vec![0f32; rows];
        unsafe { dot_rep4_q8(&rep, 0, rep.groups, &xq, &mut inter) };
        let mut worst = 0f32;
        for r in 0..rows {
            worst = worst.max((single[r] - inter[r]).abs());
        }
        assert_eq!(worst, 0.0, "single {single:?} interleaved {inter:?}");
    }
}
