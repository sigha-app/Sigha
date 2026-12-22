//! The two block formats a real `Q4_K_M` file is made of: `Q5_0` and `Q4_K`.
//!
//! `Q6_K` is handled in [`crate::quant`] by dequantising to f32 and re-quantising to
//! `Q8_0`. These two are kept native, because they are the tensors a decode step streams:
//! `Q5_0` is 22 bytes per 32 weights (0.6875 B/weight) and `Q4_K` is 144 bytes per 256
//! (0.5625 B/weight), so re-quantising either one to `Q8_0` (1.0625 B/weight) would read
//! 1.5x to 1.9x the bytes for nothing.
//!
//! The layouts and the dequantisation are llama.cpp's, field for field:
//! `block_q5_0` and `block_q4_K` in `ggml/src/ggml-common.h`, `dequantize_row_q5_0` and
//! `dequantize_row_q4_K` in `ggml/src/ggml-quants.c`. Neither is a reinterpretation: the
//! byte order, the 5th-bit plane of `Q5_0`, and the 6-bit packed scale/min pairs of
//! `Q4_K` (including its two-part packing above index 3) are copied from there, because a
//! quantised format is a file contract and not something to re-derive.
//!
//! Both formats are *asymmetric*: a value is `d * q + b`, so a dot product against an
//! activation needs the block's sum of activations as well as its dot with the quants:
//!
//! ```text
//! Q5_0:  sum_i d * (q_i - 16) * x_i      = d * ( sum_i q_i x_i - 16 * sum_i x_i )
//! Q4_K:  sum_i (d*sc*q_i - dmin*m) * x_i = d*sc * sum_i q_i x_i - dmin*m * sum_i x_i
//! ```
//!
//! `sum_i x_i` is exactly what [`crate::q4::XQ8::corr`] already carries for the Q4_0
//! kernel: it holds `-8 * sum(x)` for the block, so `sum(x) = -corr / 8`.

use crate::f16::f16_to_f32;
use crate::q4::XQ8;

/// Weights per `Q5_0` block.
pub const Q5_BLOCK: usize = 32;
/// Bytes per `Q5_0` block: f16 scale, the 4-byte fifth-bit plane, then 16 nibble bytes.
pub const Q5_BLOCK_BYTES: usize = 22;

/// One `Q5_0` block: 32 weights as `d * (q - 16)`, `q` in 0..=31.
#[derive(Clone, Copy, Default)]
pub struct Q5Block {
    pub d: u16,
    pub qh: [u8; 4],
    pub qs: [u8; 16],
}

impl Q5Block {
    pub fn from_bytes(b: &[u8; Q5_BLOCK_BYTES]) -> Q5Block {
        Q5Block {
            d: u16::from_le_bytes([b[0], b[1]]),
            qh: [b[2], b[3], b[4], b[5]],
            qs: b[6..22].try_into().expect("16 bytes"),
        }
    }

    #[inline]
    pub fn scale_f32(&self) -> f32 {
        f16_to_f32(self.d)
    }

    /// The 32 quants, sign-offset: the value of weight `i` is `scale * (q[i] - 16)`.
    #[inline]
    pub fn quants(&self) -> [u8; Q5_BLOCK] {
        let qh = u32::from_le_bytes(self.qh);
        let mut q = [0u8; Q5_BLOCK];
        for j in 0..16 {
            let xh0 = ((qh >> j) << 4) as u8 & 0x10;
            let xh1 = (qh >> (j + 12)) as u8 & 0x10;
            q[j] = (self.qs[j] & 0x0F) | xh0;
            q[j + 16] = (self.qs[j] >> 4) | xh1;
        }
        q
    }
}

/// Weights per `Q4_K` block.
pub const Q4K_BLOCK: usize = 256;
/// Bytes per `Q4_K` block: f16 scale, f16 min-scale, 12 packed scale/min bytes, 128 nibbles.
pub const Q4K_BLOCK_BYTES: usize = 144;

/// One `Q4_K` super-block: 8 sub-blocks of 32 weights, each `d*sc*q - dmin*m`.
#[derive(Clone)]
pub struct Q4KBlock {
    pub d: u16,
    pub dmin: u16,
    pub scales: [u8; 12],
    pub qs: [u8; 128],
}

impl Q4KBlock {
    pub fn from_bytes(b: &[u8; Q4K_BLOCK_BYTES]) -> Q4KBlock {
        Q4KBlock {
            d: u16::from_le_bytes([b[0], b[1]]),
            dmin: u16::from_le_bytes([b[2], b[3]]),
            scales: b[4..16].try_into().expect("12 bytes"),
            qs: b[16..144].try_into().expect("128 bytes"),
        }
    }

    /// `(scale, min)` of sub-block `j`, from the 12 packed bytes.
    ///
    /// llama.cpp's `get_scale_min_k4`: the first four sub-blocks keep their 6-bit scale in
    /// byte `j` and their 6-bit min in byte `j + 4`; the last four take the low nibble of
    /// byte `j + 4` and the top two bits of an earlier byte.
    #[inline]
    pub fn scale_min(&self, j: usize) -> (u8, u8) {
        let q = &self.scales;
        if j < 4 {
            (q[j] & 63, q[j + 4] & 63)
        } else {
            let sc = (q[j + 4] & 0x0F) | ((q[j - 4] >> 6) << 4);
            let m = (q[j + 4] >> 4) | ((q[j] >> 6) << 4);
            (sc, m)
        }
    }

    /// Which of the 128 `qs` bytes hold sub-block `j`, and whether it is the high nibble.
    #[inline]
    fn qs_of(&self, j: usize) -> (&[u8], bool) {
        // Two sub-blocks share each run of 32 bytes: even j is the low nibble, odd j the high.
        let base = (j / 2) * 32;
        (&self.qs[base..base + 32], j % 2 == 1)
    }
}

/// Dequantise a whole row of `Q5_0` blocks into `out` (`out.len() == blocks.len() * 32`).
pub fn q5_dequant_into(blocks: &[Q5Block], out: &mut [f32]) {
    assert_eq!(out.len(), blocks.len() * Q5_BLOCK, "q5_dequant_into: out length");
    for (bi, blk) in blocks.iter().enumerate() {
        let d = blk.scale_f32();
        let q = blk.quants();
        let o = &mut out[bi * Q5_BLOCK..(bi + 1) * Q5_BLOCK];
        for i in 0..Q5_BLOCK {
            o[i] = d * (q[i] as f32 - 16.0);
        }
    }
}

/// Dequantise a whole row of `Q4_K` super-blocks into `out` (`out.len() == blocks.len() * 256`).
pub fn q4k_dequant_into(blocks: &[Q4KBlock], out: &mut [f32]) {
    assert_eq!(out.len(), blocks.len() * Q4K_BLOCK, "q4k_dequant_into: out length");
    for (bi, blk) in blocks.iter().enumerate() {
        let d = f16_to_f32(blk.d);
        let dmin = f16_to_f32(blk.dmin);
        for j in 0..8 {
            let (sc, m) = blk.scale_min(j);
            let (qs, high) = blk.qs_of(j);
            let ds = d * sc as f32;
            let dm = dmin * m as f32;
            let o = &mut out[bi * Q4K_BLOCK + j * 32..bi * Q4K_BLOCK + (j + 1) * 32];
            for i in 0..32 {
                let q = if high { qs[i] >> 4 } else { qs[i] & 0x0F };
                o[i] = ds * q as f32 - dm;
            }
        }
    }
}

/// `sum_i dequant(w_i) * x_i` for one row of `Q5_0` against a plain f32 activation.
pub fn q5_dot_f32(blocks: &[Q5Block], x: &[f32]) -> f32 {
    assert_eq!(x.len(), blocks.len() * Q5_BLOCK, "q5_dot_f32: x length");
    let mut acc = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let q = blk.quants();
        let mut s = 0.0f32;
        for i in 0..Q5_BLOCK {
            s += (q[i] as f32 - 16.0) * x[bi * Q5_BLOCK + i];
        }
        acc += blk.scale_f32() * s;
    }
    acc
}

/// `sum_i dequant(w_i) * x_i` for one row of `Q4_K` against a plain f32 activation.
pub fn q4k_dot_f32(blocks: &[Q4KBlock], x: &[f32]) -> f32 {
    assert_eq!(x.len(), blocks.len() * Q4K_BLOCK, "q4k_dot_f32: x length");
    let mut acc = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let d = f16_to_f32(blk.d);
        let dmin = f16_to_f32(blk.dmin);
        for j in 0..8 {
            let (sc, m) = blk.scale_min(j);
            let (qs, high) = blk.qs_of(j);
            let base = bi * Q4K_BLOCK + j * 32;
            let mut sq = 0.0f32;
            let mut sx = 0.0f32;
            for i in 0..32 {
                let q = if high { qs[i] >> 4 } else { qs[i] & 0x0F };
                sq += q as f32 * x[base + i];
                sx += x[base + i];
            }
            acc += d * sc as f32 * sq - dmin * m as f32 * sx;
        }
    }
    acc
}

/// `sum_i x_i` for block `b`, from the correction the Q4_0 kernel already carries:
/// `corr[b] = -8 * sum(x)`.
#[inline]
fn block_sum(xq: &XQ8, b: usize) -> f32 {
    -xq.corr[b] / 8.0
}

/// One row of `Q5_0` against the quantised activation, the decode path's arithmetic.
///
/// A whole Q5_0 matvec row range in one `target_feature` function, so the kernel is inlined
/// into the row loop instead of being called once per row: LLVM will not inline a
/// `target_feature` function into a caller without those features, and on the Q8 head that
/// boundary alone cost 1.45x (16.4 against 23.5 GB/s).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma,f16c")]
pub unsafe fn q5_matvec_rows(blocks: &[Q5Block], bpr: usize, xq: &XQ8, out: &mut [f32]) {
    for r in 0..out.len() {
        out[r] = q5_dot_xq8_avx2(&blocks[r * bpr..(r + 1) * bpr], xq);
    }
}

/// [`q5_matvec_rows`] for Q4_K.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma,f16c")]
pub unsafe fn q4k_matvec_rows(blocks: &[Q4KBlock], bpr: usize, xq: &XQ8, out: &mut [f32]) {
    for r in 0..out.len() {
        out[r] = q4k_dot_xq8_avx2(&blocks[r * bpr..(r + 1) * bpr], xq);
    }
}

/// AVX2 when this CPU has it; the scalar loop below it is the fallback for a machine
/// without, not the performance path.
/// **A design constraint, not a target: the fifth-bit plane does not vectorise.**
///
/// `Q5_0` keeps 4 bits in `qs` and the 5th in `qh`, so the kernel has to unpack the plane
/// into bytes before it can multiply, and that unpack is instruction count no arrangement
/// removes. Measured on the review box, one thread, median of 5 (`q5bench`): 13.90 GB/s
/// shipped, 15.97 with the unpack deleted, 42.98 for the loads alone - the ceiling there is
/// the box's 44-57 GB/s server memory, and the owner's machine is 20-25. A four-row
/// interleaved repack was built and measured at 15.0-15.9 against a 19 GB/s bar, and deleting
/// the plane entirely reaches 16.5, so the kernel is bound by instructions and not by memory
/// and not by the unpack alone. A future round on Q5_0 has to change the format; there is
/// nothing left in this loop.
pub fn q5_dot_xq8(blocks: &[Q5Block], xq: &XQ8) -> f32 {
    assert_eq!(xq.scales.len(), blocks.len(), "q5_dot_xq8: block count");
    assert_eq!(xq.qs.len(), blocks.len() * Q5_BLOCK, "q5_dot_xq8: activation length");
    if crate::gemm::avx2_available() {
        // SAFETY: AVX2 checked above; every load is in bounds for `blocks` and `xq`.
        return unsafe { q5_dot_xq8_avx2(blocks, xq) };
    }
    q5_dot_xq8_scalar(blocks, xq)
}

/// The fallback: one multiply per weight, no vector unit.
pub fn q5_dot_xq8_scalar(blocks: &[Q5Block], xq: &XQ8) -> f32 {
    assert_eq!(xq.scales.len(), blocks.len(), "q5_dot_xq8: block count");
    assert_eq!(xq.qs.len(), blocks.len() * Q5_BLOCK, "q5_dot_xq8: activation length");
    // The same expression the kernel evaluates, `mul_add` included: this is the
    // reference the equivalence test compares against, so it states the same algebra and
    // not merely a nearby one.
    let mut acc = 0.0f32;
    let mut corr = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let q = blk.quants();
        let x = &xq.qs[bi * Q5_BLOCK..(bi + 1) * Q5_BLOCK];
        let mut sq = 0i32;
        for i in 0..Q5_BLOCK {
            sq += q[i] as i32 * x[i] as i32;
        }
        let d = blk.scale_f32() * xq.scales[bi];
        acc = d.mul_add(sq as f32, acc);
        corr = (2.0 * d).mul_add(xq.corr[bi], corr);
    }
    acc + corr
}

/// One row of `Q4_K` against the quantised activation. AVX2 when this CPU has it; the
/// scalar loop is the fallback, not the performance path.
/// The same ceiling as `Q5_0`, one step further down in bytes: `Q4_K` is 0.5625 B/weight, so a
/// decode step streams less and the floor is lower, but it is the same floor - the machine's
/// streaming rate, 44-57 GB/s on the review box and 20-25 on the owner's machine. No number
/// from the review box is a number for the owner's machine, which is why the `Q4_K_M` figures
/// live in the run log with the session they were measured in rather than here.
pub fn q4k_dot_xq8(blocks: &[Q4KBlock], xq: &XQ8) -> f32 {
    let bpr = blocks.len();
    assert_eq!(xq.scales.len(), bpr * 8, "q4k_dot_xq8: block count");
    assert_eq!(xq.qs.len(), bpr * Q4K_BLOCK, "q4k_dot_xq8: activation length");
    if crate::gemm::avx2_available() {
        // SAFETY: AVX2 checked above; every load is in bounds for `blocks` and `xq`.
        return unsafe { q4k_dot_xq8_avx2(blocks, xq) };
    }
    q4k_dot_xq8_scalar(blocks, xq)
}

/// The fallback: one multiply per weight, no vector unit.
pub fn q4k_dot_xq8_scalar(blocks: &[Q4KBlock], xq: &XQ8) -> f32 {
    // The same expression the kernel evaluates, `mul_add` included.
    let mut acc = 0.0f32;
    let mut corr = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let d = f16_to_f32(blk.d);
        let dmin = f16_to_f32(blk.dmin);
        for j in 0..8 {
            let (sc, m) = blk.scale_min(j);
            let (qs, high) = blk.qs_of(j);
            let b = bi * 8 + j;
            let x = &xq.qs[b * 32..(b + 1) * 32];
            let mut sq = 0i32;
            for i in 0..32 {
                let q = if high { qs[i] >> 4 } else { qs[i] & 0x0F };
                sq += q as i32 * x[i] as i32;
            }
            let sx = block_sum(xq, b);
            let xs = xq.scales[b];
            acc = (d * sc as f32 * xs).mul_add(sq as f32, acc);
            corr = (-(dmin * m as f32 * xs)).mul_add(sx, corr);
        }
    }
    acc + corr
}

// ---------------------------------------------------------------- the AVX2 kernels

/// One row of `Q5_0` against the quantised activation, 32 weights at a time.
///
/// **Where this stops.** Measured in `examples/q5bench.rs` (48 MB, one thread, best of 3):
/// 14.4-14.9 GB/s against 46-50 for a loads-only pass over the same bytes, so the memory
/// system is not the limit; with the fifth-bit plane hoisted out of the loop it is 16.3,
/// so the unpack is not the limit either. The limit is the instruction count: 22 bytes per
/// block against ~21 uops, 0.95 uops a byte, which at 4 uops a cycle and 3.3 GHz is
/// 13.9 GB/s. A four-row repack was built and measured at 15.0-15.9 GB/s, and sharing the
/// four rows' `qh` in one broadcast made it worse (15.03), because the broadcast was never
/// the cost - the and/compare/and that turns a bit plane into 0x10 bytes is per row and
/// stays per row. Any further idea here has to say which of those ~21 uops it removes; the
/// ones that only move the work around have been measured and do not pay.

///
/// The quants are rebuilt in the vector unit: the low and high nibbles of the 16 `qs`
/// bytes are the low 4 bits of weights 0-15 and 16-31, and the fifth bit comes from the
/// 4-byte `qh` plane. That plane is expanded to one byte per weight - `0x10` where the bit
/// is set - by broadcasting `qh` into every 32-bit lane, spreading byte `g` over output
/// bytes `8g..8g+8`, and comparing against the bit mask; no table and no scalar loop.
/// Weights 16-31 take the fifth bit from the top half of the plane: llama.cpp's
/// `xh_1 = (qh >> (j + 12)) & 0x10` reads bit `j + 16`, which is the same as the byte at
/// offset `j` of the upper 128-bit lane.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn q5_dot_xq8_avx2(blocks: &[Q5Block], xq: &XQ8) -> f32 {
    use std::arch::x86_64::*;
    let ones16 = _mm256_set1_epi16(1);
    let nib = _mm_set1_epi8(0x0F);
    let spread = _mm256_setr_epi8(
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3,
        3, 3, 3,
    );
    let bits = _mm256_setr_epi8(
        1, 2, 4, 8, 16, 32, 64, -128, 1, 2, 4, 8, 16, 32, 64, -128, 1, 2, 4, 8, 16, 32, 64, -128,
        1, 2, 4, 8, 16, 32, 64, -128,
    );
    let sixteen = _mm256_set1_epi8(0x10);
    let mut acc = _mm256_setzero_ps();
    let mut corr = 0.0f32;
    // Zipped rather than indexed: `xq.scales[bi]` and `xq.corr[bi]` are two bounds checks
    // and a branch each, and this loop runs once per 22 bytes of weights.
    let scales = xq.scales.iter();
    let corrs = xq.corr.iter();
    for ((blk, (&xs, &cr)), xb) in blocks.iter().zip(scales.zip(corrs)).zip(xq.qs.chunks_exact(Q5_BLOCK)) {
        let d = blk.scale_f32() * xs;
        let qh = _mm256_set1_epi32(u32::from_le_bytes(blk.qh) as i32);
        let spread_qh = _mm256_shuffle_epi8(qh, spread);
        let plane = _mm256_and_si256(_mm256_cmpeq_epi8(_mm256_and_si256(spread_qh, bits), bits), sixteen);
        let xh_lo = _mm256_castsi256_si128(plane);
        let xh_hi = _mm256_extracti128_si256(plane, 1);

        let qs = _mm_loadu_si128(blk.qs.as_ptr() as *const __m128i);
        let lo = _mm_or_si128(_mm_and_si128(qs, nib), xh_lo);
        let hi = _mm_or_si128(_mm_and_si128(_mm_srli_epi16(qs, 4), nib), xh_hi);
        let q = _mm256_set_m128i(hi, lo);

        let x = _mm256_loadu_si256(xb.as_ptr() as *const __m256i);
        let s = _mm256_madd_epi16(_mm256_maddubs_epi16(q, x), ones16);
        acc = _mm256_fmadd_ps(_mm256_cvtepi32_ps(s), _mm256_set1_ps(d), acc);
        // `-16 * d * sum(x)` with `corr = -8 * sum(x)` is `2 * d * cr`: one fma, not four ops.
        corr = (2.0 * d).mul_add(cr, corr);
    }
    let mut t = [0.0f32; 8];
    _mm256_storeu_ps(t.as_mut_ptr(), acc);
    t.iter().sum::<f32>() + corr
}

/// One row of `Q4_K` against the quantised activation: a 256-weight super-block is four
/// runs of 32 `qs` bytes, and each run holds two sub-blocks - the low nibbles and the high
/// nibbles - with their own scale and min from the 12 packed bytes.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn q4k_dot_xq8_avx2(blocks: &[Q4KBlock], xq: &XQ8) -> f32 {
    use std::arch::x86_64::*;
    let ones16 = _mm256_set1_epi16(1);
    let nib = _mm256_set1_epi8(0x0F);
    let mut acc = _mm256_setzero_ps();
    let mut corr = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let d = f16_to_f32(blk.d);
        let dmin = f16_to_f32(blk.dmin);
        for jj in 0..4 {
            let q = _mm256_loadu_si256(blk.qs.as_ptr().add(jj * 32) as *const __m256i);
            let lo = _mm256_and_si256(q, nib);
            let hi = _mm256_and_si256(_mm256_srli_epi16(q, 4), nib);
            let b_lo = bi * 8 + jj * 2;
            let b_hi = b_lo + 1;
            let xlo = _mm256_loadu_si256(xq.qs.as_ptr().add(b_lo * 32) as *const __m256i);
            let xhi = _mm256_loadu_si256(xq.qs.as_ptr().add(b_hi * 32) as *const __m256i);
            let slo = _mm256_madd_epi16(_mm256_maddubs_epi16(lo, xlo), ones16);
            let shi = _mm256_madd_epi16(_mm256_maddubs_epi16(hi, xhi), ones16);
            let (sc_lo, m_lo) = blk.scale_min(jj * 2);
            let (sc_hi, m_hi) = blk.scale_min(jj * 2 + 1);
            let xs_lo = xq.scales[b_lo];
            let xs_hi = xq.scales[b_hi];
            acc = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(slo),
                _mm256_set1_ps(d * sc_lo as f32 * xs_lo),
                acc,
            );
            acc = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(shi),
                _mm256_set1_ps(d * sc_hi as f32 * xs_hi),
                acc,
            );
            corr -= dmin * m_lo as f32 * xs_lo * block_sum(xq, b_lo);
            corr -= dmin * m_hi as f32 * xs_hi * block_sum(xq, b_hi);
        }
    }
    let mut t = [0.0f32; 8];
    _mm256_storeu_ps(t.as_mut_ptr(), acc);
    t.iter().sum::<f32>() + corr
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::q4::quantize_x;

    fn q5_blocks(n: usize) -> Vec<Q5Block> {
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
                Q5Block { d: 0x2E66, qh, qs } // 0.1 in f16
            })
            .collect()
    }

    fn q4k_blocks(n: usize) -> Vec<Q4KBlock> {
        let mut s: u32 = 11;
        (0..n)
            .map(|_| {
                let mut scales = [0u8; 12];
                let mut qs = [0u8; 128];
                for b in scales.iter_mut() {
                    s = s.wrapping_mul(1664525).wrapping_add(1013904223);
                    *b = (s >> 24) as u8;
                }
                for b in qs.iter_mut() {
                    s = s.wrapping_mul(1664525).wrapping_add(1013904223);
                    *b = (s >> 24) as u8;
                }
                Q4KBlock { d: 0x2E66, dmin: 0x2666, scales, qs }
            })
            .collect()
    }

    /// How far two summation orders of the same terms can sit apart: `(n-1) * eps * sum|terms|`.
    ///
    /// `eps` is f32's 2^-23 and `sum|terms|` is summed in f64 from the terms themselves, not
    /// from either result. `n-1` is the worst case and not `sqrt(n)`: this compares two
    /// implementations that have to agree, and a drift of more than one rounding per term is
    /// a bug and not bad luck. The `sqrt(n)` shape belongs to a comparison against f64, which
    /// asks whether the algebra is right rather than whether two code paths match.
    ///
    /// The constant this replaces was `1e-6` relative, which for a 4864-term dot in f32 is
    /// below the arithmetic's own noise floor (`sqrt(n) * eps` is about 7e-6): it passed by
    /// luck, and an `fma` that is *more* accurate than the two-rounding form it replaced was
    /// enough to fail it.
    fn dot_tolerance(sum_abs: f64, n: usize) -> f64 {
        (n.saturating_sub(1)) as f64 * 2f64.powi(-23) * sum_abs
    }

    /// The magnitudes of the terms the Q5_0 integer path adds, and how many there are: one
    /// `d*sq` and one `2*d*corr` per block.
    fn q5_int_terms(blocks: &[Q5Block], xq: &XQ8) -> (f64, usize) {
        let mut sum = 0.0f64;
        for (bi, b) in blocks.iter().enumerate() {
            let q = b.quants();
            let mut sq = 0i64;
            for i in 0..Q5_BLOCK {
                sq += q[i] as i64 * xq.qs[bi * Q5_BLOCK + i] as i64;
            }
            let d = (b.scale_f32() * xq.scales[bi]) as f64;
            sum += (d * sq as f64).abs() + (2.0 * d * xq.corr[bi] as f64).abs();
        }
        (sum, 2 * blocks.len())
    }

    /// The same for the Q4_K integer path: `d*sc*xs*sq` and `dmin*m*xs*sx` per sub-block,
    /// which is what `q4k_dot_xq8_scalar` accumulates.
    fn q4k_int_terms(blocks: &[Q4KBlock], xq: &XQ8) -> (f64, usize) {
        let mut sum = 0.0f64;
        for (bi, blk) in blocks.iter().enumerate() {
            let d = f16_to_f32(blk.d) as f64;
            let dmin = f16_to_f32(blk.dmin) as f64;
            for j in 0..8 {
                let (sc, m) = blk.scale_min(j);
                let (qs, high) = blk.qs_of(j);
                let b = bi * 8 + j;
                let x = &xq.qs[b * 32..(b + 1) * 32];
                let mut sq = 0i64;
                for i in 0..32 {
                    let q = if high { qs[i] >> 4 } else { qs[i] & 0x0F };
                    sq += q as i64 * x[i] as i64;
                }
                let xs = xq.scales[b] as f64;
                let sx = block_sum(xq, b) as f64;
                sum += (d * sc as f64 * xs * sq as f64).abs() + (dmin * m as f64 * xs * sx).abs();
            }
        }
        (sum, 2 * blocks.len() * 8)
    }

    /// The magnitudes of the terms the *f32* path adds for Q5_0, one per element.
    fn q5_f32_terms(blocks: &[Q5Block], seen: &[f32]) -> (f64, usize) {
        let mut sum = 0.0f64;
        for (bi, b) in blocks.iter().enumerate() {
            let q = b.quants();
            let d = b.scale_f32() as f64;
            for i in 0..Q5_BLOCK {
                sum += (d * (q[i] as f64 - 16.0) * seen[bi * Q5_BLOCK + i] as f64).abs();
            }
        }
        (sum, blocks.len() * Q5_BLOCK)
    }

    /// The same for Q4_K: `d*sc*q_i*seen_i` per element plus `dmin*m*seen_i`.
    fn q4k_f32_terms(blocks: &[Q4KBlock], seen: &[f32]) -> (f64, usize) {
        let mut sum = 0.0f64;
        for (bi, blk) in blocks.iter().enumerate() {
            let d = f16_to_f32(blk.d) as f64;
            let dmin = f16_to_f32(blk.dmin) as f64;
            for j in 0..8 {
                let (sc, m) = blk.scale_min(j);
                let (qs, high) = blk.qs_of(j);
                let base = bi * Q4K_BLOCK + j * 32;
                for i in 0..32 {
                    let q = if high { qs[i] >> 4 } else { qs[i] & 0x0F };
                    sum += (d * sc as f64 * q as f64 * seen[base + i] as f64).abs()
                        + (dmin * m as f64 * seen[base + i] as f64).abs();
                }
            }
        }
        (sum, 2 * blocks.len() * 8 * 32)
    }

    /// How far the integer path may sit from the f32 one.
    ///
    /// Wider than the pair above, and for a reason that is not doubt: this compares two
    /// different computations. The integer path quantises the activation to `XQ8` first, so
    /// its error is the activation's quantisation, and f32 addition order differs between
    /// the two as well.
    ///
    /// Measured, not chosen: the relative differences on these cases are 4.3e-4 and 8.5e-4
    /// for Q4_K and 6.3e-4, 7.6e-4 and **7.7e-3** for Q5_0. A tolerance of 1e-3 fails on that
    /// last one, and a factor of ten between one case and the rest is the shape a wrong nibble
    /// hides in, so it was asked: `the_int_path_matches_f32_on_the_activation_it_actually_saw`
    /// compares both paths on the activation the integer path really saw, and they agree to
    /// 1e-6 there. The 7.7e-3 is the activation's quantisation and not the kernel. This ceiling
    /// is a factor above the worst measured quantisation error, and the test above is what
    /// keeps it from becoming a place to hide one.
    const INT_VS_F32: f32 = 1e-2;

    fn check(nblocks: usize, cols_per_block: usize) {
        let x: Vec<f32> = (0..nblocks * cols_per_block).map(|i| ((i as f32) * 0.031).sin()).collect();
        let xq = quantize_x(&x);
        if cols_per_block == Q5_BLOCK {
            let bl = q5_blocks(nblocks);
            let f = q5_dot_f32(&bl, &x);
            let s = q5_dot_xq8_scalar(&bl, &xq);
            let a = unsafe { q5_dot_xq8_avx2(&bl, &xq) };
            let (sum_abs, n) = q5_int_terms(&bl, &xq);
            let tol = dot_tolerance(sum_abs, n);
            assert!(
                ((s - a) as f64).abs() <= tol,
                "q5 avx2 {a} vs scalar {s}: {} apart over a bound of {tol} (sum|terms| {sum_abs})",
                ((s - a) as f64).abs()
            );
            assert!(
                (s - f).abs() <= INT_VS_F32 * f.abs().max(1.0),
                "q5 int {s} vs f32 {f}, further apart than {INT_VS_F32} relative"
            );
        } else {
            let bl = q4k_blocks(nblocks);
            let f = q4k_dot_f32(&bl, &x);
            let s = q4k_dot_xq8_scalar(&bl, &xq);
            let a = unsafe { q4k_dot_xq8_avx2(&bl, &xq) };
            let (sum_abs, n) = q4k_int_terms(&bl, &xq);
            let tol = dot_tolerance(sum_abs, n);
            assert!(
                ((s - a) as f64).abs() <= tol,
                "q4k avx2 {a} vs scalar {s}: {} apart over a bound of {tol} (sum|terms| {sum_abs})",
                ((s - a) as f64).abs()
            );
            assert!(
                (s - f).abs() <= INT_VS_F32 * f.abs().max(1.0),
                "q4k int {s} vs f32 {f}, further apart than {INT_VS_F32} relative"
            );
        }
    }

    /// The integer path against f32 with the *same* activation, so quantisation cannot be
    /// part of the difference.
    ///
    /// `check` compares the integer path against the f32 one on the original activation, and
    /// one case sits 7.7e-3 away while the rest sit at 4e-4 to 9e-4 - a factor of ten, which
    /// is the shape a wrong nibble hides in. This takes the activation the integer path
    /// actually saw (`xq.dequant()`), so the only thing left between the two numbers is
    /// arithmetic: if the gap is the activation's quantisation it disappears here, and if it
    /// stays then the kernel is wrong on that case.
    #[test]
    fn the_int_path_matches_f32_on_the_activation_it_actually_saw() {
        for (nblocks, cols) in [(1, Q5_BLOCK), (8, Q5_BLOCK), (28, Q5_BLOCK), (1, Q4K_BLOCK), (4, Q4K_BLOCK)] {
            let x: Vec<f32> = (0..nblocks * cols).map(|i| ((i as f32) * 0.031).sin()).collect();
            let xq = quantize_x(&x);
            let seen = xq.dequantize();
            let (f, s, a) = if cols == Q5_BLOCK {
                let bl = q5_blocks(nblocks);
                (q5_dot_f32(&bl, &seen), q5_dot_xq8_scalar(&bl, &xq), unsafe { q5_dot_xq8_avx2(&bl, &xq) })
            } else {
                let bl = q4k_blocks(nblocks);
                (q4k_dot_f32(&bl, &seen), q4k_dot_xq8_scalar(&bl, &xq), unsafe { q4k_dot_xq8_avx2(&bl, &xq) })
            };
            let (sum_abs, n) = if cols == Q5_BLOCK {
                q5_f32_terms(&q5_blocks(nblocks), &seen)
            } else {
                q4k_f32_terms(&q4k_blocks(nblocks), &seen)
            };
            let tol = dot_tolerance(sum_abs, n);
            assert!(
                ((s - f) as f64).abs() <= tol,
                "{nblocks}x{cols}: the integer path reads {s} and f32 on the same activation reads {f}: \
                 {} apart over a bound of {tol} - the difference is not quantisation",
                ((s - f) as f64).abs()
            );
            assert!(
                ((a - f) as f64).abs() <= tol,
                "{nblocks}x{cols}: avx2 reads {a} and f32 on the same activation reads {f}: {} apart over a bound of {tol}",
                ((a - f) as f64).abs()
            );
        }
    }

    #[test]
    fn q5_dot_avx2_matches_the_scalar_and_the_f32_reference() {
        check(1, Q5_BLOCK);
        check(8, Q5_BLOCK);
        check(28, Q5_BLOCK);
    }

    #[test]
    fn the_avx2_kernel_and_the_scalar_reference_evaluate_the_same_algebra() {
        let blocks = 4864 / Q5_BLOCK; // the ffn row width, the longest dot in the model
        let bl = q5_blocks(blocks);
        let x: Vec<f32> = (0..blocks * Q5_BLOCK).map(|i| ((i as f32) * 0.013).sin()).collect();
        let xq = quantize_x(&x);
        let a = unsafe { q5_dot_xq8_avx2(&bl, &xq) };
        let s = q5_dot_xq8_scalar(&bl, &xq);
        let mut sum_abs = 0.0f64;
        for (bi, b) in bl.iter().enumerate() {
            let q = b.quants();
            let mut sq = 0i64;
            for i in 0..Q5_BLOCK {
                sq += q[i] as i64 * xq.qs[bi * Q5_BLOCK + i] as i64;
            }
            let d = (b.scale_f32() * xq.scales[bi]) as f64;
            sum_abs += (d * sq as f64).abs() + (2.0 * d * xq.corr[bi] as f64).abs();
        }
        // f32 eps is 2^-23 = 1.19e-7; each of the n terms can carry one rounding of its own
        // magnitude, so n-1 of them bound the difference between any two summation orders.
        let tol = (blocks as f64 - 1.0) * f64::from(f32::EPSILON) * sum_abs;
        assert!(
            ((a - s) as f64).abs() <= tol,
            "avx2 {a} vs scalar {s}, difference {} over a bound of {tol} (sum|terms| {sum_abs})",
            ((a - s) as f64).abs()
        );
    }

    /// The accuracy question, separately: is the algebra right at all? Both paths against
    /// an f64 reference on the same quantised weights. The bound is `sqrt(n) * eps *
    /// sum|terms|`: the f32 error of a sum of n terms grows like the square root of n times
    /// the magnitude actually added, and `sum|terms|` is that magnitude, computed here
    /// rather than assumed to be the result.
    #[test]
    fn both_paths_are_within_f32_error_of_an_f64_reference() {
        let blocks = 4864 / Q5_BLOCK;
        let bl = q5_blocks(blocks);
        let x: Vec<f32> = (0..blocks * Q5_BLOCK).map(|i| ((i as f32) * 0.013).sin()).collect();
        let xq = quantize_x(&x);
        let mut exact = 0.0f64;
        let mut sum_abs = 0.0f64;
        for (bi, b) in bl.iter().enumerate() {
            let q = b.quants();
            let d = (b.scale_f32() * xq.scales[bi]) as f64;
            for i in 0..Q5_BLOCK {
                // `d` already carries the activation block scale, so `xv` is the quant
                // alone: multiplying by the scale here as well was this test's own bug,
                // and it showed up as a 140x difference rather than a rounding one.
                let w = d * (q[i] as f64 - 16.0);
                let xv = xq.qs[bi * Q5_BLOCK + i] as f64;
                exact += w * xv;
                sum_abs += (w * xv).abs();
            }
        }
        let n = (blocks * Q5_BLOCK) as f64;
        let tol = n.sqrt() * f64::from(f32::EPSILON) * sum_abs;
        let a = unsafe { q5_dot_xq8_avx2(&bl, &xq) } as f64;
        let s = q5_dot_xq8_scalar(&bl, &xq) as f64;
        assert!((a - exact).abs() <= tol, "avx2 {a} vs f64 {exact}, bound {tol}");
        assert!((s - exact).abs() <= tol, "scalar {s} vs f64 {exact}, bound {tol}");
    }


    #[test]
    fn q4k_dot_avx2_matches_the_scalar_and_the_f32_reference() {
        check(1, Q4K_BLOCK);
        check(3, Q4K_BLOCK);
    }
}
