//! Quantized weight matrices in the three formats a Q4_0 GGUF actually contains, plus the
//! integer-dot matvec the decode path calls and the Q4-native packed-B GEMM
//! (`matmul_into`) the batched prefill path calls.
//!
//! * [`QTensor::Q4`] - rutrix's own Q4 blocks (32 weights, f16 scale): GGUF's Q4_0
//!   layout byte for byte, so loading a Q4_0 payload is a straight copy and a decode
//!   step streams exactly the file's bytes (18 per block, no f32 widening).
//! * [`QTensor::Q8`] - 8-bit blocks (32 weights, f16 scale), used by this model's
//!   `output.weight` (the vocab projection, 130 MB and the single biggest read per token).
//! * [`QTensor::F32`] - plain f32 rows, for completeness.
//!
//! Every row dot here is checked against dequantized f32 arithmetic in `tests/model.rs`.

use std::arch::x86_64::*;

use crate::f16::{f16_from_f32, f16_from_le, f16_to_f32};
use crate::gguf;
use crate::pool::Pool;
use crate::q4::{self, Q4Block, Q4_BLOCK, Q4_BLOCK_BYTES};

/// One block of 32 eight-bit weights sharing a scale (llama.cpp Q8_0's layout byte for
/// byte: f16 scale + 32 signed bytes, 34 bytes per block).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Q8Block {
    pub scale: u16,
    pub qs: [i8; 32],
}

impl Q8Block {
    /// The block's scale as f32. f16 -> f32 is exact, so this is the value, widened.
    #[inline]
    pub fn scale_f32(&self) -> f32 {
        f16_to_f32(self.scale)
    }
}

pub const Q8_BLOCK: usize = 32;
pub const Q8_BLOCK_BYTES: usize = 34; // f16 scale + 32 bytes

use crate::gemm::KC;
use crate::kquant;

#[derive(Clone)]
pub enum QTensor {
    F32 { data: Vec<f32>, cols: usize },
    /// `rep` is the 4-row interleaved copy the decode matvec reads (built at load when the CPU
    /// has AVX2; `None` otherwise or with `RUTRIX_REPACK=0`). `blocks` stays for prefill/embedding.
    Q4 { blocks: Vec<Q4Block>, cols: usize, rep: Option<std::sync::Arc<q4::Q4Rep4>> },
    /// `rep` is the 4-row interleaved copy the decode matvec reads, built the same way
    /// and under the same condition as the Q4 one.
    Q8 { blocks: Vec<Q8Block>, cols: usize, rep: Option<std::sync::Arc<q4::Q8Rep4>> },
    /// `Q5_0` and `Q4_K` are kept native: they are 0.6875 and 0.5625 bytes per weight,
    /// and re-quantising either to Q8_0 (1.0625) would read 1.5x to 1.9x the bytes.
    Q5 { blocks: Vec<kquant::Q5Block>, cols: usize },
    Q4K { blocks: Vec<kquant::Q4KBlock>, cols: usize },
}

impl QTensor {
    /// Number of rows. A zero-column tensor has no rows; `cols / BLOCK` is 0 for any
    /// `cols` below one block, and dividing by it used to panic.
    pub fn rows(&self) -> usize {
        let cols = self.cols();
        if cols == 0 {
            return 0;
        }
        match self {
            QTensor::F32 { data, .. } => data.len() / cols,
            QTensor::Q4 { blocks, .. } => {
                assert_eq!(cols % Q4_BLOCK, 0, "rows: Q4 row length {cols} is not a multiple of {Q4_BLOCK}");
                blocks.len() / (cols / Q4_BLOCK)
            }
            QTensor::Q8 { blocks, .. } => {
                assert_eq!(cols % Q8_BLOCK, 0, "rows: Q8 row length {cols} is not a multiple of {Q8_BLOCK}");
                blocks.len() / (cols / Q8_BLOCK)
            }
            QTensor::Q5 { blocks, .. } => {
                assert_eq!(cols % kquant::Q5_BLOCK, 0, "rows: Q5_0 row length {cols} is not a multiple of {}", kquant::Q5_BLOCK);
                blocks.len() / (cols / kquant::Q5_BLOCK)
            }
            QTensor::Q4K { blocks, .. } => {
                assert_eq!(cols % kquant::Q4K_BLOCK, 0, "rows: Q4_K row length {cols} is not a multiple of {}", kquant::Q4K_BLOCK);
                blocks.len() / (cols / kquant::Q4K_BLOCK)
            }
        }
    }

    pub fn cols(&self) -> usize {
        match self {
            QTensor::F32 { cols, .. }
            | QTensor::Q4 { cols, .. }
            | QTensor::Q8 { cols, .. }
            | QTensor::Q5 { cols, .. }
            | QTensor::Q4K { cols, .. } => *cols,
        }
    }

    /// Bytes the weights occupy in memory (what a decode step has to stream).
    pub fn nbytes(&self) -> usize {
        match self {
            QTensor::F32 { data, .. } => data.len() * 4,
            QTensor::Q4 { blocks, .. } => blocks.len() * Q4_BLOCK_BYTES,
            QTensor::Q8 { blocks, .. } => blocks.len() * Q8_BLOCK_BYTES,
            QTensor::Q5 { blocks, .. } => blocks.len() * kquant::Q5_BLOCK_BYTES,
            QTensor::Q4K { blocks, .. } => blocks.len() * kquant::Q4K_BLOCK_BYTES,
        }
    }

    /// Bytes the four-row interleaved copy costs when one was built (`RUTRIX_REPACK` on and
    /// AVX2 present). It is a second copy of the weights, so a memory total that leaves it out
    /// under-reports by exactly this much.
    pub fn rep_nbytes(&self) -> usize {
        match self {
            QTensor::Q4 { rep: Some(r), .. } => r.nbytes(),
            QTensor::Q8 { rep: Some(r), .. } => r.nbytes(),
            _ => 0,
        }
    }

    /// Whether the decode matvec has a four-row interleaved copy to read.
    pub fn has_repack(&self) -> bool {
        matches!(self, QTensor::Q4 { rep: Some(_), .. })
    }

    pub fn kind(&self) -> &'static str {
        match self {
            QTensor::F32 { .. } => "F32",
            QTensor::Q4 { .. } => "Q4",
            QTensor::Q8 { .. } => "Q8",
            QTensor::Q5 { .. } => "Q5_0",
            QTensor::Q4K { .. } => "Q4_K",
        }
    }

    /// Build from a GGUF tensor payload.
    pub fn from_gguf(ty: u32, raw: &[u8], cols: usize, rows: usize) -> QTensor {
        // The block sizes and the quantizer's range are the numbers three entries in
        // `crates/burhan/library.proofs` state, and `crate::laws` compares them and
        // re-runs the proofs once per process. A load is the boundary where a file
        // meets those numbers, so it is where the check belongs: 0.06 s once, and
        // nothing on the per-row path.
        crate::laws::prove_once().expect("the laws this crate quantizes with do not hold");
        match ty {
            gguf::GGML_TYPE_F32 => {
                assert_eq!(raw.len(), cols * rows * 4, "F32 payload size");
                let data = raw
                    .as_chunks::<4>().0.iter()
                    .map(|b| f32::from_bits(u32::from_le_bytes([b[0], b[1], b[2], b[3]])))
                    .collect();
                QTensor::F32 { data, cols }
            }
            gguf::GGML_TYPE_Q4_0 => {
                assert_eq!(cols % Q4_BLOCK, 0, "Q4_0 row length must be a multiple of 32");
                assert_eq!(raw.len(), cols * rows / Q4_BLOCK * 18, "Q4_0 payload size");
                let mut blocks = Vec::with_capacity(raw.len() / 18);
                for b in raw.as_chunks::<18>().0 {
                    let mut qs = [0u8; 16];
                    qs.copy_from_slice(&b[2..18]);
                    // the file's f16 scale bytes are kept as they are: load is a pure copy
                    blocks.push(Q4Block { scale: u16::from_le_bytes([b[0], b[1]]), qs });
                }
                let rep = if crate::gemm::avx2_available()
                    && std::env::var("RUTRIX_REPACK").map(|v| v != "0").unwrap_or(true)
                {
                    Some(std::sync::Arc::new(q4::repack4(&blocks, cols / Q4_BLOCK)))
                } else {
                    None
                };
                QTensor::Q4 { blocks, cols, rep }
            }
            gguf::GGML_TYPE_Q8_0 => {
                assert_eq!(cols % Q8_BLOCK, 0, "Q8_0 row length must be a multiple of 32");
                assert_eq!(raw.len(), cols * rows / Q8_BLOCK * 34, "Q8_0 payload size");
                let mut blocks = Vec::with_capacity(raw.len() / 34);
                for b in raw.as_chunks::<34>().0 {
                    let mut qs = [0i8; 32];
                    for (q, &v) in qs.iter_mut().zip(&b[2..34]) {
                        *q = v as i8;
                    }
                    blocks.push(Q8Block { scale: u16::from_le_bytes([b[0], b[1]]), qs });
                }
                let rep = if crate::gemm::avx2_available()
                    && std::env::var("RUTRIX_REPACK").map(|v| v != "0").unwrap_or(true)
                {
                    Some(std::sync::Arc::new(q4::repack4_q8(&blocks, cols / Q8_BLOCK)))
                } else {
                    None
                };
                QTensor::Q8 { blocks, cols, rep }
            }
            // A native `Q6_K` (210 bytes per 256 weights, 0.8203 B/weight against Q8_0's
            // 1.0625) was built and measured and dropped: 13.19 GB/s on a standalone bench
            // (57 MB, one thread, best of 3) against a gate of 18, with the Q8 kernel it
            // would replace already at about 17. The format saves 23% of the bytes and the
            // kernel lost more than that, so this requantize stays. The next attempt has to
            // beat 18 GB/s before it is wired, and 32 weights at a time with two scales in
            // one vector is the shape it has to do it in.
            gguf::GGML_TYPE_Q6_K => {
                assert_eq!(cols % 256, 0, "Q6_K row length must be a multiple of 256");
                assert_eq!(raw.len(), cols * rows / 256 * 210, "Q6_K payload size");
                let mut blocks = Vec::with_capacity(cols * rows / Q8_BLOCK);
                let mut buf = [0.0f32; 256];
                for sb in raw.as_chunks::<210>().0 {
                    q6k_dequant_block(sb, &mut buf);
                    for g in buf.as_chunks::<Q8_BLOCK>().0 {
                        let mut amax = 0.0f32;
                        for &v in g {
                            amax = amax.max(v.abs());
                        }
                        // stored scale is f16: round first, then quantize against the value
                        // that will actually be stored
                        let scale_h = f16_from_f32(amax / 127.0);
                        let scale = f16_to_f32(scale_h);
                        let inv = if scale > 0.0 { 1.0 / scale } else { 0.0 };
                        let mut qs = [0i8; Q8_BLOCK];
                        for i in 0..Q8_BLOCK {
                            qs[i] = (g[i] * inv).round().clamp(-127.0, 127.0) as i8;
                        }
                        blocks.push(Q8Block { scale: scale_h, qs });
                    }
                }
                let rep = if crate::gemm::avx2_available()
                    && std::env::var("RUTRIX_REPACK").map(|v| v != "0").unwrap_or(true)
                {
                    Some(std::sync::Arc::new(q4::repack4_q8(&blocks, cols / Q8_BLOCK)))
                } else {
                    None
                };
                QTensor::Q8 { blocks, cols, rep }
            }
            gguf::GGML_TYPE_Q5_0 => {
                assert_eq!(cols % kquant::Q5_BLOCK, 0, "Q5_0 row length must be a multiple of 32");
                assert_eq!(raw.len(), cols * rows / kquant::Q5_BLOCK * kquant::Q5_BLOCK_BYTES, "Q5_0 payload size");
                let blocks = raw
                    .as_chunks::<{ kquant::Q5_BLOCK_BYTES }>()
                    .0
                    .iter()
                    .map(kquant::Q5Block::from_bytes)
                    .collect();
                QTensor::Q5 { blocks, cols }
            }
            gguf::GGML_TYPE_Q4_K => {
                assert_eq!(cols % kquant::Q4K_BLOCK, 0, "Q4_K row length must be a multiple of 256");
                assert_eq!(raw.len(), cols * rows / kquant::Q4K_BLOCK * kquant::Q4K_BLOCK_BYTES, "Q4_K payload size");
                let blocks = raw
                    .as_chunks::<{ kquant::Q4K_BLOCK_BYTES }>()
                    .0
                    .iter()
                    .map(kquant::Q4KBlock::from_bytes)
                    .collect();
                QTensor::Q4K { blocks, cols }
            }
            other => panic!("gguf: unsupported weight type {other} ({})", gguf::type_name(other)),
        }
    }

    /// Build from a GGUF tensor payload. `Q6_K` (the vocabulary projection of a real Q4_0
    /// file) is dequantized to f32 a super-block at a time and
    /// re-quantized to [`Q8Block`]: same memory as the Q8 output of the 0.5B file, and the
    /// extra rounding (6-bit values into 8 bits, about 0.4% of a block scale) is well
    /// inside the activation quantization the decode path already accepts. See
    /// [`q6k_dequant_block`].
    /// Dequantize one row into `out` (length must be `cols`).
    pub fn row_f32_into(&self, row: usize, out: &mut [f32]) {
        let cols = self.cols();
        assert_eq!(out.len(), cols, "row_f32_into: out length must equal cols");
        match self {
            QTensor::F32 { data, .. } => out.copy_from_slice(&data[row * cols..(row + 1) * cols]),
            QTensor::Q4 { blocks, .. } => {
                let bpr = cols / Q4_BLOCK;
                let bl = &blocks[row * bpr..(row + 1) * bpr];
                q4::dequant_blocks_into(bl, out);
            }
            QTensor::Q5 { blocks, .. } => {
                let bpr = cols / kquant::Q5_BLOCK;
                kquant::q5_dequant_into(&blocks[row * bpr..(row + 1) * bpr], out);
            }
            QTensor::Q4K { blocks, .. } => {
                let bpr = cols / kquant::Q4K_BLOCK;
                kquant::q4k_dequant_into(&blocks[row * bpr..(row + 1) * bpr], out);
            }
            QTensor::Q8 { blocks, .. } => {
                let bpr = cols / Q8_BLOCK;
                let bl = &blocks[row * bpr..(row + 1) * bpr];
                q8_dequant_blocks_into(bl, out);
            }
        }
    }

    pub fn row_f32(&self, row: usize) -> Vec<f32> {
        let mut v = vec![0.0f32; self.cols()];
        self.row_f32_into(row, &mut v);
        v
    }

    /// `sum_i dequant(w[row][i]) * x[i]`, scalar.
    pub fn row_dot_scalar(&self, row: usize, x: &[f32]) -> f32 {
        let cols = self.cols();
        assert_eq!(x.len(), cols, "row_dot: x length must equal cols");
        match self {
            QTensor::F32 { data, .. } => {
                let w = &data[row * cols..(row + 1) * cols];
                let mut s = 0.0f32;
                for i in 0..cols {
                    s += w[i] * x[i];
                }
                s
            }
            QTensor::Q4 { blocks, .. } => {
                let bpr = cols / Q4_BLOCK;
                q4::dot_scalar(&blocks[row * bpr..(row + 1) * bpr], x)
            }
            QTensor::Q5 { blocks, .. } => {
                let bpr = cols / kquant::Q5_BLOCK;
                kquant::q5_dot_f32(&blocks[row * bpr..(row + 1) * bpr], x)
            }
            QTensor::Q4K { blocks, .. } => {
                let bpr = cols / kquant::Q4K_BLOCK;
                kquant::q4k_dot_f32(&blocks[row * bpr..(row + 1) * bpr], x)
            }
            QTensor::Q8 { blocks, .. } => {
                let bpr = cols / Q8_BLOCK;
                let bl = &blocks[row * bpr..(row + 1) * bpr];
                let mut acc = 0.0f32;
                for (bi, blk) in bl.iter().enumerate() {
                    let xb = &x[bi * Q8_BLOCK..(bi + 1) * Q8_BLOCK];
                    let mut s = 0.0f32;
                    for j in 0..32 {
                        s += blk.qs[j] as f32 * xb[j];
                    }
                    acc += s * blk.scale_f32();
                }
                acc
            }
        }
    }

    /// `sum_i dequant(w[row][i]) * x[i]`, AVX2 when this CPU has it.
    pub fn row_dot(&self, row: usize, x: &[f32]) -> f32 {
        if !crate::gemm::avx2_available() {
            return self.row_dot_scalar(row, x);
        }
        let cols = self.cols();
        assert_eq!(x.len(), cols, "row_dot: x length must equal cols");
        match self {
            QTensor::F32 { data, .. } => {
                let w = &data[row * cols..(row + 1) * cols];
                unsafe { dot_f32_avx2(w, x) }
            }
            QTensor::Q4 { blocks, .. } => {
                let bpr = cols / Q4_BLOCK;
                q4::dot_avx2(&blocks[row * bpr..(row + 1) * bpr], x)
            }
            QTensor::Q5 { blocks, .. } => {
                let bpr = cols / kquant::Q5_BLOCK;
                kquant::q5_dot_f32(&blocks[row * bpr..(row + 1) * bpr], x)
            }
            QTensor::Q4K { blocks, .. } => {
                let bpr = cols / kquant::Q4K_BLOCK;
                kquant::q4k_dot_f32(&blocks[row * bpr..(row + 1) * bpr], x)
            }
            QTensor::Q8 { blocks, .. } => {
                let bpr = cols / Q8_BLOCK;
                unsafe { q8_dot_avx2(&blocks[row * bpr..(row + 1) * bpr], x) }
            }
        }
    }

    /// `out[r] = row_dot(r, x)`, single threaded. Used by the tests.
    pub fn matvec_st(&self, x: &[f32], out: &mut [f32]) {
        assert_eq!(out.len(), self.rows(), "matvec: out length must equal rows");
        for (r, o) in out.iter_mut().enumerate() {
            *o = self.row_dot(r, x);
        }
    }

    /// Dequantize `nrows` rows starting at `row0` into `out`, **transposed**:
    /// `out[p * nrows + j] = dequant(row0 + j)[p]`. `out.len()` must be `cols * nrows`.
    ///
    /// Retired from the prefill path (the Q4-native `matmul_into` decodes straight into
    /// the GEMM's packed layout now); kept because the tests check it against
    /// `row_f32`.
    pub fn dequant_rows_t_into(&self, row0: usize, nrows: usize, out: &mut [f32]) {
        let cols = self.cols();
        assert!(row0 + nrows <= self.rows(), "dequant_rows_t: row range out of bounds");
        assert_eq!(out.len(), cols * nrows, "dequant_rows_t: out length must equal cols*nrows");
        match self {
            QTensor::F32 { data, .. } => {
                for j in 0..nrows {
                    let row = &data[(row0 + j) * cols..(row0 + j + 1) * cols];
                    for (p, &v) in row.iter().enumerate() {
                        out[p * nrows + j] = v;
                    }
                }
            }
            QTensor::Q4 { blocks, .. } => {
                let bpr = cols / Q4_BLOCK;
                for j in 0..nrows {
                    let bl = &blocks[(row0 + j) * bpr..(row0 + j + 1) * bpr];
                    for (bi, blk) in bl.iter().enumerate() {
                        let s = blk.scale_f32();
                        let base = bi * Q4_BLOCK;
                        for q in 0..16 {
                            out[(base + q) * nrows + j] = ((blk.qs[q] & 0x0F) as i32 - 8) as f32 * s;
                            out[(base + q + 16) * nrows + j] = ((blk.qs[q] >> 4) as i32 - 8) as f32 * s;
                        }
                    }
                }
            }
            QTensor::Q5 { blocks, .. } => {
                let bpr = cols / kquant::Q5_BLOCK;
                let mut row = vec![0.0f32; cols];
                for j in 0..nrows {
                    kquant::q5_dequant_into(&blocks[(row0 + j) * bpr..(row0 + j + 1) * bpr], &mut row);
                    for (p, &v) in row.iter().enumerate() {
                        out[p * nrows + j] = v;
                    }
                }
            }
            QTensor::Q4K { blocks, .. } => {
                let bpr = cols / kquant::Q4K_BLOCK;
                let mut row = vec![0.0f32; cols];
                for j in 0..nrows {
                    kquant::q4k_dequant_into(&blocks[(row0 + j) * bpr..(row0 + j + 1) * bpr], &mut row);
                    for (p, &v) in row.iter().enumerate() {
                        out[p * nrows + j] = v;
                    }
                }
            }
            QTensor::Q8 { blocks, .. } => {
                let bpr = cols / Q8_BLOCK;
                for j in 0..nrows {
                    let bl = &blocks[(row0 + j) * bpr..(row0 + j + 1) * bpr];
                    for (bi, blk) in bl.iter().enumerate() {
                        let s = blk.scale_f32();
                        let base = bi * Q8_BLOCK;
                        for q in 0..32 {
                            out[(base + q) * nrows + j] = blk.qs[q] as f32 * s;
                        }
                    }
                }
            }
        }
    }

    /// `c[m x rows] = a[m x cols] * self^T`: the batched (prefill) counterpart of
    /// [`QTensor::matvec`]. Q4-native: the B panels are decoded from the packed weight
    /// blocks straight into the GEMM's packed layout (SIMD decode of one 16-row tile at a
    /// time, then a cache-hot transpose), so there is no transposed f32 copy of the whole
    /// matrix anywhere. Threads split the weight rows (the columns of `c`), so the decode
    /// and packing work divides evenly instead of being duplicated per thread; only the
    /// small `a` panel (m x k) is packed once per thread.
    ///
    /// The math is unchanged: f32 accumulation over the same dequantized values in the
    /// same k order as the f32 GEMM always used. Numbers differ from `matvec` only in
    /// floating-point summation order. Checked row by row against `matvec_st` in
    /// `tests/model.rs`.
    pub fn matmul_into(&self, a: &[f32], m: usize, c: &mut [f32], threads: usize) {
        self.matmul_into_opt(a, m, c, threads, None)
    }

    /// [`QTensor::matmul_into`] on a persistent pool: no thread spawn per GEMM.
    pub fn matmul_into_pool(&self, a: &[f32], m: usize, c: &mut [f32], pool: &Pool) {
        self.matmul_into_opt(a, m, c, pool.threads(), Some(pool))
    }

    fn matmul_into_opt(&self, a: &[f32], m: usize, c: &mut [f32], threads: usize, pool: Option<&Pool>) {
        let k = self.cols();
        let n = self.rows();
        assert_eq!(a.len(), m * k, "matmul: a must be m x cols");
        assert_eq!(c.len(), m * n, "matmul: c must be m x rows");
        if m == 0 || n == 0 {
            return;
        }
        let has_avx2 = crate::gemm::avx2_available();
        match self {
            QTensor::F32 { data, .. } => {
                let pack = move |pc: usize, kc: usize, jc: usize, nc: usize, buf: &mut [f32]| {
                    pack_b_f32(data, k, pc, kc, jc, nc, n, buf);
                };
                if has_avx2 {
                    match pool {
                        Some(p) => crate::gemm::sgemm_packed_bq_avx2_pool(a, c, m, k, n, p, &pack),
                        None => crate::gemm::sgemm_packed_bq_avx2(a, c, m, k, n, threads, &pack),
                    }
                } else {
                    crate::gemm::sgemm_packed_bq_scalar(a, c, m, k, n, threads, &pack);
                }
            }
            QTensor::Q4 { blocks, .. } => {
                let bpr = k / Q4_BLOCK;
                let pack = move |pc: usize, kc: usize, jc: usize, nc: usize, buf: &mut [f32]| {
                    pack_b_q4(blocks, bpr, pc, kc, jc, nc, n, buf);
                };
                if has_avx2 {
                    match pool {
                        Some(p) => crate::gemm::sgemm_packed_bq_avx2_pool(a, c, m, k, n, p, &pack),
                        None => crate::gemm::sgemm_packed_bq_avx2(a, c, m, k, n, threads, &pack),
                    }
                } else {
                    crate::gemm::sgemm_packed_bq_scalar(a, c, m, k, n, threads, &pack);
                }
            }
            QTensor::Q5 { blocks, .. } => {
                let bpr = k / kquant::Q5_BLOCK;
                let pack = move |pc: usize, kc: usize, jc: usize, nc: usize, buf: &mut [f32]| {
                    pack_b_q5(blocks, bpr, pc, kc, jc, nc, n, buf);
                };
                if has_avx2 {
                    match pool {
                        Some(p) => crate::gemm::sgemm_packed_bq_avx2_pool(a, c, m, k, n, p, &pack),
                        None => crate::gemm::sgemm_packed_bq_avx2(a, c, m, k, n, threads, &pack),
                    }
                } else {
                    crate::gemm::sgemm_packed_bq_scalar(a, c, m, k, n, threads, &pack);
                }
            }
            QTensor::Q4K { blocks, .. } => {
                let bpr = k / kquant::Q4K_BLOCK;
                let pack = move |pc: usize, kc: usize, jc: usize, nc: usize, buf: &mut [f32]| {
                    pack_b_q4k(blocks, bpr, pc, kc, jc, nc, n, buf);
                };
                if has_avx2 {
                    match pool {
                        Some(p) => crate::gemm::sgemm_packed_bq_avx2_pool(a, c, m, k, n, p, &pack),
                        None => crate::gemm::sgemm_packed_bq_avx2(a, c, m, k, n, threads, &pack),
                    }
                } else {
                    crate::gemm::sgemm_packed_bq_scalar(a, c, m, k, n, threads, &pack);
                }
            }
            QTensor::Q8 { blocks, .. } => {
                let bpr = k / Q8_BLOCK;
                let pack = move |pc: usize, kc: usize, jc: usize, nc: usize, buf: &mut [f32]| {
                    pack_b_q8(blocks, bpr, pc, kc, jc, nc, n, buf);
                };
                if has_avx2 {
                    match pool {
                        Some(p) => crate::gemm::sgemm_packed_bq_avx2_pool(a, c, m, k, n, p, &pack),
                        None => crate::gemm::sgemm_packed_bq_avx2(a, c, m, k, n, threads, &pack),
                    }
                } else {
                    crate::gemm::sgemm_packed_bq_scalar(a, c, m, k, n, threads, &pack);
                }
            }
        }
    }

    /// Integer prefill GEMM (`c[m x rows] = a[m x cols] * self^T`): activations quantized to Q8
    /// once, then the 4-row interleaved Q4 kernel with `maddubs`, no f32 dequantization and no
    /// B packing. Returns `false` (nothing written) when this tensor has no repacked copy or its
    /// row count is not a multiple of 4; the caller then uses the f32 GEMM. The numbers are
    /// the decode path's arithmetic (activation Q8 rounding included), so they differ from
    /// the f32 GEMM by the activation quantization error, like decode does.
    pub fn matmul_prefill_int(&self, a: &[f32], m: usize, c: &mut [f32], pool: &Pool) -> bool {
        let (rep, k, n) = match self {
            QTensor::Q4 { rep: Some(rep), cols, .. } => (rep, *cols, self.rows()),
            _ => return false,
        };
        if n % 4 != 0 || m == 0 || !crate::gemm::avx2_available() {
            return false;
        }
        assert_eq!(a.len(), m * k, "matmul_prefill_int: a must be m x cols");
        assert_eq!(c.len(), m * n, "matmul_prefill_int: c must be m x rows");
        let nb = k / Q4_BLOCK;
        // quantize the activation rows in parallel into one shared buffer
        let mut act = q4::ActQ8 { m, k, qs: vec![0i8; m * k], scales: vec![0.0; m * nb], corr: vec![[0; 4]; m * nb] };
        {
            let (qp, sp, cp) = (act.qs.as_mut_ptr() as usize, act.scales.as_mut_ptr() as usize, act.corr.as_mut_ptr() as usize);
            let t = pool.threads().min(m).max(1);
            let per = m.div_ceil(t);
            pool.run(&move |i: usize| {
                let (r0, r1) = ((i * per).min(m), ((i + 1) * per).min(m));
                let mut x = q4::XQ8::new();
                for r in r0..r1 {
                    q4::quantize_x_into(&a[r * k..(r + 1) * k], &mut x);
                    // SAFETY: row r of each buffer belongs to this participant alone.
                    unsafe {
                        std::ptr::copy_nonoverlapping(x.qs.as_ptr(), (qp as *mut i8).add(r * k), k);
                        std::ptr::copy_nonoverlapping(x.scales.as_ptr(), (sp as *mut f32).add(r * nb), nb);
                        for b in 0..nb {
                            let sum: i32 = x.qs[b * Q4_BLOCK..(b + 1) * Q4_BLOCK].iter().map(|&v| v as i32).sum();
                            *(cp as *mut [i32; 4]).add(r * nb + b) = [8 * sum, 0, 0, 0];
                        }
                    }
                }
            });
        }
        let groups = rep.groups;
        let t = pool.threads().min(groups).max(1);
        let per = groups.div_ceil(t);
        let c_addr = c.as_mut_ptr() as usize;
        let act_ref = &act;
        pool.run(&move |i: usize| {
            let (g0, g1) = ((i * per).min(groups), ((i + 1) * per).min(groups));
            if g0 < g1 {
                for r in 0..m {
                    // SAFETY: columns [4*g0, 4*g1) of C belong to this participant alone.
                    unsafe { std::ptr::write_bytes((c_addr as *mut f32).add(r * n + g0 * 4), 0, (g1 - g0) * 4) };
                }
                q4::gemm_rep4_int_groups(rep, act_ref, c_addr, n, g0, g1);
            }
        });
        true
    }

    /// `c[m x rows] = a[m x cols] * self^T` through the **integer** dot: every row of `a`
    /// is quantized to Q8 once, then each weight row is streamed from RAM once and dotted
    /// against all `m` activation rows while it is still in L1. This is the batched form of
    /// the decode matvec, so its output matches `m` separate [`QTensor::matvec`] calls
    /// bit for bit (same integer dot, same order), which is what speculative decoding needs
    /// to check draft tokens against the target's own greedy picks. [`QTensor::matmul_into`]
    /// is the f32 form (the prefill GEMM), which pays a per-call f32 panel for every weight
    /// byte and is therefore much more expensive when `m` is small.
    pub fn matmul_int(&self, a: &[f32], m: usize, c: &mut [f32], pool: &Pool) {
        let k = self.cols();
        let n = self.rows();
        assert_eq!(a.len(), m * k, "matmul_int: a must be m x cols");
        assert_eq!(c.len(), m * n, "matmul_int: c must be m x rows");
        if m == 0 || n == 0 {
            return;
        }
        if matches!(self, QTensor::F32 { .. }) {
            // F32 has no integer dot, and the f32 GEMM sums in a different order than the
            // per-row dot `matvec` uses, so delegating to `matmul_into` broke this
            // function's "bit for bit with m separate matvec calls" contract. Do the
            // row dot instead: same values, same order, same result.
            for j in 0..m {
                let x = &a[j * k..(j + 1) * k];
                for r in 0..n {
                    c[j * n + r] = self.row_dot(r, x);
                }
            }
            return;
        }
        // A Q4 tensor that carries the four-row repack must go through the same kernel the
        // decode matvec uses (`q4::dot_rep4`), not the single-row dot: the two sum in
        // different orders, and a difference of 1e-7 relative at layer 0 is 4e-4 by layer
        // 21 and 0.4 in the logits - enough to flip an argmax, which is what a speculative
        // verification pass reads. Measured on the 0.5B file: `dot_q4xq8` and `dot_rep4`
        // disagree by up to 1.5e-5 on a dot of 130, and a single token through both paths
        // ended 0.166 apart in the logits.
        if let QTensor::Q4 { rep: Some(rep), .. } = self {
            let groups = rep.groups;
            let c_addr = c.as_mut_ptr() as usize;
            let nt = pool.threads().min(m).max(1);
            pool.run(&|t: usize| {
                let mut j = t;
                while j < m {
                    let xq = q4::quantize_x(&a[j * k..(j + 1) * k]);
                    // SAFETY: row j of `c` is this participant's alone.
                    let dst = unsafe { std::slice::from_raw_parts_mut((c_addr as *mut f32).add(j * n), n) };
                    if groups > 0 {
                        q4::dot_rep4(rep, 0, groups, &xq, &mut dst[..groups * 4]);
                    }
                    for r in groups * 4..n {
                        dst[r] = self.row_dot_xq8(r, &xq);
                    }
                    j += nt;
                }
            });
            return;
        }
        let xq: Vec<q4::XQ8> = (0..m).map(|r| q4::quantize_x(&a[r * k..(r + 1) * k])).collect();
        let t = pool.threads().min(n);
        let rows_per = n.div_ceil(t);
        let c_addr = c.as_mut_ptr() as usize;
        let xq_ref = &xq;
        pool.run(&move |i: usize| {
            let r0 = i * rows_per;
            let r1 = ((i + 1) * rows_per).min(n);
            for r in r0..r1 {
                for (j, x) in xq_ref.iter().enumerate() {
                    let v = self.row_dot_xq8(r, x);
                    // SAFETY: each participant writes a disjoint, in-bounds row range of `c`
                    // (column r of the m x n block), so no two writes overlap.
                    unsafe { *(c_addr as *mut f32).add(j * n + r) = v };
                }
            }
        });
    }

    /// `out[r] = row_dot(r, x)` with the rows split across `pool`.
    ///
    /// For Q4 and Q8 weights this is the integer path: `x` is quantized to Q8 once
    /// (`q4::quantize_x`) and every row uses the integer dot (Q4: `_mm256_maddubs_epi16`
    /// on the raw nibbles; Q8: sign-extended `_mm256_madd_epi16`). The result differs from
    /// the f32 [`QTensor::row_dot`] by the activation's quantization error; that is checked
    /// in the tests and on every run (logits, greedy answers, perplexity). F32 weights keep
    /// the plain f32 dot.
    pub fn matvec(&self, pool: &Pool, x: &[f32], out: &mut [f32]) {
        let rows = self.rows();
        assert_eq!(out.len(), rows, "matvec: out length must equal rows");
        assert_eq!(x.len(), self.cols(), "matvec: x length must equal cols");
        match self {
            QTensor::F32 { .. } => self.matvec_rows(pool, out, &|t, r| t.row_dot(r, x)),
            QTensor::Q4 { .. } | QTensor::Q8 { .. } | QTensor::Q5 { .. } | QTensor::Q4K { .. } => {
                let xq = q4::quantize_x(x);
                self.matvec_xq(pool, &xq, out);
            }
        }
    }

    /// [`QTensor::matvec`] with the activation already quantized: the decode hot loop
    /// quantizes each activation once per layer into a reused scratch
    /// (`q4::quantize_x_into`), feeds every matvec that reads it, and never touches the
    /// heap per token. Same integer dots, same order, so the result is bit-identical to
    /// [`QTensor::matvec`].
    pub fn matvec_xq(&self, pool: &Pool, xq: &q4::XQ8, out: &mut [f32]) {
        let rows = self.rows();
        assert_eq!(out.len(), rows, "matvec_xq: out length must equal rows");
        assert_eq!(xq.qs.len(), self.cols(), "matvec_xq: xq length must equal cols");
        match self {
            QTensor::F32 { .. } => {
                // F32 has no integer kernel. Dequantize the activation and use the f32
                // dot: this used to panic, which killed every F32-weight GGUF on its
                // first decoded token. The decode path calls `matvec_decode`, which
                // uses the original activation instead of the quantized one.
                let x = xq.dequantize();
                self.matvec_rows(pool, out, &|t, r| t.row_dot(r, &x));
            }
            QTensor::Q4 { rep: Some(rep), .. } => {
                // 4-row interleaved kernel: threads split the row groups; the (rows % 4)
                // leftover rows go through the plain per-row dot on thread 0.
                let groups = rep.groups;
                let t = pool.threads().min(groups.max(1));
                let per = groups.div_ceil(t.max(1));
                let out_addr = out.as_mut_ptr() as usize;
                pool.run(&move |i: usize| {
                    let g0 = (i * per).min(groups);
                    let g1 = ((i + 1) * per).min(groups);
                    if g0 < g1 {
                        // SAFETY: each participant writes a disjoint, in-bounds row range.
                        let o = unsafe { std::slice::from_raw_parts_mut((out_addr as *mut f32).add(g0 * 4), (g1 - g0) * 4) };
                        q4::dot_rep4(rep, g0, g1, xq, o);
                    }
                    if i == 0 {
                        for r in groups * 4..rows {
                            let v = self.row_dot_xq8(r, xq);
                            unsafe { *(out_addr as *mut f32).add(r) = v };
                        }
                    }
                });
            }
            QTensor::Q8 { rep: Some(rep), blocks, .. } => {
                // 4-row interleaved kernel: the activation block is loaded once and spent
                // on four rows. The (rows % 4) leftover rows go through the single-row dot
                // on thread 0, the same split the Q4 path makes.
                let groups = rep.groups;
                let bpr = rep.bpr;
                let rows = blocks.len() / bpr;
                let t = pool.threads().min(groups.max(1));
                let per = groups.div_ceil(t.max(1));
                let out_addr = out.as_mut_ptr() as usize;
                let blocks_addr = blocks.as_ptr() as usize;
                pool.run(&move |i: usize| {
                    let g0 = (i * per).min(groups);
                    let g1 = ((i + 1) * per).min(groups);
                    if g0 < g1 {
                        // SAFETY: each participant writes a disjoint, in-bounds row range.
                        let o = unsafe { std::slice::from_raw_parts_mut((out_addr as *mut f32).add(g0 * 4), (g1 - g0) * 4) };
                        unsafe { q4::dot_rep4_q8(rep, g0, g1, xq, o) };
                    }
                    if i == 0 && groups * 4 < rows {
                        // SAFETY: the tail rows sit outside every group and are written once.
                        let b = unsafe { std::slice::from_raw_parts(blocks_addr as *const Q8Block, rows * bpr) };
                        let o = unsafe { std::slice::from_raw_parts_mut((out_addr as *mut f32).add(groups * 4), rows - groups * 4) };
                        unsafe { q8_matvec_rows(&b[groups * 4 * bpr..], bpr, xq, o) };
                    }
                });
            }
            QTensor::Q8 { blocks, cols, .. } => {
                // The row loop has to live inside a `target_feature` function: LLVM will not
                // inline the AVX2 kernel into a caller without those features, so a per-row
                // call through the generic path costs 1.45x on the 151936-row head (16.4
                // GB/s against 23.5 for the same work in one call).
                let bpr = cols / Q8_BLOCK;
                let rows = blocks.len() / bpr;
                let t = pool.threads().min(rows.max(1));
                let rows_per = rows.div_ceil(t.max(1));
                let out_addr = out.as_mut_ptr() as usize;
                let avx2 = crate::gemm::avx2_available();
                pool.run(&move |i: usize| {
                    let r0 = (i * rows_per).min(rows);
                    let r1 = ((i + 1) * rows_per).min(rows);
                    if r0 >= r1 {
                        return;
                    }
                    let bl = &blocks[r0 * bpr..r1 * bpr];
                    // SAFETY: each participant writes a disjoint, in-bounds row range.
                    let o = unsafe { std::slice::from_raw_parts_mut((out_addr as *mut f32).add(r0), r1 - r0) };
                    if avx2 {
                        // SAFETY: AVX2 was probed once, outside the row loop.
                        unsafe { q8_matvec_rows(bl, bpr, xq, o) };
                    } else {
                        for (k, slot) in o.iter_mut().enumerate() {
                            *slot = q8_dot_xq8_scalar(&bl[k * bpr..(k + 1) * bpr], xq);
                        }
                    }
                });
            }
            QTensor::Q5 { blocks, cols } => {
                // Same reason as the Q8 arm above: the row loop has to live inside a
                // `target_feature` function or the kernel is called once per row.
                let bpr = cols / kquant::Q5_BLOCK;
                let rows = blocks.len() / bpr;
                let t = pool.threads().min(rows.max(1));
                let rows_per = rows.div_ceil(t.max(1));
                let out_addr = out.as_mut_ptr() as usize;
                let avx2 = crate::gemm::avx2_available();
                pool.run(&move |i: usize| {
                    let r0 = (i * rows_per).min(rows);
                    let r1 = ((i + 1) * rows_per).min(rows);
                    if r0 >= r1 {
                        return;
                    }
                    let bl = &blocks[r0 * bpr..r1 * bpr];
                    // SAFETY: each participant writes a disjoint, in-bounds row range.
                    let o = unsafe { std::slice::from_raw_parts_mut((out_addr as *mut f32).add(r0), r1 - r0) };
                    if avx2 {
                        // SAFETY: AVX2 was probed once, outside the row loop.
                        unsafe { kquant::q5_matvec_rows(bl, bpr, xq, o) };
                    } else {
                        for (k, slot) in o.iter_mut().enumerate() {
                            *slot = kquant::q5_dot_xq8(&bl[k * bpr..(k + 1) * bpr], xq);
                        }
                    }
                });
            }
            QTensor::Q4K { blocks, cols } => {
                let bpr = cols / kquant::Q4K_BLOCK;
                let rows = blocks.len() / bpr;
                let t = pool.threads().min(rows.max(1));
                let rows_per = rows.div_ceil(t.max(1));
                let out_addr = out.as_mut_ptr() as usize;
                let avx2 = crate::gemm::avx2_available();
                pool.run(&move |i: usize| {
                    let r0 = (i * rows_per).min(rows);
                    let r1 = ((i + 1) * rows_per).min(rows);
                    if r0 >= r1 {
                        return;
                    }
                    let bl = &blocks[r0 * bpr..r1 * bpr];
                    // SAFETY: each participant writes a disjoint, in-bounds row range.
                    let o = unsafe { std::slice::from_raw_parts_mut((out_addr as *mut f32).add(r0), r1 - r0) };
                    if avx2 {
                        // SAFETY: AVX2 was probed once, outside the row loop.
                        unsafe { kquant::q4k_matvec_rows(bl, bpr, xq, o) };
                    } else {
                        for (k, slot) in o.iter_mut().enumerate() {
                            *slot = kquant::q4k_dot_xq8(&bl[k * bpr..(k + 1) * bpr], xq);
                        }
                    }
                });
            }
            QTensor::Q4 { .. } => {
                self.matvec_rows(pool, out, &|t, r| t.row_dot_xq8(r, xq));
            }
        }
    }

    /// `out[r] = row_dot(r, x)` (the f32 reference dot, no activation quantization) with
    /// the rows split across `pool`. The batched-prefill equivalence check compares f32
    /// against f32 through this; the production decode path uses [`QTensor::matvec`].
    /// The decode path's matvec: [`QTensor::matvec_xq`] for the quantized formats, the
    /// plain f32 dot for F32 weights (so a GGUF stored as F32 decodes at all).
    pub fn matvec_decode(&self, pool: &Pool, xq: &q4::XQ8, x: &[f32], out: &mut [f32]) {
        assert_eq!(out.len(), self.rows(), "matvec_decode: out length must equal rows");
        assert_eq!(x.len(), self.cols(), "matvec_decode: x length must equal cols");
        match self {
            QTensor::F32 { .. } => self.matvec_rows(pool, out, &|t, r| t.row_dot(r, x)),
            _ => self.matvec_xq(pool, xq, out),
        }
    }

    pub fn matvec_ref(&self, pool: &Pool, x: &[f32], out: &mut [f32]) {
        assert_eq!(out.len(), self.rows(), "matvec_ref: out length must equal rows");
        assert_eq!(x.len(), self.cols(), "matvec_ref: x length must equal cols");
        self.matvec_rows(pool, out, &|t, r| t.row_dot(r, x));
    }

    /// Integer-path row dot: `sum_i dequant(w[row][i]) * x_i` for `xq = quantize_x(x)`.
    pub fn row_dot_xq8(&self, row: usize, xq: &q4::XQ8) -> f32 {
        match self {
            QTensor::Q4 { blocks, cols, .. } => {
                let bpr = cols / Q4_BLOCK;
                q4::dot_q4xq8(&blocks[row * bpr..(row + 1) * bpr], xq)
            }
            QTensor::Q5 { blocks, cols } => {
                let bpr = cols / kquant::Q5_BLOCK;
                kquant::q5_dot_xq8(&blocks[row * bpr..(row + 1) * bpr], xq)
            }
            QTensor::Q4K { blocks, cols } => {
                let bpr = cols / kquant::Q4K_BLOCK;
                kquant::q4k_dot_xq8(&blocks[row * bpr..(row + 1) * bpr], xq)
            }
            QTensor::Q8 { blocks, cols, .. } => {
                let bpr = cols / Q8_BLOCK;
                q8_dot_xq8(&blocks[row * bpr..(row + 1) * bpr], xq)
            }
            QTensor::F32 { .. } => panic!("row_dot_xq8: F32 weights use row_dot"),
        }
    }

    fn matvec_rows(&self, pool: &Pool, out: &mut [f32], f: &(dyn Fn(&QTensor, usize) -> f32 + Sync)) {
        let rows = self.rows();
        let t = pool.threads().min(rows.max(1));
        let rows_per = rows.div_ceil(t);
        let out_addr = out.as_mut_ptr() as usize;
        pool.run(&move |i: usize| {
            let r0 = i * rows_per;
            let r1 = ((i + 1) * rows_per).min(rows);
            for r in r0..r1 {
                let v = f(self, r);
                // SAFETY: each participant writes a disjoint, in-bounds row range of `out`.
                unsafe { *(out_addr as *mut f32).add(r) = v };
            }
        });
    }
}

// ---------------------------------------------------------------- packed-B producers
//
// Each fills `buf` with the panel B[pc..pc+kc, jc..jc+nc] of B = W^T (W = the weight
// matrix, n rows x k cols) in the GEMM's NR-interleaved packed layout. The decode runs
// one 16-row tile at a time: weights are read contiguously and expanded with SIMD into a
// 16 x KC f32 tile (16 KB, cache-hot), then the tile is transposed into the packed
// order. Per element that is a SIMD decode plus one cached scalar copy, once, on the
// thread that owns those rows.

/// 16-row tile used by the pack producers: NR rows x KC columns of f32.
type BTile = [f32; 16 * KC];

fn pack_tile_transpose(tile: &BTile, rows_here: usize, kc: usize, o: &mut usize, buf: &mut [f32]) {
    for p in 0..kc {
        for j in 0..crate::gemm::NR {
            buf[*o] = if j < rows_here { tile[j * KC + p] } else { 0.0 };
            *o += 1;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn pack_b_q4(blocks: &[Q4Block], bpr: usize, pc: usize, kc: usize, jc: usize, nc: usize, nrows: usize, buf: &mut [f32]) {
    debug_assert_eq!(pc % Q4_BLOCK + kc % Q4_BLOCK, 0, "Q4 pack bounds must be block aligned");
    let mut tile: BTile = [0.0; 16 * KC];
    let mut o = 0;
    let mut jr = 0;
    while jr < nc {
        let rows_here = crate::gemm::NR.min(nc - jr).min(nrows - jc - jr);
        for j in 0..rows_here {
            let row = jc + jr + j;
            let bl = &blocks[row * bpr + pc / Q4_BLOCK..row * bpr + (pc + kc) / Q4_BLOCK];
            q4::dequant_blocks_into(bl, &mut tile[j * KC..j * KC + kc]);
        }
        pack_tile_transpose(&tile, rows_here, kc, &mut o, buf);
        jr += crate::gemm::NR;
    }
    debug_assert!(o <= buf.len());
}

#[allow(clippy::too_many_arguments)]

#[allow(clippy::too_many_arguments)]
fn pack_b_q5(blocks: &[kquant::Q5Block], bpr: usize, pc: usize, kc: usize, jc: usize, nc: usize, nrows: usize, buf: &mut [f32]) {
    let mut tile: BTile = [0.0; 16 * KC];
    let mut o = 0;
    let mut jr = 0;
    while jr < nc {
        let rows_here = crate::gemm::NR.min(nc - jr).min(nrows - jc - jr);
        for j in 0..rows_here {
            let row = jc + jr + j;
            let bl = &blocks[row * bpr + pc / kquant::Q5_BLOCK..row * bpr + (pc + kc) / kquant::Q5_BLOCK];
            kquant::q5_dequant_into(bl, &mut tile[j * KC..j * KC + kc]);
        }
        pack_tile_transpose(&tile, rows_here, kc, &mut o, buf);
        jr += crate::gemm::NR;
    }
    debug_assert!(o <= buf.len());
}

fn pack_b_q4k(blocks: &[kquant::Q4KBlock], bpr: usize, pc: usize, kc: usize, jc: usize, nc: usize, nrows: usize, buf: &mut [f32]) {
    let mut tile: BTile = [0.0; 16 * KC];
    let mut o = 0;
    let mut jr = 0;
    while jr < nc {
        let rows_here = crate::gemm::NR.min(nc - jr).min(nrows - jc - jr);
        for j in 0..rows_here {
            let row = jc + jr + j;
            let bl = &blocks[row * bpr + pc / kquant::Q4K_BLOCK..row * bpr + (pc + kc) / kquant::Q4K_BLOCK];
            kquant::q4k_dequant_into(bl, &mut tile[j * KC..j * KC + kc]);
        }
        pack_tile_transpose(&tile, rows_here, kc, &mut o, buf);
        jr += crate::gemm::NR;
    }
    debug_assert!(o <= buf.len());
}

fn pack_b_q8(blocks: &[Q8Block], bpr: usize, pc: usize, kc: usize, jc: usize, nc: usize, nrows: usize, buf: &mut [f32]) {
    let mut tile: BTile = [0.0; 16 * KC];
    let mut o = 0;
    let mut jr = 0;
    while jr < nc {
        let rows_here = crate::gemm::NR.min(nc - jr).min(nrows - jc - jr);
        for j in 0..rows_here {
            let row = jc + jr + j;
            let bl = &blocks[row * bpr + pc / Q8_BLOCK..row * bpr + (pc + kc) / Q8_BLOCK];
            q8_dequant_blocks_into(bl, &mut tile[j * KC..j * KC + kc]);
        }
        pack_tile_transpose(&tile, rows_here, kc, &mut o, buf);
        jr += crate::gemm::NR;
    }
    debug_assert!(o <= buf.len());
}

#[allow(clippy::too_many_arguments)]
fn pack_b_f32(data: &[f32], k: usize, pc: usize, kc: usize, jc: usize, nc: usize, nrows: usize, buf: &mut [f32]) {
    let mut tile: BTile = [0.0; 16 * KC];
    let mut o = 0;
    let mut jr = 0;
    while jr < nc {
        let rows_here = crate::gemm::NR.min(nc - jr).min(nrows - jc - jr);
        for j in 0..rows_here {
            let row = jc + jr + j;
            tile[j * KC..j * KC + kc].copy_from_slice(&data[row * k + pc..row * k + pc + kc]);
        }
        pack_tile_transpose(&tile, rows_here, kc, &mut o, buf);
        jr += crate::gemm::NR;
    }
    debug_assert!(o <= buf.len());
}

/// Expand Q8 blocks into `out` (length `blocks.len() * 32`), contiguous per block. The
/// Q8 counterpart of [`q4::dequant_blocks_into`]: the hot decode of the prefill GEMM's
/// Q8 B-panel packing, AVX2 when this CPU has it.
pub fn q8_dequant_blocks_into(blocks: &[Q8Block], out: &mut [f32]) {
    assert_eq!(out.len(), blocks.len() * Q8_BLOCK, "q8_dequant_blocks_into: out length");
    if crate::gemm::avx2_available() {
        unsafe { q8_dequant_blocks_avx2(blocks, out) }
    } else {
        for (bi, blk) in blocks.iter().enumerate() {
            let s = blk.scale_f32();
            let o = &mut out[bi * Q8_BLOCK..(bi + 1) * Q8_BLOCK];
            for q in 0..32 {
                o[q] = blk.qs[q] as f32 * s;
            }
        }
    }
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn q8_dequant_blocks_avx2(blocks: &[Q8Block], out: &mut [f32]) {
    for (bi, blk) in blocks.iter().enumerate() {
        let q = _mm256_loadu_si256(blk.qs.as_ptr() as *const __m256i); // 32 x i8
        let s = _mm256_cvtph_ps(_mm_set1_epi16(blk.scale as i16));
        let o = out.as_mut_ptr().add(bi * Q8_BLOCK);
        let lo = _mm256_castsi256_si128(q);
        let hi = _mm256_extracti128_si256(q, 1);
        _mm256_storeu_ps(o, _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(lo)), s));
        _mm256_storeu_ps(o.add(8), _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128(lo, 8))), s));
        _mm256_storeu_ps(o.add(16), _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(hi)), s));
        _mm256_storeu_ps(o.add(24), _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128(hi, 8))), s));
    }
}

/// Integer Q8 x Q8 dot for the integer decode path: `sum_i dequant(w_i) * x_i` where both
/// sides are Q8 blocks. Sign-extend to i16 and `_mm256_madd_epi16`; exact per block.
///
/// The scalar path is its own function, [`q8_dot_xq8_scalar`], so a test can compare the
/// AVX2 kernel against it on any machine. When the scalar body lived in the `else` arm
/// here, a test that compared this function with `q8_dot_xq8_v2` was comparing the kernel
/// with itself on every machine that has AVX2 - which is every machine that runs the
/// tests - and the assertion could not fail.
pub fn q8_dot_xq8(blocks: &[Q8Block], xq: &q4::XQ8) -> f32 {
    assert_eq!(xq.scales.len(), blocks.len(), "q8_dot_xq8: block count mismatch");
    if crate::gemm::avx2_available() {
        unsafe { q8_dot_xq8_v2(blocks, xq) }
    } else {
        q8_dot_xq8_scalar(blocks, xq)
    }
}

/// The scalar Q8 x Q8 dot: the same algebra as [`q8_dot_xq8_v2`] in `f32`, one block at a
/// time. Public so a test can hold the AVX2 kernel against it wherever AVX2 exists.
pub fn q8_dot_xq8_scalar(blocks: &[Q8Block], xq: &q4::XQ8) -> f32 {
    assert_eq!(xq.scales.len(), blocks.len(), "q8_dot_xq8_scalar: block count mismatch");
    let mut acc = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let xb = &xq.qs[bi * Q8_BLOCK..(bi + 1) * Q8_BLOCK];
        let mut s = 0i32;
        for j in 0..32 {
            s += blk.qs[j] as i32 * xb[j] as i32;
        }
        acc += blk.scale_f32() * xq.scales[bi] * s as f32;
    }
    acc
}

#[target_feature(enable = "avx2,fma,f16c")]
pub unsafe fn q8_dot_xq8_avx2(blocks: &[Q8Block], xq: &q4::XQ8) -> f32 {
    let mut acc = 0.0f32;
    for (bi, blk) in blocks.iter().enumerate() {
        let w = _mm256_loadu_si256(blk.qs.as_ptr() as *const __m256i); // 32 x i8
        let x = _mm256_loadu_si256(xq.qs.as_ptr().add(bi * Q8_BLOCK) as *const __m256i);
        let s = _mm256_add_epi32(
            _mm256_madd_epi16(
                _mm256_cvtepi8_epi16(_mm256_castsi256_si128(w)),
                _mm256_cvtepi8_epi16(_mm256_castsi256_si128(x)),
            ),
            _mm256_madd_epi16(
                _mm256_cvtepi8_epi16(_mm256_extracti128_si256(w, 1)),
                _mm256_cvtepi8_epi16(_mm256_extracti128_si256(x, 1)),
            ),
        );
        let v = _mm_add_epi32(_mm256_castsi256_si128(s), _mm256_extracti128_si256(s, 1));
        let v = _mm_add_epi32(v, _mm_srli_si128(v, 8));
        let v = _mm_add_epi32(v, _mm_srli_si128(v, 4));
        acc += crate::f16::hw(blk.scale) * xq.scales[bi] * _mm_cvtsi128_si32(v) as f32;
    }
    acc
}

/// A whole Q8 matvec row range in one `target_feature` function: the kernel body is
/// inlined into the row loop by construction, because both are compiled with the same
/// features. Called per row through the generic dispatch it costs 1.45x, which is the
/// difference between 16.1 and 23.4 GB/s on the 151936-row head.
///
/// **The row loop must live inside this function.** LLVM will not inline a
/// `#[target_feature]` function into a caller that does not have those features, so a caller
/// that loops over rows and calls this once per row pays a call per row *and* loses the
/// overlap of the next row's loads with the current row's arithmetic. That is the whole
/// reason the earlier fixed-loop attempt measured zero: the loop was outside. Anyone
/// "simplifying" this back into a per-row call loses the gain.
///
/// **The ceiling, and whose it is.** This runs on the output head, the one tensor every token
/// reads whole: 144.6 MB for the 0.5B. Measured on the review box in one interleaved session,
/// before and after the loop moved inside: 8.03-8.06 ms/pass = 17.9-18.0 GB/s against
/// 5.43-5.58 ms/pass = 25.9-26.6 GB/s. The review box streams 44-57 GB/s; the owner's machine
/// is two channels at 20-25 GB/s, which is where this kernel now sits - **on that machine the
/// head is memory-bound and a round aimed at this loop cannot pay.** The next gain on the head
/// has to come from reading fewer bytes (a smaller head, or a format with a smaller block),
/// not from the loop.
#[target_feature(enable = "avx2,fma,f16c")]
pub unsafe fn q8_matvec_rows(blocks: &[Q8Block], bpr: usize, xq: &q4::XQ8, out: &mut [f32]) {
    assert_eq!(xq.scales.len(), bpr, "q8_matvec_rows: block count mismatch");
    assert_eq!(xq.qs16.len(), bpr * Q8_BLOCK, "q8_matvec_rows: i16 activation length");
    let rows = out.len();
    let xp = xq.qs16.as_ptr();
    for r in 0..rows {
        let row = &blocks[r * bpr..(r + 1) * bpr];
        let mut acc0 = _mm256_setzero_ps();
        let mut acc1 = _mm256_setzero_ps();
        let mut bi = 0;
        while bi + 2 <= bpr {
            let b0 = &row[bi];
            let b1 = &row[bi + 1];
            let w0 = _mm256_loadu_si256(b0.qs.as_ptr() as *const __m256i);
            let w1 = _mm256_loadu_si256(b1.qs.as_ptr() as *const __m256i);
            let x0 = _mm256_loadu_si256(xp.add(bi * Q8_BLOCK) as *const __m256i);
            let x0h = _mm256_loadu_si256(xp.add(bi * Q8_BLOCK + 16) as *const __m256i);
            let x1 = _mm256_loadu_si256(xp.add((bi + 1) * Q8_BLOCK) as *const __m256i);
            let x1h = _mm256_loadu_si256(xp.add((bi + 1) * Q8_BLOCK + 16) as *const __m256i);
            let s0 = _mm256_add_epi32(
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w0)), x0),
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w0, 1)), x0h),
            );
            let s1 = _mm256_add_epi32(
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w1)), x1),
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w1, 1)), x1h),
            );
            acc0 = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(s0),
                _mm256_set1_ps(crate::f16::hw(b0.scale) * xq.scales[bi]),
                acc0,
            );
            acc1 = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(s1),
                _mm256_set1_ps(crate::f16::hw(b1.scale) * xq.scales[bi + 1]),
                acc1,
            );
            bi += 2;
        }
        if bi < bpr {
            let b0 = &row[bi];
            let w0 = _mm256_loadu_si256(b0.qs.as_ptr() as *const __m256i);
            let x0 = _mm256_loadu_si256(xp.add(bi * Q8_BLOCK) as *const __m256i);
            let x0h = _mm256_loadu_si256(xp.add(bi * Q8_BLOCK + 16) as *const __m256i);
            let s0 = _mm256_add_epi32(
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w0)), x0),
                _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w0, 1)), x0h),
            );
            acc0 = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(s0),
                _mm256_set1_ps(crate::f16::hw(b0.scale) * xq.scales[bi]),
                acc0,
            );
        }
        out[r] = hsum_ps(_mm256_add_ps(acc0, acc1));
    }
}

/// Same dot as [`q8_dot_xq8_avx2`], with the horizontal reduction moved out of the block
/// loop: each block's eight i32 lane sums go straight into an f32 accumulator scaled by
/// that block's `w_scale * x_scale`. The old kernel ran a serial 6-instruction horizontal
/// add chain per 32 weights (28 per row, 151936 rows) and measured 14.3 GB/s on the Q8
/// head; this is the same arithmetic with the chain done once per row.
#[target_feature(enable = "avx2,fma,f16c")]
pub unsafe fn q8_dot_xq8_v2(blocks: &[Q8Block], xq: &q4::XQ8) -> f32 {
    assert_eq!(xq.scales.len(), blocks.len(), "q8_dot_xq8_v2: block count mismatch");
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    assert_eq!(xq.qs16.len(), blocks.len() * Q8_BLOCK, "q8_dot_xq8_v2: i16 activation length");
    let nb = blocks.len();
    let xp = xq.qs16.as_ptr();
    let mut bi = 0;
    while bi + 2 <= nb {
        let b0 = &blocks[bi];
        let b1 = &blocks[bi + 1];
        let w0 = _mm256_loadu_si256(b0.qs.as_ptr() as *const __m256i);
        let w1 = _mm256_loadu_si256(b1.qs.as_ptr() as *const __m256i);
        let x0 = _mm256_loadu_si256(xp.add(bi * Q8_BLOCK) as *const __m256i);
        let x0h = _mm256_loadu_si256(xp.add(bi * Q8_BLOCK + 16) as *const __m256i);
        let x1 = _mm256_loadu_si256(xp.add((bi + 1) * Q8_BLOCK) as *const __m256i);
        let x1h = _mm256_loadu_si256(xp.add((bi + 1) * Q8_BLOCK + 16) as *const __m256i);
        let s0 = _mm256_add_epi32(
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w0)), x0),
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w0, 1)), x0h),
        );
        let s1 = _mm256_add_epi32(
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w1)), x1),
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w1, 1)), x1h),
        );
        acc0 = _mm256_fmadd_ps(
            _mm256_cvtepi32_ps(s0),
            _mm256_set1_ps(crate::f16::hw(b0.scale) * xq.scales[bi]),
            acc0,
        );
        acc1 = _mm256_fmadd_ps(
            _mm256_cvtepi32_ps(s1),
            _mm256_set1_ps(crate::f16::hw(b1.scale) * xq.scales[bi + 1]),
            acc1,
        );
        bi += 2;
    }
    if bi < nb {
        let b0 = &blocks[bi];
        let w0 = _mm256_loadu_si256(b0.qs.as_ptr() as *const __m256i);
        let x0 = _mm256_loadu_si256(xp.add(bi * Q8_BLOCK) as *const __m256i);
        let x0h = _mm256_loadu_si256(xp.add(bi * Q8_BLOCK + 16) as *const __m256i);
        let s0 = _mm256_add_epi32(
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(w0)), x0),
            _mm256_madd_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(w0, 1)), x0h),
        );
        acc0 = _mm256_fmadd_ps(
            _mm256_cvtepi32_ps(s0),
            _mm256_set1_ps(crate::f16::hw(b0.scale) * xq.scales[bi]),
            acc0,
        );
    }
    hsum_ps(_mm256_add_ps(acc0, acc1))
}

#[inline]
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn hsum_ps(v: __m256) -> f32 {
    let mut t = [0.0f32; 8];
    _mm256_storeu_ps(t.as_mut_ptr(), v);
    t.iter().sum()
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn dot_f32_avx2(a: &[f32], b: &[f32]) -> f32 {
    let n = a.len().min(b.len());
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    let mut i = 0;
    while i + 16 <= n {
        acc0 = _mm256_fmadd_ps(_mm256_loadu_ps(a.as_ptr().add(i)), _mm256_loadu_ps(b.as_ptr().add(i)), acc0);
        acc1 = _mm256_fmadd_ps(
            _mm256_loadu_ps(a.as_ptr().add(i + 8)),
            _mm256_loadu_ps(b.as_ptr().add(i + 8)),
            acc1,
        );
        i += 16;
    }
    let mut s = hsum_ps(_mm256_add_ps(acc0, acc1));
    while i < n {
        s += a[i] * b[i];
        i += 1;
    }
    s
}

#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn q8_dot_avx2(blocks: &[Q8Block], x: &[f32]) -> f32 {
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    let mut acc2 = _mm256_setzero_ps();
    let mut acc3 = _mm256_setzero_ps();
    for (i, blk) in blocks.iter().enumerate() {
        let q = _mm256_loadu_si256(blk.qs.as_ptr() as *const __m256i); // 32 x i8
        let lo = _mm256_castsi256_si128(q); // i8 0..16
        let hi = _mm256_extracti128_si256(q, 1); // i8 16..32
        let q0 = _mm256_cvtepi8_epi32(lo); // i8 0..8
        let q1 = _mm256_cvtepi8_epi32(_mm_srli_si128(lo, 8)); // i8 8..16
        let q2 = _mm256_cvtepi8_epi32(hi); // i8 16..24
        let q3 = _mm256_cvtepi8_epi32(_mm_srli_si128(hi, 8)); // i8 24..32
        let d = _mm256_cvtph_ps(_mm_set1_epi16(blk.scale as i16));
        let xp = x.as_ptr().add(i * Q8_BLOCK);
        acc0 = _mm256_fmadd_ps(_mm256_mul_ps(_mm256_cvtepi32_ps(q0), d), _mm256_loadu_ps(xp), acc0);
        acc1 = _mm256_fmadd_ps(_mm256_mul_ps(_mm256_cvtepi32_ps(q1), d), _mm256_loadu_ps(xp.add(8)), acc1);
        acc2 = _mm256_fmadd_ps(_mm256_mul_ps(_mm256_cvtepi32_ps(q2), d), _mm256_loadu_ps(xp.add(16)), acc2);
        acc3 = _mm256_fmadd_ps(_mm256_mul_ps(_mm256_cvtepi32_ps(q3), d), _mm256_loadu_ps(xp.add(24)), acc3);
    }
    hsum_ps(_mm256_add_ps(_mm256_add_ps(acc0, acc1), _mm256_add_ps(acc2, acc3)))
}

// ---------------------------------------------------------------- Q6_K

/// Dequantize one `Q6_K` super-block (256 weights, 210 bytes) into `out`.
///
/// Layout, from ggml's `block_q6_K`: `ql[128]` holds the low 4 bits of the 6-bit quants,
/// `qh[64]` the high 2 bits, `scales[16]` an int8 sub-scale per 16 weights, then the f16
/// super-scale `d`. Weight `i` is `d * scales[i / 16] * (q - 32)`.
///
/// Checked bit for bit against the reference dequantizer (`gguf-py` 2.2.6,
/// `GGMLQuantizationType.Q6_K`) on a real block of the 1.5B model's output matrix; that
/// block and its reference values are in `tests/kernels.rs`.
pub fn q6k_dequant_block(b: &[u8], out: &mut [f32; 256]) {
    assert_eq!(b.len(), 210, "q6k_dequant_block: a Q6_K super-block is 210 bytes");
    let d = f16_from_le(&b[208..210]);
    for half in 0..2 {
        let sb = 192 + half * 8;
        for l in 0..32 {
            let is = l / 16;
            let qh = b[128 + half * 32 + l];
            let ql0 = b[half * 64 + l];
            let ql1 = b[half * 64 + l + 32];
            let q1 = ((ql0 & 0x0F) | ((qh & 0x03) << 4)) as i32 - 32;
            let q2 = ((ql1 & 0x0F) | (((qh >> 2) & 0x03) << 4)) as i32 - 32;
            let q3 = ((ql0 >> 4) | (((qh >> 4) & 0x03) << 4)) as i32 - 32;
            let q4 = ((ql1 >> 4) | (((qh >> 6) & 0x03) << 4)) as i32 - 32;
            let s = |i: usize| b[sb + i] as i8 as f32;
            let o = half * 128 + l;
            out[o] = d * s(is) * q1 as f32;
            out[o + 32] = d * s(is + 2) * q2 as f32;
            out[o + 64] = d * s(is + 4) * q3 as f32;
            out[o + 96] = d * s(is + 6) * q4 as f32;
        }
    }
}

#[cfg(test)]
mod q6k_tests {
    use super::*;

    /// A `Q6_K` super-block in the standard `block_q6_K` layout - `ql[128] qh[64] scales[16]`
    /// then `d` as the last field, which is the order ggml declares - with the seven expected
    /// values computed independently in Python from llama.cpp's `dequantize_row_q6_K`
    /// (`ggml-quants.c`). This tree's `q6k_dequant_block` is what is compared against them, so
    /// what this pins is the arithmetic: the same formula in two languages agree.
    ///
    /// What it does not pin is where the 210 bytes came from. They are a block that
    /// dequantises to these numbers, not a block proved to be a named tensor of a named file,
    /// and a test that says otherwise in its name would be claiming a provenance nobody
    /// checked.
    ///
    /// **Where these 210 bytes come from, now checked.** They are the first super-block of a
    /// `blk.0.ffn_down.weight` in a real `Q4_K_M` file: tensor type 14 (`Q6_K`), dims
    /// `[4864, 896]`, block at byte 244,186,976 of that file, and the 210 bytes themselves
    /// hash to
    /// `f5a6bce9e00c1482abfa3be4af1d7b157b95432e81cd318584051ae434347d22`.
    ///
    /// The block was cut from a file whose sha256 was checked before the cut, so these bytes
    /// are a real tensor's and not a construction. `Q4_0` carries no `Q6_K` tensor at all,
    /// which is why this pin comes from a `Q4_K_M` file.
    #[test]
    fn a_standard_q6k_block_dequantises_to_values_computed_from_the_ggml_formula() {
        let b: [u8; 210] = [
        0x27, 0x79, 0x30, 0xfb, 0x06, 0xd8, 0x15, 0xad, 0x9b, 0xed, 0x79, 0xc3, 0x97, 0xdd, 0x1c, 0x7a, 0x10, 0xf1, 0x75, 0xbd, 0x78, 0x50, 0x8d, 0x65, 0xa7, 0x1e, 0xbb, 0x10, 0x48, 0x4a, 0xfc, 0x71, 0x87, 0xec, 0x41, 0x36, 0x55, 0x60, 0xef, 0xf0, 0xfc, 0x04,
        0xde, 0xe1, 0x79, 0x0a, 0x59, 0xb6, 0x16, 0x8b, 0xb1, 0x6d, 0xa0, 0x4d, 0xc9, 0x12, 0x6a, 0x10, 0x92, 0xd4, 0x17, 0x93, 0xbb, 0xe4, 0xfe, 0xf1, 0xc1, 0x10, 0x26, 0x0a, 0x98, 0xef, 0xde, 0x18, 0x2b, 0xc4, 0x3d, 0x8b, 0xa9, 0x32, 0xf6, 0x12, 0x01, 0x52,
        0x1b, 0x56, 0x89, 0x7d, 0x1d, 0x6f, 0x33, 0x26, 0x5e, 0xa1, 0xf9, 0xaf, 0xd8, 0x4a, 0x10, 0x93, 0xdd, 0x31, 0xcb, 0xec, 0xfb, 0xb7, 0x3a, 0xc8, 0x39, 0x7e, 0x4a, 0x08, 0x4e, 0xab, 0x57, 0xfe, 0x90, 0xda, 0x90, 0xd4, 0x31, 0xfd, 0xce, 0x0b, 0x6f, 0xf6,
        0x7e, 0x07, 0xaa, 0x61, 0xa8, 0x89, 0x6a, 0x96, 0x4b, 0x59, 0x61, 0x15, 0x65, 0x50, 0x56, 0x95, 0xa6, 0xac, 0x86, 0x5b, 0x67, 0xa4, 0x6d, 0xa5, 0x44, 0xad, 0x49, 0x61, 0xb9, 0x43, 0x22, 0xa2, 0x5c, 0x40, 0x49, 0xd6, 0x92, 0x04, 0x27, 0x65, 0x92, 0x55,
        0x4a, 0xa9, 0x6a, 0x56, 0x59, 0x92, 0x96, 0x29, 0x9a, 0xc6, 0x6b, 0x96, 0x4a, 0xd6, 0x51, 0xe9, 0xe9, 0xb4, 0x15, 0xa6, 0xa6, 0x28, 0xd5, 0x25, 0x31, 0xda, 0xbc, 0x1b, 0x91, 0xce, 0x6c, 0x4b, 0x50, 0x3b, 0xd5, 0x80, 0xad, 0xaa, 0xca, 0x26, 0x2b, 0x81,
        ];
        let mut out = [0.0f32; 256];
        q6k_dequant_block(&b, &mut out);
        let want = [
            (0usize, -0.006113f32),
            (32, 0.008483),
            (64, 0.003956),
            (96, -0.015398),
            (127, 0.002673),
            (128, 0.002851),
            (255, 0.021671),
        ];
        // The reference values carry six decimals and the dequantisation is exact arithmetic
        // on them (one f16 scale times an i8 scale times a 6-bit integer), so the tolerance
        // is the reference's own printing precision: 1e-6 absolute plus a part in 10^4.
        for (i, w) in want {
            let got = out[i];
            assert!(
                (got - w).abs() <= 1e-6 + 1e-4 * w.abs(),
                "element {i}: got {got}, reference {w}"
            );
        }
    }
}

#[cfg(test)]
mod q8_repack_switch {
    use super::*;

    /// `RUTRIX_REPACK=0` loads the tensor with `rep: None`, and that path has to be the
    /// same arithmetic as the repacked one - otherwise turning the switch off would be a
    /// different model, not a slower one.
    #[test]
    fn the_repacked_q8_path_and_the_plain_one_agree_bit_for_bit() {
        if !crate::gemm::avx2_available() {
            eprintln!("SKIPPED: no AVX2, so the repacked and plain Q8 paths were not compared");
            return;
        }
        let (rows, bpr) = (12usize, 8usize);
        let cols = bpr * Q8_BLOCK;
        let mut state: u32 = 0x9e37_79b9;
        let mut blocks = Vec::with_capacity(rows * bpr);
        for r in 0..rows * bpr {
            let mut qs = [0i8; Q8_BLOCK];
            for q in qs.iter_mut() {
                state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                *q = (((state >> 17) % 253) as i32 - 126) as i8;
            }
            blocks.push(Q8Block { scale: 0x1c00u16.wrapping_add(((r % 5) as u16) * 0x8), qs });
        }
        let rep = q4::repack4_q8(&blocks, bpr);
        let plain = QTensor::Q8 { blocks: blocks.clone(), cols, rep: None };
        let repacked = QTensor::Q8 { blocks, cols, rep: Some(std::sync::Arc::new(rep)) };
        assert!(!plain.has_repack());
        let x: Vec<f32> = (0..cols).map(|i| ((i * 29 % 97) as f32 - 48.0) / 32.0).collect();
        let xq = q4::quantize_x(&x);
        let pool = crate::pool::Pool::new(2);
        let mut a = vec![0f32; rows];
        let mut b = vec![0f32; rows];
        plain.matvec_xq(&pool, &xq, &mut a);
        repacked.matvec_xq(&pool, &xq, &mut b);
        let mut worst = 0f32;
        for r in 0..rows {
            worst = worst.max((a[r] - b[r]).abs());
        }
        assert_eq!(worst, 0.0, "plain {a:?} repacked {b:?}");
    }
}
