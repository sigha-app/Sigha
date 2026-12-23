//! A Llama-style transformer forward pass over the quantized kernels: RMSNorm, RoPE,
//! grouped-query attention with a KV cache, SwiGLU, greedy decoding and perplexity.
//!
//! Scope, on purpose:
//!
//! * two paths. Decode is batch size 1: every token is one matvec per weight matrix (the
//!   integer Q4xQ8 / Q8xQ8 dot, the shape this project measured as RAM-bound). Prefill is
//!   batched: the whole prompt goes through the linear layers as one GEMM per matrix whose
//!   B panels are decoded straight from the packed Q4/Q8 blocks (`QTensor::matmul_into`),
//!   so weight bytes are streamed once per prompt instead of once per token. Attention,
//!   RoPE and the norms run per token row in both paths, with the same math in the same
//!   order. The prefill GEMM is f32 math; its oracle is the token-by-token pass with the
//!   f32 reference matvec (`forward_ref`), and the two agree to summation rounding
//!   (checked on every run, and in `tests/model.rs`). The integer decode path differs from
//!   both by its Q8 activation quantization, which the run also prints and bounds.
//! * architectures `qwen2` and `llama` (same block structure; qwen2 adds attention biases).
//! * one GGUF file, weights loaded into rutrix's own Q4/Q8 blocks.

use std::time::Instant;

use crate::f16::{f16_from_f32, f16_to_f32};
use crate::gguf::{self, Gguf};
use crate::pool::Pool;
use crate::quant::QTensor;
use crate::tok::Tokenizer;

/// The widest head the f16 KV decode puts on the stack: Qwen2.5 and Llama are 64 or
/// 128, and 256 leaves room at 1 KB of stack.
const MAX_HD: usize = 256;

/// Bytes the KV cache holds per token: K and V, every layer, every kv head, at f16.
pub fn kv_bytes_per_token(cfg: &Config) -> usize {
    2 * cfg.n_layer * cfg.n_kv * cfg.head_dim * 2
}

pub struct Config {
    pub arch: String,
    pub n_layer: usize,
    pub n_embd: usize,
    pub n_ff: usize,
    pub n_head: usize,
    pub n_kv: usize,
    pub head_dim: usize,
    pub eps: f32,
    pub rope_base: f32,
    pub n_ctx_train: usize,
    pub vocab: usize,
    /// M-RoPE dimension sections `[t, h, w, -]` (qwen2vl); all zeros = plain RoPE.
    pub rope_sections: [usize; 4],
}

pub struct Layer {
    attn_norm: Vec<f32>,
    wq: QTensor,
    bq: Vec<f32>,
    wk: QTensor,
    bk: Vec<f32>,
    wv: QTensor,
    bv: Vec<f32>,
    wo: QTensor,
    ffn_norm: Vec<f32>,
    wg: QTensor,
    wu: QTensor,
    wd: QTensor,
}

struct Buf {
    x: Vec<f32>,
    h: Vec<f32>,
    q: Vec<f32>,
    k: Vec<f32>,
    v: Vec<f32>,
    attn: Vec<f32>,
    o: Vec<f32>,
    gate: Vec<f32>,
    up: Vec<f32>,
    down: Vec<f32>,
    hn: Vec<f32>,
    scores: Vec<f32>,
    logits: Vec<f32>,
}

/// One layer's weights as plain `f32`, row-major, for a model that was never a file.
pub struct LayerWeights {
    pub attn_norm: Vec<f32>,
    pub ffn_norm: Vec<f32>,
    pub wq: Vec<f32>,
    pub wk: Vec<f32>,
    pub wv: Vec<f32>,
    pub wo: Vec<f32>,
    pub wg: Vec<f32>,
    pub wu: Vec<f32>,
    pub wd: Vec<f32>,
    pub bq: Option<Vec<f32>>,
    pub bk: Option<Vec<f32>>,
    pub bv: Option<Vec<f32>>,
}

/// Every tensor a `Model` needs, as `f32`, for `Model::from_weights`.
pub struct Weights {
    pub embd: Vec<f32>,
    pub out: Option<Vec<f32>>,
    pub out_norm: Vec<f32>,
    pub layers: Vec<LayerWeights>,
}

pub struct Model {
    /// Long-prompt prefill through the integer GEMM (`RUTRIX_INT_PREFILL=0` turns it off).
    pub int_prefill: bool,
    pub cfg: Config,
    pub tok: Tokenizer,
    embd: QTensor,
    layers: Vec<Layer>,
    out_norm: Vec<f32>,
    out: Option<QTensor>,
    pool: Pool,
    buf: Buf,
    /// K and V rows stored as f16: half the bytes of f32, decoded to f32 as each
    /// row is used. The arithmetic stays f32.
    kcache: Vec<Vec<u16>>,
    vcache: Vec<Vec<u16>>,
    rope_sin: Vec<f32>,
    rope_cos: Vec<f32>,
    /// Q8 activation scratch for the integer decode dots: quantized once per activation
    /// per layer, reused across the matvecs that read it, never reallocated after the
    /// first token (see `q4::quantize_x_into`).
    xq: crate::q4::XQ8,
    pub pos: usize,
    pub max_ctx: usize,
    pub weight_bytes: usize,
    /// Per-stage decode seconds, summed over the integer-path tokens only (see
    /// `stage_report`): the f32 reference path is a different set of kernels, and mixing
    /// its tokens into these counters made the Q4_K_M file read as if the Q5_0 matvec ran
    /// at 4.3 GB/s when it runs at 14.6.
    pub stages: [f64; 8],
    /// Tokens timed, so `stage_report` can divide.
    pub stage_tokens: u64,
    /// Kept for M-RoPE: its positions are not a single counter, so the sin/cos tables
    /// (plain RoPE) cannot be used; angles are computed on the fly from `inv_freq`.
    inv_freq: Vec<f32>,
    /// Added to the token position to get the M-RoPE (t,h,w) position in decode: after a
    /// qwen2vl image the text position continues at `pos0 + max(nx,ny)`, not at the KV
    /// row count. Zero for text-only models and prompts.
    pub rope_delta: i64,
}

// ---------------------------------------------------------------- math helpers

pub fn rmsnorm_into(x: &[f32], w: &[f32], eps: f32, out: &mut [f32]) {
    assert_eq!(x.len(), w.len());
    assert_eq!(x.len(), out.len());
    // four independent f64 accumulators: the sum of squares is the same value to f64
    // rounding whatever the grouping, and a single accumulator is a serial dependency
    // chain (one add latency per element)
    let mut s0 = 0.0f64;
    let mut s1 = 0.0f64;
    let mut s2 = 0.0f64;
    let mut s3 = 0.0f64;
    let (ch, rest) = x.as_chunks::<4>();
    for c in ch {
        s0 += (c[0] as f64) * (c[0] as f64);
        s1 += (c[1] as f64) * (c[1] as f64);
        s2 += (c[2] as f64) * (c[2] as f64);
        s3 += (c[3] as f64) * (c[3] as f64);
    }
    for &v in rest {
        s0 += (v as f64) * (v as f64);
    }
    let ss = (s0 + s1) + (s2 + s3);
    let scale = (1.0 / (ss / x.len() as f64 + eps as f64).sqrt()) as f32;
    for i in 0..x.len() {
        out[i] = x[i] * scale * w[i];
    }
}

#[inline]
pub fn silu(x: f32) -> f32 {
    x / (1.0 + (-x).exp())
}

pub fn softmax_inplace(v: &mut [f32]) {
    let mut m = f32::NEG_INFINITY;
    for &x in v.iter() {
        if x > m {
            m = x;
        }
    }
    let mut s = 0.0f32;
    for x in v.iter_mut() {
        *x = (*x - m).exp();
        s += *x;
    }
    let inv = 1.0 / s;
    for x in v.iter_mut() {
        *x *= inv;
    }
}

/// RoPE, "NeoX" (half-split) pairing: element `i` is rotated against element
/// `i + head_dim/2`, both by `pos * base^(-2i/head_dim)`.
///
/// This is the pairing Qwen2 uses in llama.cpp (rope type NEOX): the GGUF keeps the
/// checkpoint's own layout, so the rotation pairs the two halves of each head. Checked
/// against llama.cpp's own logits, not assumed: with the interleaved (Llama-style)
/// pairing the same weights put the wrong token on top.
pub fn rope_inplace(v: &mut [f32], n_heads: usize, head_dim: usize, pos: usize, inv_freq: &[f32]) {
    assert_eq!(v.len(), n_heads * head_dim);
    let half = head_dim / 2;
    for h in 0..n_heads {
        let base = h * head_dim;
        for i in 0..half {
            let ang = pos as f32 * inv_freq[i];
            let (s, c) = ang.sin_cos();
            let a = v[base + i];
            let b = v[base + i + half];
            v[base + i] = a * c - b * s;
            v[base + i + half] = a * s + b * c;
        }
    }
}

/// [`rope_inplace`] with the angles' sine and cosine read from a precomputed table:
/// `rope_sin[pos * half + i] == (pos as f32 * inv_freq[i]).sin()`, and the cosine the
/// same. The table is filled with the same `sin_cos` calls the on-the-fly version makes,
/// so every rotated value is bit-identical; what goes away is the ~30 cycles of libm per
/// element per token. Build it with [`rope_tables`].
pub fn rope_inplace_tab(v: &mut [f32], n_heads: usize, head_dim: usize, pos: usize, sin: &[f32], cos: &[f32]) {
    assert_eq!(v.len(), n_heads * head_dim);
    let half = head_dim / 2;
    let srow = &sin[pos * half..(pos + 1) * half];
    let crow = &cos[pos * half..(pos + 1) * half];
    for h in 0..n_heads {
        let base = h * head_dim;
        for i in 0..half {
            let s = srow[i];
            let c = crow[i];
            let a = v[base + i];
            let b = v[base + i + half];
            v[base + i] = a * c - b * s;
            v[base + i + half] = a * s + b * c;
        }
    }
}

/// The (sin, cos) tables [`rope_inplace_tab`] indexes: `max_pos x (head_dim/2)` each,
/// filled with exactly the `sin_cos` values [`rope_inplace`] would compute.
/// M-RoPE (qwen2vl): pair `j` (of `head_dim/2`) takes its position from a section of
/// `sections` ([t, h, w, -] cumulative counts over the pair index) and its frequency
/// from the global pair index (`inv_freq[j] = rope_base^(-2j/head_dim)`), exactly
/// llama.cpp's `rope_multi` with `GGML_ROPE_TYPE_MROPE`. Plain [`rope_inplace`] is the
/// special case where the three positions are equal.
pub fn rope_mrope_inplace(
    v: &mut [f32],
    n_heads: usize,
    head_dim: usize,
    pt: i64,
    ph: i64,
    pw: i64,
    sections: [usize; 4],
    inv_freq: &[f32],
) {
    assert_eq!(v.len(), n_heads * head_dim);
    let half = head_dim / 2;
    let b1 = sections[0];
    let b2 = sections[0] + sections[1];
    for h in 0..n_heads {
        let base = h * head_dim;
        for j in 0..half {
            let p = if j < b1 {
                pt
            } else if j < b2 {
                ph
            } else if j < b2 + sections[2] {
                pw
            } else {
                pt
            };
            let ang = p as f32 * inv_freq[j];
            let (s, c) = ang.sin_cos();
            let a = v[base + j];
            let b = v[base + j + half];
            v[base + j] = a * c - b * s;
            v[base + j + half] = a * s + b * c;
        }
    }
}

pub fn rope_tables(max_pos: usize, head_dim: usize, inv_freq: &[f32]) -> (Vec<f32>, Vec<f32>) {
    let half = head_dim / 2;
    let mut sin = vec![0.0f32; max_pos * half];
    let mut cos = vec![0.0f32; max_pos * half];
    for pos in 0..max_pos {
        for i in 0..half {
            let (s, c) = (pos as f32 * inv_freq[i]).sin_cos();
            sin[pos * half + i] = s;
            cos[pos * half + i] = c;
        }
    }
    (sin, cos)
}

pub fn argmax(v: &[f32]) -> u32 {
    let mut best = 0usize;
    let mut bv = f32::NEG_INFINITY;
    for (i, &x) in v.iter().enumerate() {
        if x > bv {
            bv = x;
            best = i;
        }
    }
    best as u32
}

/// One attention head for one query row: scores against positions 0..=pos, softmax,
/// then the probability-weighted sum of values into `ab`. One implementation shared by
/// the token-by-token and the batched path, so the two agree exactly (the prefill check
/// compares them). The inner loops use 4 independent f32 accumulators when the CPU has
/// AVX2: the value is the sequential dot to f32 rounding only in grouping, and a single
/// accumulator is a serial FMA-latency chain.
/// Decode one cached row from f16 into `out`, eight values per `vcvtph2ps` when the core
/// has F16C, and one software conversion at a time otherwise.
///
/// The two paths agree bit for bit on every non-NaN pattern (63,490 of the 65,536), on the
/// infinities and on the subnormals; the exhaustive test below is the proof. They differ on
/// the 2,046 NaN patterns only: `vcvtph2ps` returns a quiet NaN where the software path keeps
/// the signalling one. Both are NaN, so a cache holding one would poison the row either way
/// - but the difference is stated here rather than called "identical".
#[inline]
pub fn decode_f16_row(src: &[u16], out: &mut [f32]) {
    let n = src.len().min(out.len());
    #[cfg(target_arch = "x86_64")]
    {
        if crate::gemm::avx2_available() && std::is_x86_feature_detected!("f16c") {
            unsafe { decode_f16_row_f16c(src, out, n) };
            return;
        }
    }
    for (d, &h) in out[..n].iter_mut().zip(&src[..n]) {
        *d = f16_to_f32(h);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn decode_f16_row_f16c(src: &[u16], out: &mut [f32], n: usize) {
    use std::arch::x86_64::*;
    let mut i = 0;
    while i + 8 <= n {
        let h = _mm_loadu_si128(src.as_ptr().add(i) as *const __m128i);
        _mm256_storeu_ps(out.as_mut_ptr().add(i), _mm256_cvtph_ps(h));
        i += 8;
    }
    while i < n {
        out[i] = f16_to_f32(src[i]);
        i += 1;
    }
}

pub fn attn_row(
    qh: &[f32],
    kc: &[u16],
    vc: &[u16],
    kvh: usize,
    hd: usize,
    kv_dim: usize,
    pos: usize,
    inv_sqrt_hd: f32,
    scores: &mut [f32],
    ab: &mut [f32],
) {
    debug_assert!(hd <= MAX_HD, "head_dim {hd} exceeds the f16 decode buffer");
    let sc = &mut scores[..=pos];
    // One stack row per key, decoded from f16 as it is used: the cache is stored at
    // half the bytes and nothing is copied out of it.
    let mut row = [0.0f32; MAX_HD];
    for (t, s) in sc.iter_mut().enumerate() {
        let kb = &kc[t * kv_dim + kvh * hd..t * kv_dim + kvh * hd + hd];
        let kd = &mut row[..hd];
        decode_f16_row(kb, kd);
        *s = if crate::gemm::avx2_available() {
            unsafe { dot4_avx2(qh, kd) }
        } else {
            let mut acc = 0.0f32;
            for d in 0..hd {
                acc += qh[d] * kd[d];
            }
            acc
        } * inv_sqrt_hd;
    }
    softmax_inplace(sc);
    if crate::gemm::avx2_available() && hd % 32 == 0 {
        // The accumulator stays in four ymm registers across every key, so `ab` is loaded
        // once and stored once instead of once per key. Measured at ctx 256, hd 32: the
        // per-key `axpy` loop was 132 us of a 169 us row and this is 15 us.
        unsafe { v_pass_registers(sc, vc, kvh, hd, kv_dim, ab) };
        return;
    }
    for a in ab.iter_mut() {
        *a = 0.0;
    }
    for (t, &p) in sc.iter().enumerate() {
        let vb = &vc[t * kv_dim + kvh * hd..t * kv_dim + kvh * hd + hd];
        let vd = &mut row[..hd];
        decode_f16_row(vb, vd);
        if crate::gemm::avx2_available() {
            unsafe { axpy_avx2(p, vd, ab) }
        } else {
            for d in 0..hd {
                ab[d] += p * vd[d];
            }
        }
    }
}

/// The V pass with the accumulator in registers: one 32-float block of the head at a time,
/// every key visited once per block, four registers carried through the keys.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn v_pass_registers(sc: &[f32], vc: &[u16], kvh: usize, hd: usize, kv_dim: usize, ab: &mut [f32]) {
    use std::arch::x86_64::*;
    let mut row = [0.0f32; MAX_HD];
    let mut base = 0;
    while base + 32 <= hd {
        let (mut a0, mut a1, mut a2, mut a3) = (
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
        );
        for (t, &p) in sc.iter().enumerate() {
            let off = t * kv_dim + kvh * hd + base;
            let vd = &mut row[..32];
            decode_f16_row(&vc[off..off + 32], vd);
            let pv = _mm256_set1_ps(p);
            a0 = _mm256_fmadd_ps(pv, _mm256_loadu_ps(vd.as_ptr()), a0);
            a1 = _mm256_fmadd_ps(pv, _mm256_loadu_ps(vd.as_ptr().add(8)), a1);
            a2 = _mm256_fmadd_ps(pv, _mm256_loadu_ps(vd.as_ptr().add(16)), a2);
            a3 = _mm256_fmadd_ps(pv, _mm256_loadu_ps(vd.as_ptr().add(24)), a3);
        }
        let o = ab.as_mut_ptr().add(base);
        _mm256_storeu_ps(o, a0);
        _mm256_storeu_ps(o.add(8), a1);
        _mm256_storeu_ps(o.add(16), a2);
        _mm256_storeu_ps(o.add(24), a3);
        base += 32;
    }
}

/// `attn_row`'s tail
/// f32 dot with 4 independent 8-lane accumulators. Panics without AVX2 (checked by caller).
#[target_feature(enable = "avx2,fma")]
unsafe fn dot4_avx2(a: &[f32], b: &[f32]) -> f32 {
    use std::arch::x86_64::*;
    let n = a.len().min(b.len());
    let mut acc0 = _mm256_setzero_ps();
    let mut acc1 = _mm256_setzero_ps();
    let mut acc2 = _mm256_setzero_ps();
    let mut acc3 = _mm256_setzero_ps();
    let mut i = 0;
    while i + 32 <= n {
        acc0 = _mm256_fmadd_ps(_mm256_loadu_ps(a.as_ptr().add(i)), _mm256_loadu_ps(b.as_ptr().add(i)), acc0);
        acc1 = _mm256_fmadd_ps(_mm256_loadu_ps(a.as_ptr().add(i + 8)), _mm256_loadu_ps(b.as_ptr().add(i + 8)), acc1);
        acc2 = _mm256_fmadd_ps(_mm256_loadu_ps(a.as_ptr().add(i + 16)), _mm256_loadu_ps(b.as_ptr().add(i + 16)), acc2);
        acc3 = _mm256_fmadd_ps(_mm256_loadu_ps(a.as_ptr().add(i + 24)), _mm256_loadu_ps(b.as_ptr().add(i + 24)), acc3);
        i += 32;
    }
    while i + 8 <= n {
        acc0 = _mm256_fmadd_ps(_mm256_loadu_ps(a.as_ptr().add(i)), _mm256_loadu_ps(b.as_ptr().add(i)), acc0);
        i += 8;
    }
    let s = _mm256_add_ps(_mm256_add_ps(acc0, acc1), _mm256_add_ps(acc2, acc3));
    let s = _mm_add_ps(_mm256_castps256_ps128(s), _mm256_extractf128_ps(s, 1));
    let s = _mm_add_ps(s, _mm_movehl_ps(s, s));
    let mut r = _mm_cvtss_f32(_mm_add_ss(s, _mm_shuffle_ps(s, s, 1)));
    while i < n {
        r += a[i] * b[i];
        i += 1;
    }
    r
}

/// `y += p * x` with AVX2. Panics without AVX2 (checked by caller).
#[target_feature(enable = "avx2,fma")]
unsafe fn axpy_avx2(p: f32, x: &[f32], y: &mut [f32]) {
    use std::arch::x86_64::*;
    let n = x.len().min(y.len());
    let pv = _mm256_set1_ps(p);
    let mut i = 0;
    while i + 8 <= n {
        let yv = _mm256_loadu_ps(y.as_ptr().add(i));
        _mm256_storeu_ps(y.as_mut_ptr().add(i), _mm256_fmadd_ps(pv, _mm256_loadu_ps(x.as_ptr().add(i)), yv));
        i += 8;
    }
    while i < n {
        y[i] += p * x[i];
        i += 1;
    }
}

/// `log(sum(exp(v)))` computed stably.
pub fn logsumexp(v: &[f32]) -> f64 {
    let mut m = f32::NEG_INFINITY;
    for &x in v {
        if x > m {
            m = x;
        }
    }
    let mut s = 0.0f64;
    for &x in v {
        s += ((x - m) as f64).exp();
    }
    m as f64 + s.ln()
}

/// One linear layer over `m` rows: the integer dot when `int_dots` (bit-identical to the
/// decode matvec), else the f32 packed-B GEMM.
/// Split `0..n` into one contiguous chunk per pool participant and run `f(start, end)` on each.
fn par_for(pool: &Pool, n: usize, f: &(dyn Fn(usize, usize) + Sync)) {
    let t = pool.threads().min(n).max(1);
    if t == 1 || crate::gemm::prefill_legacy() {
        f(0, n);
        return;
    }
    let per = n.div_ceil(t);
    pool.run(&|i: usize| {
        let a = (i * per).min(n);
        let b = ((i + 1) * per).min(n);
        if a < b {
            f(a, b);
        }
    });
}

fn matmul_dispatch(t: &QTensor, a: &[f32], m: usize, c: &mut [f32], int_dots: bool, igemm: bool, pool: &Pool) {
    if int_dots {
        t.matmul_int(a, m, c, pool);
    } else if igemm && t.matmul_prefill_int(a, m, c, pool) {
        // integer prefill GEMM done
    } else {
        t.matmul_into_pool(a, m, c, pool);
    }
}

// ---------------------------------------------------------------- loading

fn load_qtensor(g: &mut Gguf, name: &str) -> Result<QTensor, String> {
    let info = g.tensor(name).ok_or_else(|| format!("gguf: tensor {name} is missing"))?.clone();
    let raw = g.read_raw(name)?;
    Ok(QTensor::from_gguf(info.ty, &raw, info.cols(), info.rows()))
}

fn load_f32_vec(g: &mut Gguf, name: &str) -> Result<Vec<f32>, String> {
    let info = g.tensor(name).ok_or_else(|| format!("gguf: tensor {name} is missing"))?.clone();
    let raw = g.read_raw(name)?;
    match info.ty {
        gguf::GGML_TYPE_F32 => Ok(raw
            .as_chunks::<4>().0.iter()
            .map(|b| f32::from_bits(u32::from_le_bytes([b[0], b[1], b[2], b[3]])))
            .collect()),
        gguf::GGML_TYPE_F16 => Ok(raw
            .as_chunks::<2>().0.iter()
            .map(|b| crate::f16::f16_from_le(b))
            .collect()),
        other => Err(format!("gguf: tensor {name} has type {} but a norm/bias needs F32/F16", gguf::type_name(other))),
    }
}

fn load_opt_f32(g: &mut Gguf, name: &str, n: usize) -> Result<Vec<f32>, String> {
    if g.has(name) {
        let v = load_f32_vec(g, name)?;
        if v.len() != n {
            return Err(format!("gguf: {name} has {} elements, expected {n}", v.len()));
        }
        Ok(v)
    } else {
        Ok(Vec::new())
    }
}


/// One body, several entry points.
///
/// A family is one computation with a handful of entry points that differ only in the flags
/// they pass to the body: the decode path, the f32 reference, the version that skips the
/// output projection. Written out by hand those entries are copies, and copies drift; here
/// the body is written once and the entries are generated from the list, so an entry cannot
/// hold a second copy of the computation.
macro_rules! forward_family {
    (
        body: $body:ident,
        logits: { $( $(#[$lm:meta])* $ln:ident => ($lw:expr, $li:expr) ),* $(,)? },
        hidden: { $( $(#[$hm:meta])* $hn:ident => ($hw:expr, $hi:expr) ),* $(,)? }
        $(,)?
    ) => {
        $(
            $(#[$lm])*
            pub fn $ln(&mut self, token: u32, pos: usize) -> &[f32] {
                self.$body(token, pos, $lw, $li)
            }
        )*
        $(
            $(#[$hm])*
            pub fn $hn(&mut self, token: u32, pos: usize) {
                let _ = self.$body(token, pos, $hw, $hi);
            }
        )*
    };
}

/// The same shape for the output-projection family: one body, one flag, generated entries.
macro_rules! logits_family {
    (
        body: $body:ident,
        entries: { $( $(#[$m:meta])* $name:ident => ($int:expr) ),* $(,)? }
        $(,)?
    ) => {
        $(
            $(#[$m])*
            pub fn $name(&mut self, hidden_row: &[f32]) -> &[f32] {
                self.$body(hidden_row, $int)
            }
        )*
    };
}

impl Model {
    /// Instrument (used by `examples/pplbench`): time `reps` passes of the output
    /// projection alone on the loaded tensor, and report (ms per pass, weight bytes).
    /// This separates the head's own kernel rate from the per-token stage counter, which
    /// is the only way to tell a slow kernel from a slow path around it.
    pub fn head_bench(&self, reps: usize) -> (f64, usize) {
        // A measurement that returns zero when it cannot measure is worse than a panic:
        // `pplbench` prints "0.00 ms/pass = 0.0 GB/s over 0.0 MB" and the reader takes it
        // for a slow kernel. There is no output projection only when the model has no
        // head, which no real gguf does.
        let out = self
            .out
            .as_ref()
            .expect("head_bench: the model has no output projection to time");
        let cols = self.cfg.n_embd;
        let x: Vec<f32> = (0..cols).map(|i| ((i as f32) * 0.01).sin()).collect();
        let mut xq = crate::q4::XQ8::new();
        crate::q4::quantize_x_into(&x, &mut xq);
        let mut o = vec![0.0f32; out.rows()];
        let t = std::time::Instant::now();
        for _ in 0..reps {
            out.matvec_decode(&self.pool, &xq, &x, &mut o);
        }
        (t.elapsed().as_secs_f64() * 1e3 / reps.max(1) as f64, out.nbytes())
    }

    pub fn load(path: &str, threads: usize, max_ctx: usize) -> Result<Model, String> {
        let t0 = Instant::now();
        let mut g = Gguf::open(path)?;
        let arch = g.str_of("general.architecture").unwrap_or("llama").to_string();
        if arch != "llama" && arch != "qwen2" && arch != "qwen2vl" {
            return Err(format!(
                "model architecture {arch:?} is not supported by this build (llama, qwen2, qwen2vl)"
            ));
        }
        let k = |s: &str| format!("{arch}.{s}");
        let need = |g: &Gguf, s: &str| -> Result<usize, String> {
            g.u32_of(&k(s)).map(|v| v as usize).ok_or_else(|| format!("gguf: metadata {} is missing", k(s)))
        };

        let n_layer = need(&g, "block_count")?;
        let n_embd = need(&g, "embedding_length")?;
        let n_ff = need(&g, "feed_forward_length")?;
        let n_head = need(&g, "attention.head_count")?;
        if n_head == 0 {
            return Err("gguf: attention.head_count is 0".to_string());
        }
        // head_count_kv can be a per-layer array or a scalar. An empty array used to
        // index v[0] and panic; a 0 or a non-divisor of n_head divided by zero or
        // walked the KV cache out of bounds at the first forward.
        let n_kv = match g.u32s_of(&k("attention.head_count_kv")) {
            Some(v) => {
                if v.is_empty() {
                    return Err("gguf: attention.head_count_kv is an empty array".to_string());
                }
                v[0] as usize
            }
            None => g.u32_of(&k("attention.head_count_kv")).map(|v| v as usize).unwrap_or(n_head),
        };
        if n_kv == 0 {
            return Err("gguf: attention.head_count_kv is 0".to_string());
        }
        if n_head % n_kv != 0 {
            return Err(format!(
                "gguf: attention.head_count {n_head} is not a multiple of head_count_kv {n_kv} (GQA needs whole groups)"
            ));
        }
        let head_dim = match g.u32_of(&k("attention.key_length")) {
            Some(v) => v as usize,
            None => {
                if n_embd % n_head != 0 {
                    return Err(format!(
                        "gguf: embedding_length {n_embd} is not a multiple of head_count {n_head} and attention.key_length is missing"
                    ));
                }
                n_embd / n_head
            }
        };
        if head_dim == 0 {
            return Err("gguf: head dimension is 0 (embedding_length < head_count)".to_string());
        }
        if head_dim % 2 != 0 {
            // RoPE pairs coordinates; an odd head dimension silently drops one.
            return Err(format!("gguf: head dimension {head_dim} is odd (RoPE needs pairs)"));
        }
        let eps = g.f32_of(&k("attention.layer_norm_rms_epsilon")).unwrap_or(1e-5);
        let rope_base = g.f32_of(&k("rope.freq_base")).unwrap_or(10_000.0);
        // M-RoPE sections (qwen2vl): e.g. [16, 24, 24, 0]. Missing = plain RoPE.
        let rope_sections: [usize; 4] = match g.u32s_of(&k("rope.dimension_sections")) {
            Some(v) if v.len() == 4 => [v[0] as usize, v[1] as usize, v[2] as usize, v[3] as usize],
            _ => [0; 4],
        };
        let n_ctx_train = g.u32_of(&k("context_length")).unwrap_or(2048) as usize;

        let tok = Tokenizer::from_gguf(&g)?;
        let vocab = tok.vocab_len();

        let embd = load_qtensor(&mut g, "token_embd.weight")?;
        if embd.cols() != n_embd || embd.rows() != vocab {
            return Err(format!(
                "gguf: token_embd is {}x{}, expected {n_embd}x{vocab}",
                embd.rows(),
                embd.cols()
            ));
        }

        let q_rows = n_head * head_dim;
        let kv_rows = n_kv * head_dim;
        let mut layers = Vec::with_capacity(n_layer);
        for i in 0..n_layer {
            let p = format!("blk.{i}");
            let t = |s: &str| format!("{p}.{s}");
            let wq = load_qtensor(&mut g, &t("attn_q.weight"))?;
            let wk = load_qtensor(&mut g, &t("attn_k.weight"))?;
            let wv = load_qtensor(&mut g, &t("attn_v.weight"))?;
            let wo = load_qtensor(&mut g, &t("attn_output.weight"))?;
            let wg = load_qtensor(&mut g, &t("ffn_gate.weight"))?;
            let wu = load_qtensor(&mut g, &t("ffn_up.weight"))?;
            let wd = load_qtensor(&mut g, &t("ffn_down.weight"))?;
            let shapes = [
                ("attn_q", wq.rows(), wq.cols(), q_rows, n_embd),
                ("attn_k", wk.rows(), wk.cols(), kv_rows, n_embd),
                ("attn_v", wv.rows(), wv.cols(), kv_rows, n_embd),
                ("attn_output", wo.rows(), wo.cols(), n_embd, q_rows),
                ("ffn_gate", wg.rows(), wg.cols(), n_ff, n_embd),
                ("ffn_up", wu.rows(), wu.cols(), n_ff, n_embd),
                ("ffn_down", wd.rows(), wd.cols(), n_embd, n_ff),
            ];
            for (name, r, c, want_r, want_c) in shapes {
                if r != want_r || c != want_c {
                    return Err(format!(
                        "gguf: {p}.{name} is {r}x{c}, expected {want_r}x{want_c}"
                    ));
                }
            }
            let attn_norm = load_f32_vec(&mut g, &t("attn_norm.weight"))?;
            if attn_norm.len() != n_embd {
                return Err(format!("gguf: {p}.attn_norm.weight has {} elements, expected {n_embd}", attn_norm.len()));
            }
            let ffn_norm = load_f32_vec(&mut g, &t("ffn_norm.weight"))?;
            if ffn_norm.len() != n_embd {
                return Err(format!("gguf: {p}.ffn_norm.weight has {} elements, expected {n_embd}", ffn_norm.len()));
            }
            layers.push(Layer {
                attn_norm,
                bq: load_opt_f32(&mut g, &t("attn_q.bias"), q_rows)?,
                bk: load_opt_f32(&mut g, &t("attn_k.bias"), kv_rows)?,
                bv: load_opt_f32(&mut g, &t("attn_v.bias"), kv_rows)?,
                wq,
                wk,
                wv,
                wo,
                ffn_norm,
                wg,
                wu,
                wd,
            });
        }

        let out_norm = load_f32_vec(&mut g, "output_norm.weight")?;
        if out_norm.len() != n_embd {
            return Err(format!("gguf: output_norm has {} elements, expected {n_embd}", out_norm.len()));
        }
        let out = if g.has("output.weight") {
            let o = load_qtensor(&mut g, "output.weight")?;
            if o.rows() != vocab || o.cols() != n_embd {
                return Err(format!("gguf: output.weight is {}x{}, expected {n_embd}x{vocab}", o.rows(), o.cols()));
            }
            Some(o)
        } else {
            None // tied embeddings: reuse token_embd
        };

        let cfg = Config {
            arch,
            n_layer,
            n_embd,
            n_ff,
            n_head,
            n_kv,
            head_dim,
            eps,
            rope_base,
            n_ctx_train,
            vocab,
            rope_sections,
        };
        let load_s = t0.elapsed().as_secs_f64();
        Self::assemble(cfg, tok, embd, layers, out_norm, out, threads, max_ctx, path, load_s)
    }

    /// A model with no file behind it.
    ///
    /// The caller hands over a config, a tokenizer and one `f32` slice per tensor; the shapes
    /// are checked here against the config exactly as a load checks them against the file, so a
    /// model that never had a file is held to the same rules as one that did. The tokenizer is a
    /// parameter and not something this looks up: a model built from a seed has a vocab chosen by
    /// its caller, and a function that went looking for one would be the file dependency this
    /// exists to remove.
    pub fn from_weights(
        cfg: Config,
        tok: Tokenizer,
        w: Weights,
        threads: usize,
        max_ctx: usize,
    ) -> Result<Model, String> {
        let n_embd = cfg.n_embd;
        let n_ff = cfg.n_ff;
        let vocab = tok.vocab_len();
        let q_rows = cfg.n_head * cfg.head_dim;
        let kv_rows = cfg.n_kv * cfg.head_dim;
        // One f32 slice in, one tensor out. `QTensor::from_gguf` is the only constructor the
        // quantised types have, and F32 is one of the types it reads, so the file's byte order
        // is the shape a tensor has to arrive in either way.
        let qt = |data: &[f32], rows: usize, cols: usize, what: &str| -> Result<QTensor, String> {
            if data.len() != rows * cols {
                return Err(format!(
                    "model: {what} has {} elements, expected {rows}x{cols}",
                    data.len()
                ));
            }
            let mut bytes = Vec::with_capacity(data.len() * 4);
            for v in data {
                bytes.extend_from_slice(&v.to_le_bytes());
            }
            Ok(QTensor::from_gguf(crate::gguf::GGML_TYPE_F32, &bytes, cols, rows))
        };
        let norm = |v: &[f32], what: &str| -> Result<Vec<f32>, String> {
            if v.len() != n_embd {
                return Err(format!("model: {what} has {} elements, expected {n_embd}", v.len()));
            }
            Ok(v.to_vec())
        };
        if w.layers.len() != cfg.n_layer {
            return Err(format!(
                "model: {} layers of weights for a config of {}",
                w.layers.len(),
                cfg.n_layer
            ));
        }
        let embd = qt(&w.embd, vocab, n_embd, "token_embd")?;
        let out = match &w.out {
            Some(o) => Some(qt(o, vocab, n_embd, "output")?),
            None => None,
        };
        let out_norm = norm(&w.out_norm, "output_norm")?;
        let mut layers = Vec::with_capacity(cfg.n_layer);
        for (i, l) in w.layers.iter().enumerate() {
            let p = format!("blk.{i}");
            // A `Layer` carries an absent bias as an empty vec, which is what a file with no
            // bias tensor gives the load path: one representation, so the two paths agree.
            let bias = |b: &Option<Vec<f32>>, want: usize, what: &str| -> Result<Vec<f32>, String> {
                match b {
                    None => Ok(Vec::new()),
                    Some(v) if v.len() == want => Ok(v.clone()),
                    Some(v) => Err(format!(
                        "model: {p}.{what} has {} elements, expected {want}",
                        v.len()
                    )),
                }
            };
            layers.push(Layer {
                attn_norm: norm(&l.attn_norm, &format!("{p}.attn_norm"))?,
                ffn_norm: norm(&l.ffn_norm, &format!("{p}.ffn_norm"))?,
                wq: qt(&l.wq, q_rows, n_embd, &format!("{p}.attn_q"))?,
                wk: qt(&l.wk, kv_rows, n_embd, &format!("{p}.attn_k"))?,
                wv: qt(&l.wv, kv_rows, n_embd, &format!("{p}.attn_v"))?,
                wo: qt(&l.wo, n_embd, q_rows, &format!("{p}.attn_output"))?,
                wg: qt(&l.wg, n_ff, n_embd, &format!("{p}.ffn_gate"))?,
                wu: qt(&l.wu, n_ff, n_embd, &format!("{p}.ffn_up"))?,
                wd: qt(&l.wd, n_embd, n_ff, &format!("{p}.ffn_down"))?,
                bq: bias(&l.bq, q_rows, "attn_q.bias")?,
                bk: bias(&l.bk, kv_rows, "attn_k.bias")?,
                bv: bias(&l.bv, kv_rows, "attn_v.bias")?,
            });
        }
        Self::assemble(cfg, tok, embd, layers, out_norm, out, threads, max_ctx, "<weights>", 0.0)
    }

    /// The last half of a load, and the whole of `from_weights`: everything that turns a
    /// config, a tokenizer and a set of tensors into a `Model`.
    ///
    /// `load` parses a file and calls this; `from_weights` is handed tensors by a caller and
    /// calls the same thing, so a model that never had a file behind it runs the same code as
    /// one that did. That is the point: the engine is the thing under test, and a file is one
    /// way to hand it weights, not the only one.
    #[allow(clippy::too_many_arguments)]
    fn assemble(
        cfg: Config,
        tok: Tokenizer,
        embd: QTensor,
        layers: Vec<Layer>,
        out_norm: Vec<f32>,
        out: Option<QTensor>,
        threads: usize,
        max_ctx: usize,
        source: &str,
        load_s: f64,
    ) -> Result<Model, String> {
        let n_layer = cfg.n_layer;
        let n_embd = cfg.n_embd;
        let n_ff = cfg.n_ff;
        let n_head = cfg.n_head;
        let n_kv = cfg.n_kv;
        let head_dim = cfg.head_dim;
        let n_ctx_train = cfg.n_ctx_train;
        let rope_base = cfg.rope_base;
        let vocab = tok.vocab_len();
        let q_rows = n_head * head_dim;
        let kv_rows = n_kv * head_dim;
        let mut weight_bytes = embd.nbytes() + out.as_ref().map(|o| o.nbytes()).unwrap_or(0);
        for l in &layers {
            weight_bytes += l.wq.nbytes()
                + l.wk.nbytes()
                + l.wv.nbytes()
                + l.wo.nbytes()
                + l.wg.nbytes()
                + l.wu.nbytes()
                + l.wd.nbytes();
        }

        // Never more than the model was trained for, and never 0 (CTX=0 used to
        // divide by zero in the perplexity windowing). `.max(8)` used to force a
        // context of 8 even for a model trained with less.
        if max_ctx == 0 {
            return Err("model: context length must be at least 1".to_string());
        }
        let max_ctx = max_ctx.min(n_ctx_train).max(1);
        let kv_dim = n_kv * head_dim;
        let kcache = (0..n_layer).map(|_| vec![0u16; max_ctx * kv_dim]).collect();
        let vcache = (0..n_layer).map(|_| vec![0u16; max_ctx * kv_dim]).collect();
        let inv_freq = (0..head_dim / 2)
            .map(|i| rope_base.powf(-2.0 * i as f32 / head_dim as f32))
            .collect::<Vec<f32>>();
        let (rope_sin, rope_cos) = rope_tables(max_ctx, head_dim, &inv_freq);

        let buf = Buf {
            x: vec![0.0; n_embd],
            h: vec![0.0; n_embd],
            q: vec![0.0; q_rows],
            k: vec![0.0; kv_rows],
            v: vec![0.0; kv_rows],
            attn: vec![0.0; q_rows],
            o: vec![0.0; n_embd],
            gate: vec![0.0; n_ff],
            up: vec![0.0; n_ff],
            down: vec![0.0; n_embd],
            hn: vec![0.0; n_embd],
            scores: vec![0.0; max_ctx],
            logits: vec![0.0; vocab],
        };
        let m = Model {
            cfg,
            tok,
            embd,
            layers,
            out_norm,
            out,
            pool: Pool::new(threads),
            int_prefill: std::env::var("RUTRIX_INT_PREFILL").map(|v| v != "0").unwrap_or(true),
            buf,
            kcache,
            vcache,
            rope_sin,
            rope_cos,
            xq: crate::q4::XQ8::new(),
            pos: 0,
            max_ctx,
            weight_bytes,
            stages: [0.0; 8],
            stage_tokens: 0,
            inv_freq,
            rope_delta: 0,
        };
        m.print_load_summary(source, load_s);
        Ok(m)
    }

    fn print_load_summary(&self, path: &str, load_s: f64) {
        let c = &self.cfg;
        println!("  file        : {path}");
        println!(
            "  arch        : {} ({} layers, hidden {}, ffn {}, {} heads / {} kv heads, head_dim {})",
            c.arch, c.n_layer, c.n_embd, c.n_ff, c.n_head, c.n_kv, c.head_dim
        );
        println!(
            "  norm/rope   : rms eps {:.1e}, rope base {:.0}, trained context {} tokens",
            c.eps, c.rope_base, c.n_ctx_train
        );
        println!(
            "  weights     : {:.1} MB in memory ({} tensors: {} Q4_0, {} Q5_0, {} Q4_K, {} Q8 (Q8_0 or Q6_K requantized), tied output: {})",
            self.weight_bytes as f64 / 1e6,
            self.layers.len() * 7 + 2,
            count_kind(self, "Q4_0"),
            count_kind(self, "Q5_0"),
            count_kind(self, "Q4_K"),
            count_kind(self, "Q8"),
            self.out.is_none()
        );
        println!(
            "  tokenizer   : {} tokens, {} merges, pre={:?}, eos {:?}",
            self.tok.vocab_len(),
            self.tok.merge_count(),
            self.tok.pre,
            self.tok.eos
        );
        println!("  kv cache    : {} tokens max ({:.1} MB)", self.max_ctx, self.kv_bytes() as f64 / 1e6);
        println!("  load time   : {:.2} s", load_s);
    }

    fn kv_bytes(&self) -> usize {
        (self.kcache.iter().map(|v| v.len()).sum::<usize>()
            + self.vcache.iter().map(|v| v.len()).sum::<usize>())
            * 2
    }

    /// The stored (f16) K and V rows of one layer. The two paths write the same cache,
    /// and this is how the test that compares them reads it back.
    pub fn kv_rows_raw(&self, layer: usize) -> (&[u16], &[u16]) {
        (&self.kcache[layer], &self.vcache[layer])
    }

    pub fn set_threads(&mut self, n: usize) {
        self.pool = Pool::new(n);
    }

    pub fn threads(&self) -> usize {
        self.pool.threads()
    }

    pub fn reset(&mut self) {
        self.pos = 0;
    }

    /// The scores the last `forward` left in the buffer, without recomputing them.
    pub fn logits(&self) -> &[f32] {
        &self.buf.logits
    }

    forward_family! {
        body: forward_opt,
        logits: {
            /// One token through the network at `pos`, returning the logits over the vocabulary.
            /// The linear layers use the integer (Q4xQ8 / Q8xQ8) matvec: the production decode path.
            forward => (true, true),
            /// Same as [`Model::forward`] but with the f32 reference matvec (no activation
            /// quantization). The prefill equivalence check compares f32 against f32 through this.
            forward_ref => (true, false),
        },
        hidden: {
            /// One token through the network without the final vocabulary projection. Used for the
            /// part of a perplexity window whose logits are never read (it saves the 130 MB
            /// output matrix read per token).
            forward_hidden => (false, true),
            /// [`Model::forward_hidden`] with the f32 reference matvec.
            forward_ref_hidden => (false, false),
        },
    }

    fn forward_opt(&mut self, token: u32, pos: usize, want_logits: bool, int_dots: bool) -> &[f32] {
        assert!(
            (token as usize) < self.cfg.vocab,
            "forward: token id {token} is outside the vocabulary ({} ids)",
            self.cfg.vocab
        );
        let Model { cfg, layers, embd, out, out_norm, pool, buf, kcache, vcache, rope_sin, rope_cos, xq, inv_freq, rope_delta, stages, stage_tokens, .. } = self;
        let n_embd = cfg.n_embd;
        let n_ff = cfg.n_ff;
        let n_head = cfg.n_head;
        let n_kv = cfg.n_kv;
        let hd = cfg.head_dim;
        let eps = cfg.eps;
        let kv_dim = n_kv * hd;
        let gqa = n_head / n_kv;
        let inv_sqrt_hd = 1.0 / (hd as f32).sqrt();
        assert!(pos < kcache[0].len() / kv_dim, "forward: position {pos} exceeds the kv cache");

        let ts = std::time::Instant::now();
        embd.row_f32_into(token as usize, &mut buf.x);
        if int_dots { stages[0] += ts.elapsed().as_secs_f64(); }

        for li in 0..layers.len() {
            let layer = &layers[li];
            let ts = std::time::Instant::now();
            rmsnorm_into(&buf.x, &layer.attn_norm, eps, &mut buf.h);
            if int_dots { stages[1] += ts.elapsed().as_secs_f64(); }
            let ts = std::time::Instant::now();

            if int_dots {
                // one quantization of h feeds all three projections: same values the
                // three separate `matvec` calls computed, a third of the work, no heap
                crate::q4::quantize_x_into(&buf.h, xq);
                // `matvec_decode` falls back to the f32 dot for F32-weight tensors, so a
                // GGUF stored as F32 decodes instead of panicking in matvec_xq.
                layer.wq.matvec_decode(pool, xq, &buf.h, &mut buf.q);
                layer.wk.matvec_decode(pool, xq, &buf.h, &mut buf.k);
                layer.wv.matvec_decode(pool, xq, &buf.h, &mut buf.v);
            } else {
                layer.wq.matvec_ref(pool, &buf.h, &mut buf.q);
                layer.wk.matvec_ref(pool, &buf.h, &mut buf.k);
                layer.wv.matvec_ref(pool, &buf.h, &mut buf.v);
            }
            if !layer.bq.is_empty() {
                for i in 0..buf.q.len() {
                    buf.q[i] += layer.bq[i];
                }
            }
            if !layer.bk.is_empty() {
                for i in 0..buf.k.len() {
                    buf.k[i] += layer.bk[i];
                }
            }
            if !layer.bv.is_empty() {
                for i in 0..buf.v.len() {
                    buf.v[i] += layer.bv[i];
                }
            }

            if int_dots { stages[2] += ts.elapsed().as_secs_f64(); }
            let ts = std::time::Instant::now();
            if cfg.rope_sections.iter().any(|&s| s != 0) {
                // M-RoPE: text positions are (p, p, p) with p = kv position + delta
                // (the delta is what an image left behind; zero for text-only prompts).
                let p = pos as i64 + *rope_delta;
                rope_mrope_inplace(&mut buf.q, n_head, hd, p, p, p, cfg.rope_sections, inv_freq);
                rope_mrope_inplace(&mut buf.k, n_kv, hd, p, p, p, cfg.rope_sections, inv_freq);
            } else {
                rope_inplace_tab(&mut buf.q, n_head, hd, pos, rope_sin, rope_cos);
                rope_inplace_tab(&mut buf.k, n_kv, hd, pos, rope_sin, rope_cos);
            }

            if int_dots { stages[3] += ts.elapsed().as_secs_f64(); }
            let ts = std::time::Instant::now();
            let kc = &mut kcache[li];
            let vc = &mut vcache[li];
            for j in 0..kv_dim {
                kc[pos * kv_dim + j] = f16_from_f32(buf.k[j]);
                vc[pos * kv_dim + j] = f16_from_f32(buf.v[j]);
            }

            for h in 0..n_head {
                let kvh = h / gqa;
                let qh = &buf.q[h * hd..(h + 1) * hd];
                attn_row(qh, kc, vc, kvh, hd, kv_dim, pos, inv_sqrt_hd, &mut buf.scores, &mut buf.attn[h * hd..(h + 1) * hd]);
            }

            if int_dots { stages[4] += ts.elapsed().as_secs_f64(); }
            let ts = std::time::Instant::now();
            if int_dots {
                crate::q4::quantize_x_into(&buf.attn, xq);
                layer.wo.matvec_decode(pool, xq, &buf.attn, &mut buf.o);
            } else {
                layer.wo.matvec_ref(pool, &buf.attn, &mut buf.o);
            }
            for i in 0..n_embd {
                buf.x[i] += buf.o[i];
            }

            if int_dots { stages[5] += ts.elapsed().as_secs_f64(); }
            let ts = std::time::Instant::now();
            rmsnorm_into(&buf.x, &layer.ffn_norm, eps, &mut buf.h);
            if int_dots {
                crate::q4::quantize_x_into(&buf.h, xq);
                layer.wg.matvec_decode(pool, xq, &buf.h, &mut buf.gate);
                layer.wu.matvec_decode(pool, xq, &buf.h, &mut buf.up);
            } else {
                layer.wg.matvec_ref(pool, &buf.h, &mut buf.gate);
                layer.wu.matvec_ref(pool, &buf.h, &mut buf.up);
            }
            for i in 0..n_ff {
                buf.gate[i] = silu(buf.gate[i]) * buf.up[i];
            }
            if int_dots {
                crate::q4::quantize_x_into(&buf.gate, xq);
                layer.wd.matvec_decode(pool, xq, &buf.gate, &mut buf.down);
            } else {
                layer.wd.matvec_ref(pool, &buf.gate, &mut buf.down);
            }
            for i in 0..n_embd {
                buf.x[i] += buf.down[i];
            }

            // Inside the loop: outside it this read the `ts` from before the layer stack
            // and charged every layer's work to "mlp", which then overlapped stages 1-5.
            if int_dots { stages[6] += ts.elapsed().as_secs_f64(); }
        }

        let ts = std::time::Instant::now();
        if want_logits {
            rmsnorm_into(&buf.x, out_norm, eps, &mut buf.hn);
            let outm = out.as_ref().unwrap_or(embd);
            if int_dots {
                crate::q4::quantize_x_into(&buf.hn, xq);
                outm.matvec_decode(pool, xq, &buf.hn, &mut buf.logits);
            } else {
                outm.matvec_ref(pool, &buf.hn, &mut buf.logits);
            }
        }
        if int_dots { stages[7] += ts.elapsed().as_secs_f64(); }
        if int_dots { *stage_tokens += 1; }
        &buf.logits
    }

    /// The raw score vector for the next token: one f32 per vocabulary entry, exactly what
    /// the model's last projection produced. No softmax, no temperature, no sampling - the
    /// numbers a caller needs to measure anything on top of the model, and the ones a
    /// deterministic argmax is taken over.
    ///
    /// `out` must be `cfg.vocab` long, and `pos` must be the position the cache is ready for:
    /// the tokens before it go through [`Model::prefill`] first, exactly as decoding does.
    /// Nothing here rounds or normalizes: two calls with the same `token` and `pos` write the
    /// same bytes.
    pub fn scores_into(&mut self, token: u32, pos: usize, out: &mut [f32]) {
        assert_eq!(out.len(), self.cfg.vocab, "scores_into: out must be one entry per vocabulary id");
        let logits = self.forward(token, pos);
        out.copy_from_slice(logits);
    }

    /// The index of the largest score, first one on a tie: the decision the engine takes,
    /// spelled out so a caller can take the same one over [`Model::scores_into`].
    pub fn argmax_scores(scores: &[f32]) -> usize {
        let mut best = 0usize;
        for i in 1..scores.len() {
            if scores[i] > scores[best] {
                best = i;
            }
        }
        best
    }

    /// What the vocabulary projection actually reads: a tied model projects through
    /// `embd`, so this names the tensor the head stage uses, its kind, and whether it has
    /// the four-row repack the other matvecs read.
    pub fn head_tensor_kind(&self) -> String {
        let t = self.out.as_ref().unwrap_or(&self.embd);
        format!(
            "head tensor: {} {}x{} repack={} bytes={}",
            t.kind(), t.rows(), t.cols(), t.has_repack(), t.nbytes()
        )
    }

    /// Per-stage decode milliseconds per token, summed by `forward_opt`.
    pub fn stage_report(&self) -> Vec<(&'static str, f64)> {
        const NAMES: [&str; 8] = ["embed", "norm", "qkv matvec", "rope", "kv store + attn row", "o proj", "mlp", "head"];
        let n = self.stage_tokens.max(1) as f64;
        NAMES.iter().enumerate().map(|(i, s)| (*s, self.stages[i] / n * 1e3)).collect()
    }

    /// Logits for one hidden-state row: rmsnorm, then the vocabulary matvec. Decode calls this
    /// once per generated token; the batched prefill calls it for the last prompt row.
    ///
    /// `int_dots` picks the integer (decode) matvec or the f32 reference one. That flag is the
    /// only difference between the two entries below, so the body is written once here and
    /// the entries are generated: [`Model::hidden_logits`] and [`Model::hidden_logits_ref`].
    fn hidden_logits_opt(&mut self, hidden_row: &[f32], int_dots: bool) -> &[f32] {
        let Model { cfg, out, embd, out_norm, pool, buf, xq, .. } = self;
        assert_eq!(hidden_row.len(), cfg.n_embd, "hidden_logits: row length must equal n_embd");
        rmsnorm_into(hidden_row, out_norm, cfg.eps, &mut buf.hn);
        let outm = out.as_ref().unwrap_or(embd);
        if int_dots {
            crate::q4::quantize_x_into(&buf.hn, xq);
            outm.matvec_decode(pool, xq, &buf.hn, &mut buf.logits);
        } else {
            outm.matvec_ref(pool, &buf.hn, &mut buf.logits);
        }
        &buf.logits
    }

    logits_family! {
        body: hidden_logits_opt,
        entries: {
            /// Logits for one hidden-state row (rmsnorm + the vocabulary matvec). Decode calls
            /// this once per generated token; the batched prefill calls it for the last prompt row.
            hidden_logits => (true),
            /// [`Model::hidden_logits`] with the f32 reference matvec: the f32 end of the
            /// batched-prefill comparison (`prefill_batched` hidden states are f32 math, so the
            /// projection they are checked against must be too).
            hidden_logits_ref => (false),
        },
    }

    /// Logits for every row of a hidden-state block (`rows x n_embd`), through one batched
    /// projection: the batched counterpart of [`Model::hidden_logits`]. Speculative decoding
    /// calls this to check several draft tokens with a single pass over the vocabulary
    /// matrix instead of one matvec per row.
    pub fn hidden_logits_rows(&self, hidden: &[f32], rows: usize) -> Vec<f32> {
        self.hidden_logits_rows_opt(hidden, rows, false)
    }

    /// [`Model::hidden_logits_rows`] through the integer dot (the decode path's math) when
    /// `int_dots`, else the f32 GEMM.
    pub fn hidden_logits_rows_opt(&self, hidden: &[f32], rows: usize, int_dots: bool) -> Vec<f32> {
        let n_embd = self.cfg.n_embd;
        let vocab = self.cfg.vocab;
        assert_eq!(hidden.len(), rows * n_embd, "hidden_logits_rows: hidden must be rows x n_embd");
        let mut hn = vec![0.0f32; rows * n_embd];
        for r in 0..rows {
            rmsnorm_into(
                &hidden[r * n_embd..(r + 1) * n_embd],
                &self.out_norm,
                self.cfg.eps,
                &mut hn[r * n_embd..(r + 1) * n_embd],
            );
        }
        let outm = self.out.as_ref().unwrap_or(&self.embd);
        let mut logits = vec![0.0f32; rows * vocab];
        matmul_dispatch(outm, &hn, rows, &mut logits, int_dots, false, &self.pool);
        logits
    }

    /// Drop everything the KV cache holds from position `n` on: those positions are free
    /// to be written again. This is how speculative decoding rejects draft tokens, whose
    /// keys and values were written by the batched verification pass and are no longer
    /// part of the sequence.
    pub fn rollback_to(&mut self, n: usize) {
        assert!(n <= self.max_ctx, "rollback_to: {n} is beyond the kv cache");
        self.pos = n;
    }

    /// Prompts shorter than this run through the decode path one token at a time instead
    /// of the batched GEMM. Re-measured for the Q4-native GEMM (which removed the per-call
    /// dequantize pass that used to dominate short prompts): on the build sandbox the
    /// batched path already wins at 13 tokens (399 ms vs 499 ms; at 32 tokens 557 ms vs
    /// 1179 ms, at 256 about 4x), so the cutoff is 13. Below that no measurement says
    /// either way, and the sequential path is the safer default for a handful of tokens.
    pub const PREFILL_BATCH_MIN: usize = 13;

    /// Prompt processing, advancing `pos` by `ids.len()`. Short prompts go one token at a
    /// time (the decode matvec path), long prompts batched (see `PREFILL_BATCH_MIN` and
    /// [`Model::prefill_batched`]). Both return the final hidden states.
    pub fn prefill(&mut self, ids: &[u32]) -> PrefillOut {
        self.prefill_opt(ids, true)
    }

    /// [`Model::prefill`] with the short-prompt path chosen by `int_dots`: the f32
    /// reference (`generate_ref`) must not fall through to the integer matvec just
    /// because the prompt is shorter than `PREFILL_BATCH_MIN`.
    fn prefill_opt(&mut self, ids: &[u32], int_dots: bool) -> PrefillOut {
        if ids.len() < Self::PREFILL_BATCH_MIN {
            return self.prefill_sequential_opt(ids, int_dots);
        }
        // Long prompts: the integer prefill GEMM when enabled (`int_prefill`), else f32 GEMM.
        let ig = self.int_prefill;
        self.prefill_batched_ex(ids, false, ig, None, None)
    }

    /// qwen2vl prompt prefill: `emb_over[i]` replaces the embedding of token position
    /// `i` (the image rows coming from the vision tower), and `pos3[i]` is that token's
    /// M-RoPE (t, h, w) position. The KV cache stays dense (positions 0..m); the caller
    /// sets `rope_delta` afterwards so decode positions continue after the image block.
    pub fn prefill_vl(
        &mut self,
        ids: &[u32],
        emb_over: &[(usize, Vec<f32>)],
        pos3: &[(i64, i64, i64)],
    ) -> PrefillOut {
        assert_eq!(
            pos3.len(),
            ids.len(),
            "prefill_vl: one (t,h,w) position per token"
        );
        assert!(
            self.cfg.rope_sections.iter().any(|&s| s != 0),
            "prefill_vl: model has no mrope sections"
        );
        let ig = self.int_prefill;
        self.prefill_batched_ex(ids, false, ig, Some(emb_over), Some(pos3))
    }

    /// Short-prompt prefill through the decode path, one token at a time, capturing the
    /// hidden rows so callers see the same `PrefillOut` shape either way.
    fn prefill_sequential_opt(&mut self, ids: &[u32], int_dots: bool) -> PrefillOut {
        let t0 = Instant::now();
        let m = ids.len();
        assert!(m > 0, "prefill: empty prompt");
        let pos0 = self.pos;
        assert!(pos0 + m <= self.max_ctx, "prefill: {m} tokens at position {pos0} exceed the kv cache");
        let n_embd = self.cfg.n_embd;
        let mut hidden = vec![0.0f32; m * n_embd];
        for (i, &id) in ids.iter().enumerate() {
            if int_dots {
                self.forward_hidden(id, pos0 + i);
            } else {
                self.forward_ref_hidden(id, pos0 + i);
            }
            hidden[i * n_embd..(i + 1) * n_embd].copy_from_slice(&self.buf.x);
        }
        self.pos = pos0 + m;
        PrefillOut { hidden, tokens: m, secs: t0.elapsed().as_secs_f64() }
    }

    /// Prompt processing, batched: all `ids` through the network in one pass, advancing
    /// `pos` by `ids.len()`. The linear layers run as one Q4-native GEMM per weight matrix
    /// (`QTensor::matmul_into`: B panels decoded from the packed blocks, threads split over
    /// weight rows), so each weight is read once for the whole prompt instead of once per
    /// token. RoPE, the RMSNorms and attention run per token row with the same math and
    /// order as `forward_ref`, so the two paths' hidden states agree to floating-point
    /// rounding (verified in the run's prefill check and in `tests/model.rs`).
    ///
    /// Returns the final hidden states (m x n_embd, before `output_norm`). Get logits only
    /// for the rows that need them: `hidden_logits` for one row, `output_nll` for scoring.
    /// For short prompts `prefill` dispatches elsewhere; call this directly only to compare
    /// the two implementations (the run's prefill check and the tests do exactly that).
    pub fn prefill_batched(&mut self, ids: &[u32]) -> PrefillOut {
        self.prefill_batched_opt(ids, false)
    }

    /// [`Model::prefill_batched`] through the integer dot (the decode path's math) when
    /// `int_dots`. Speculative decoding uses this so the verification rows are computed by
    /// exactly the same arithmetic as the target's single-token decode.
    pub fn prefill_batched_int(&mut self, ids: &[u32]) -> PrefillOut {
        self.prefill_batched_opt(ids, true)
    }

    fn prefill_batched_opt(&mut self, ids: &[u32], int_dots: bool) -> PrefillOut {
        self.prefill_batched_ex(ids, int_dots, false, None, None)
    }

    fn prefill_batched_ex(
        &mut self,
        ids: &[u32],
        int_dots: bool,
        igemm: bool,
        emb_over: Option<&[(usize, Vec<f32>)]>,
        pos3: Option<&[(i64, i64, i64)]>,
    ) -> PrefillOut {
        let t0 = Instant::now();
        let m = ids.len();
        assert!(m > 0, "prefill: empty prompt");
        let Model { cfg, layers, embd, pool, buf: _, kcache, vcache, rope_sin, rope_cos, pos, max_ctx, inv_freq, .. } = self;
        let pos0 = *pos;
        assert!(
            pos0 + m <= *max_ctx,
            "prefill: {m} tokens at position {pos0} exceed the kv cache ({max_ctx})"
        );
        let n_embd = cfg.n_embd;
        let n_ff = cfg.n_ff;
        let n_head = cfg.n_head;
        let n_kv = cfg.n_kv;
        let hd = cfg.head_dim;
        let eps = cfg.eps;
        let q_rows = n_head * hd;
        let kv_dim = n_kv * hd;
        let gqa = n_head / n_kv;
        let inv_sqrt_hd = 1.0 / (hd as f32).sqrt();
        // (thread count comes from `pool` now: the integer path uses it directly)

        let mut x = vec![0.0f32; m * n_embd];
        let mut h = vec![0.0f32; m * n_embd];
        let mut q = vec![0.0f32; m * q_rows];
        let mut kk = vec![0.0f32; m * kv_dim];
        let mut vv = vec![0.0f32; m * kv_dim];
        let mut attn = vec![0.0f32; m * q_rows];
        let mut o = vec![0.0f32; m * n_embd];
        let mut gate = vec![0.0f32; m * n_ff];
        let mut up = vec![0.0f32; m * n_ff];
        for (i, &id) in ids.iter().enumerate() {
            assert!(
                (id as usize) < cfg.vocab,
                "prefill: token id {id} is outside the vocabulary ({} ids)",
                cfg.vocab
            );
            embd.row_f32_into(id as usize, &mut x[i * n_embd..(i + 1) * n_embd]);
        }
        if let Some(over) = emb_over {
            for (i, emb) in over {
                assert_eq!(emb.len(), n_embd, "prefill_vl: override width");
                assert!(*i < m, "prefill_vl: override index {i} past prompt");
                x[i * n_embd..(i + 1) * n_embd].copy_from_slice(emb);
            }
        }

        for li in 0..layers.len() {
            let layer = &layers[li];
            {
                let (xp, hp) = (x.as_ptr() as usize, h.as_mut_ptr() as usize);
                par_for(pool, m, &|r0, r1| {
                    for i in r0..r1 {
                        // SAFETY: each participant handles a disjoint range of rows.
                        let (xr, hr) = unsafe {
                            (std::slice::from_raw_parts((xp as *const f32).add(i * n_embd), n_embd),
                             std::slice::from_raw_parts_mut((hp as *mut f32).add(i * n_embd), n_embd))
                        };
                        rmsnorm_into(xr, &layer.attn_norm, eps, hr);
                    }
                });
            }
            matmul_dispatch(&layer.wq, &h, m, &mut q, int_dots, igemm, pool);
            matmul_dispatch(&layer.wk, &h, m, &mut kk, int_dots, igemm, pool);
            matmul_dispatch(&layer.wv, &h, m, &mut vv, int_dots, igemm, pool);
            {
                // per row: biases, RoPE on q and k, copy k and v into the cache (rows are
                // independent, so the rows are split across the pool)
                let (qp, kp, vp) = (q.as_mut_ptr() as usize, kk.as_mut_ptr() as usize, vv.as_mut_ptr() as usize);
                let (kcp, vcp) = (kcache[li].as_mut_ptr() as usize, vcache[li].as_mut_ptr() as usize);
                par_for(pool, m, &|r0, r1| {
                    for i in r0..r1 {
                        // SAFETY: row i of q/kk/vv and cache row pos0+i belong to this participant only.
                        unsafe {
                            let qr = std::slice::from_raw_parts_mut((qp as *mut f32).add(i * q_rows), q_rows);
                            let kr = std::slice::from_raw_parts_mut((kp as *mut f32).add(i * kv_dim), kv_dim);
                            let vr = std::slice::from_raw_parts_mut((vp as *mut f32).add(i * kv_dim), kv_dim);
                            if !layer.bq.is_empty() {
                                for j in 0..q_rows { qr[j] += layer.bq[j]; }
                            }
                            if !layer.bk.is_empty() {
                                for j in 0..kv_dim { kr[j] += layer.bk[j]; }
                            }
                            if !layer.bv.is_empty() {
                                for j in 0..kv_dim { vr[j] += layer.bv[j]; }
                            }
                            match pos3 {
                                Some(p3) => {
                                    let (pt, ph, pw) = p3[i];
                                    rope_mrope_inplace(qr, n_head, hd, pt, ph, pw, cfg.rope_sections, inv_freq);
                                    rope_mrope_inplace(kr, n_kv, hd, pt, ph, pw, cfg.rope_sections, inv_freq);
                                }
                                None => {
                                    rope_inplace_tab(qr, n_head, hd, pos0 + i, rope_sin, rope_cos);
                                    rope_inplace_tab(kr, n_kv, hd, pos0 + i, rope_sin, rope_cos);
                                }
                            }
                            let kdst = std::slice::from_raw_parts_mut((kcp as *mut u16).add((pos0 + i) * kv_dim), kv_dim);
                            let vdst = std::slice::from_raw_parts_mut((vcp as *mut u16).add((pos0 + i) * kv_dim), kv_dim);
                            for j in 0..kv_dim {
                                kdst[j] = f16_from_f32(kr[j]);
                                vdst[j] = f16_from_f32(vr[j]);
                            }
                        }
                    }
                });
            }
            let kc = &kcache[li];
            let vc = &vcache[li];
            {
                // rows are interleaved across participants (later rows attend to more keys,
                // so contiguous chunks would leave the last participant with most of the work)
                let (qp, ap) = (q.as_ptr() as usize, attn.as_mut_ptr() as usize);
                let nt = if crate::gemm::prefill_legacy() { 1 } else { pool.threads().min(m).max(1) };
                pool.run(&|t: usize| {
                    if t >= nt {
                        return;
                    }
                    let mut scores = vec![0.0f32; pos0 + m];
                    let mut i = t;
                    while i < m {
                        let p = pos0 + i;
                        for hh in 0..n_head {
                            let kvh = hh / gqa;
                            // SAFETY: row i of q (read) and attn (written) is this participant's alone.
                            let (qh, ab) = unsafe {
                                (std::slice::from_raw_parts((qp as *const f32).add(i * q_rows + hh * hd), hd),
                                 std::slice::from_raw_parts_mut((ap as *mut f32).add(i * q_rows + hh * hd), hd))
                            };
                            attn_row(qh, kc, vc, kvh, hd, kv_dim, p, inv_sqrt_hd, &mut scores, ab);
                        }
                        i += nt;
                    }
                });
            }
            matmul_dispatch(&layer.wo, &attn, m, &mut o, int_dots, igemm, pool);
            {
                let (xp, op) = (x.as_mut_ptr() as usize, o.as_ptr() as usize);
                par_for(pool, x.len(), &|a, b| {
                    // SAFETY: disjoint element ranges.
                    let (xs, os) = unsafe {
                        (std::slice::from_raw_parts_mut((xp as *mut f32).add(a), b - a),
                         std::slice::from_raw_parts((op as *const f32).add(a), b - a))
                    };
                    for i in 0..xs.len() {
                        xs[i] += os[i];
                    }
                });
            }
            {
                let (xp, hp) = (x.as_ptr() as usize, h.as_mut_ptr() as usize);
                par_for(pool, m, &|r0, r1| {
                    for i in r0..r1 {
                        // SAFETY: each participant handles a disjoint range of rows.
                        let (xr, hr) = unsafe {
                            (std::slice::from_raw_parts((xp as *const f32).add(i * n_embd), n_embd),
                             std::slice::from_raw_parts_mut((hp as *mut f32).add(i * n_embd), n_embd))
                        };
                        rmsnorm_into(xr, &layer.ffn_norm, eps, hr);
                    }
                });
            }
            matmul_dispatch(&layer.wg, &h, m, &mut gate, int_dots, igemm, pool);
            matmul_dispatch(&layer.wu, &h, m, &mut up, int_dots, igemm, pool);
            {
                let (gp, up_p) = (gate.as_mut_ptr() as usize, up.as_ptr() as usize);
                par_for(pool, gate.len(), &|a, b| {
                    // SAFETY: disjoint element ranges.
                    let (gs, us) = unsafe {
                        (std::slice::from_raw_parts_mut((gp as *mut f32).add(a), b - a),
                         std::slice::from_raw_parts((up_p as *const f32).add(a), b - a))
                    };
                    for i in 0..gs.len() {
                        gs[i] = silu(gs[i]) * us[i];
                    }
                });
            }
            matmul_dispatch(&layer.wd, &gate, m, &mut o, int_dots, igemm, pool);
            {
                let (xp, op) = (x.as_mut_ptr() as usize, o.as_ptr() as usize);
                par_for(pool, x.len(), &|a, b| {
                    // SAFETY: disjoint element ranges.
                    let (xs, os) = unsafe {
                        (std::slice::from_raw_parts_mut((xp as *mut f32).add(a), b - a),
                         std::slice::from_raw_parts((op as *const f32).add(a), b - a))
                    };
                    for i in 0..xs.len() {
                        xs[i] += os[i];
                    }
                });
            }
        }
        *pos = pos0 + m;
        PrefillOut { hidden: x, tokens: m, secs: t0.elapsed().as_secs_f64() }
    }

    /// Negative log-likelihood of `targets` after the given hidden-state rows, through the
    /// vocabulary projection in batches of rows (the Q8 GEMM path, not one matvec per row).
    /// `hidden` is `rows x n_embd` (pre-`output_norm`), `targets[r]` the token that should
    /// follow row `r`. Returns (sum of NLL in nats, rows scored).
    pub fn output_nll(&self, hidden: &[f32], rows: usize, targets: &[u32]) -> (f64, usize) {
        let n_embd = self.cfg.n_embd;
        assert_eq!(hidden.len(), rows * n_embd, "output_nll: hidden must be rows x n_embd");
        assert_eq!(targets.len(), rows, "output_nll: one target per row");
        let outm = self.out.as_ref().unwrap_or(&self.embd);
        let vocab = self.cfg.vocab;
        if let Some(&t) = targets.iter().find(|&&t| t as usize >= vocab) {
            panic!("output_nll: target id {t} is outside the vocabulary ({vocab} ids)");
        }
        let mut hn = vec![0.0f32; rows * n_embd];
        for r in 0..rows {
            rmsnorm_into(&hidden[r * n_embd..(r + 1) * n_embd], &self.out_norm, self.cfg.eps, &mut hn[r * n_embd..(r + 1) * n_embd]);
        }
        // Rows per GEMM call: bounds the logits buffer (256 rows x 152k vocab = 155 MB).
        const CHUNK: usize = 256;
        let mut c = vec![0.0f32; CHUNK.min(rows).max(1) * vocab];
        let mut total = 0.0f64;
        let mut r0 = 0;
        while r0 < rows {
            let nr = CHUNK.min(rows - r0);
            outm.matmul_into_pool(&hn[r0 * n_embd..(r0 + nr) * n_embd], nr, &mut c[..nr * vocab], &self.pool);
            for r in 0..nr {
                let lg = &c[r * vocab..(r + 1) * vocab];
                total += logsumexp(lg) - lg[targets[r0 + r] as usize] as f64;
            }
            r0 += nr;
        }
        (total, rows)
    }

    /// Greedy decode: run the prompt, then emit up to `max_new` tokens, stopping on `stop`.
    pub fn generate(&mut self, prompt: &str, max_new: usize, stop: &[u32]) -> GenResult {
        self.generate_opt(prompt, max_new, stop, true)
    }

    /// [`Model::generate`] through the f32 reference matvec instead of the integer dot.
    /// The batched verification pass of speculative decoding is f32 math, so this is the
    /// target-alone run its tokens are compared against.
    pub fn generate_ref(&mut self, prompt: &str, max_new: usize, stop: &[u32]) -> GenResult {
        self.generate_opt(prompt, max_new, stop, false)
    }

    fn generate_opt(&mut self, prompt: &str, max_new: usize, stop: &[u32], int_dots: bool) -> GenResult {
        let mut ids = self.tok.encode(prompt);
        if ids.is_empty() {
            return GenResult { text: String::new(), ids: Vec::new(), prefill_tokens: 0, prefill_s: 0.0, decode_tokens: 0, decode_s: 0.0 };
        }
        // A prompt longer than the KV cache used to panic inside prefill. Keep the
        // last `max_ctx` tokens instead, which is the part the model can condition on.
        if ids.len() > self.max_ctx {
            ids.drain(..ids.len() - self.max_ctx);
        }
        self.reset();
        let t0 = Instant::now();
        let pf = self.prefill_opt(&ids, int_dots);
        let last = pf.hidden.len() - self.cfg.n_embd;
        let mut next = if int_dots {
            argmax(self.hidden_logits(&pf.hidden[last..]))
        } else {
            // the f32 reference must not take its first token through the integer matvec
            argmax(self.hidden_logits_ref(&pf.hidden[last..]))
        };
        let prefill_s = t0.elapsed().as_secs_f64();

        let mut out_ids: Vec<u32> = Vec::new();
        let mut pos = ids.len();
        let t1 = Instant::now();
        while out_ids.len() < max_new {
            // the stop token itself is not part of the answer
            if stop.contains(&next) {
                break;
            }
            out_ids.push(next);
            if out_ids.len() >= max_new {
                break;
            }
            if pos >= self.max_ctx {
                break;
            }
            next = if int_dots { argmax(self.forward(next, pos)) } else { argmax(self.forward_ref(next, pos)) };
            pos += 1;
        }
        let decode_s = t1.elapsed().as_secs_f64();
        let text = self.tok.decode(&out_ids);
        GenResult {
            text,
            ids: out_ids.clone(),
            prefill_tokens: ids.len(),
            prefill_s,
            decode_tokens: out_ids.len(),
            decode_s,
        }
    }

    /// Perplexity with the same windowing `llama-perplexity` uses by default: full
    /// `ctx`-token windows, non-overlapping, and only the second half of each window is
    /// scored (so every scored token has at least `ctx/2` tokens of context). That makes
    /// the number directly comparable with llama.cpp's.
    pub fn perplexity(&mut self, text: &str, ctx: usize) -> PplResult {
        self.perplexity_with(text, ctx, false)
    }

    /// [`Model::perplexity`] with the long-prompt prefill through the integer GEMM when
    /// `int_prefill`. `perplexity` itself always scores through the f32 GEMM (the reference
    /// number, PPL 25.06 on the bundled text), whatever `self.int_prefill` says.
    pub fn perplexity_with(&mut self, text: &str, ctx: usize, int_prefill: bool) -> PplResult {
        let saved = self.int_prefill;
        self.int_prefill = int_prefill;
        let r = self.perplexity_inner(text, ctx);
        self.int_prefill = saved;
        r
    }

    fn perplexity_inner(&mut self, text: &str, ctx: usize) -> PplResult {
        let ids = self.tok.encode(text);
        // Clamp to what the model can hold *and* to the text: a text shorter than ctx
        // used to score nothing and return NaN.
        let ctx = ctx.min(self.max_ctx).min(ids.len()).max(1);
        if ids.len() < 3 || ctx < 3 {
            // Nothing can be scored with any context: say so instead of returning a
            // NaN that looks like a bug in the model.
            return PplResult { ppl: f64::NAN, mean_nll: f64::NAN, scored: 0, windows: 0, tokens: ids.len(), secs: 0.0 };
        }
        let first = ctx / 2;
        let mut total_nll = 0.0f64;
        let mut scored = 0usize;
        let mut windows = 0usize;
        let t0 = Instant::now();
        let mut start = 0usize;
        while start + ctx <= ids.len() {
            self.reset();
            let pf = self.prefill(&ids[start..start + ctx]);
            // score rows first..ctx-1: each predicts the token after it
            let tail = &pf.hidden[first * self.cfg.n_embd..(ctx - 1) * self.cfg.n_embd];
            let (nll, n) = self.output_nll(tail, ctx - 1 - first, &ids[start + first + 1..start + ctx]);
            total_nll += nll;
            scored += n;
            windows += 1;
            start += ctx;
        }
        let secs = t0.elapsed().as_secs_f64();
        let mean_nll = if scored > 0 { total_nll / scored as f64 } else { f64::NAN };
        PplResult { ppl: mean_nll.exp(), mean_nll, scored, windows, tokens: ids.len(), secs }
    }
}

/// How many weight tensors of the model are stored as `kind` (its `QTensor::kind`).
///
/// The load summary prints one number per stored format, because a `Q4_K_M` file is not
/// one format: the official Qwen2.5-0.5B `Q4_K_M` is 133 `Q5_0`, 12 `Q4_K`, 12 `Q6_K`
/// (requantized to `Q8` here) and 13 `Q8_0`, and a single "Q4 blocks" count hid that.
fn count_kind(m: &Model, kind: &str) -> usize {
    let mut n = 0;
    for l in &m.layers {
        for t in [&l.wq, &l.wk, &l.wv, &l.wo, &l.wg, &l.wu, &l.wd] {
            if t.kind() == kind {
                n += 1;
            }
        }
    }
    if m.embd.kind() == kind {
        n += 1;
    }
    if let Some(o) = &m.out {
        if o.kind() == kind {
            n += 1;
        }
    }
    n
}

pub struct PrefillOut {
    /// Final hidden states, `tokens x n_embd`, before `output_norm`.
    pub hidden: Vec<f32>,
    pub tokens: usize,
    pub secs: f64,
}

pub struct GenResult {
    pub text: String,
    pub ids: Vec<u32>,
    pub prefill_tokens: usize,
    pub prefill_s: f64,
    pub decode_tokens: usize,
    pub decode_s: f64,
}

pub struct PplResult {
    pub ppl: f64,
    pub mean_nll: f64,
    pub scored: usize,
    pub windows: usize,
    pub tokens: usize,
    pub secs: f64,
}

/// Peak resident set size in MB, from /proc (Linux only; None elsewhere).
pub fn peak_rss_mb() -> Option<f64> {
    let s = std::fs::read_to_string("/proc/self/status").ok()?;
    for line in s.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kb: f64 = rest.trim().split_whitespace().next()?.parse().ok()?;
            return Some(kb / 1024.0);
        }
    }
    None
}

/// ChatML, the format this model was tuned on. Kept as text so the tokenizer has to
/// handle the control tokens itself (they are matched as special tokens, not BPE'd).
pub fn chatml_prompt(user: &str) -> String {
    format!("<|im_start|>user\n{user}<|im_end|>\n<|im_start|>assistant\n")
}

/// The file the demo loads. `models.sha256` pins its byte count and sha256, and
/// `crate::models::fetch` is the only thing that fetches it: a model file that changed upstream, or a
/// URL that now serves another quantisation, produces different numbers, and a number
/// measured on an unpinned file cannot be rebuilt from the tree.
const MODEL_FILE: &str = "models/qwen2.5-0.5b-instruct-q4_0.gguf";
const MODEL_ID: &str = "qwen2.5-0.5b-instruct-q4_0.gguf";

fn find_model() -> Option<String> {
    if let Ok(p) = std::env::var("MODEL") {
        return Some(p);
    }
    for cand in [MODEL_FILE, "../models/qwen2.5-0.5b-instruct-q4_0.gguf"] {
        if std::path::Path::new(cand).exists() {
            return Some(cand.to_string());
        }
    }
    None
}

fn download_model() -> Option<String> {
    if std::env::var("RUTRIX_NO_DOWNLOAD").is_ok() {
        return None;
    }
    println!("  model file not found, fetching it through the pinned table (about 409 MB, once):");
    println!("    cargo run -p rutrix --bin models {MODEL_ID}");
    println!("  the fetch refuses a file that does not match models.sha256, so a number measured");
    println!("  after it is a number on the pinned file.");
    match crate::models::fetch(MODEL_ID) {
        Ok(path) => Some(path.display().to_string()),
        Err(e) => {
            println!("  {e}");
            None
        }
    }
}

/// The model section of `cargo run --release`. Returns false if a check failed.
pub fn run_demo(threads: usize) -> bool {
    println!();
    println!("==============================================================================");
    println!("transformer: Qwen2.5-0.5B-Instruct, Q4_0 GGUF, forward pass on the Q4 kernels");
    println!("==============================================================================");

    let path = match find_model().or_else(download_model) {
        Some(p) => p,
        None => {
            println!("  no model file and no download. Get it with:");
            println!("    cargo run -p rutrix --bin models {MODEL_ID}");
            println!("  then run again, or set MODEL=/path/to/model.gguf. Skipping the model section.");
            return true;
        }
    };

    // CTX=0 used to divide by zero below; a context of at least 3 is the smallest one
    // that can score a token (perplexity needs ctx/2 tokens of context).
    let ctx: usize = std::env::var("CTX")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(512)
        .max(3);
    let mut m = match Model::load(&path, threads, ctx) {
        Ok(m) => m,
        Err(e) => {
            println!("  LOAD FAILED: {e}");
            return false;
        }
    };
    if let Some(mb) = peak_rss_mb() {
        println!("  peak RSS    : {:.0} MB after load", mb);
    }
    println!("  threads     : {} (THREADS=n to change)", m.threads());
    println!();

    let mut ok = true;

    // ---- tokenizer against the HuggingFace reference ----
    let mut passed = 0;
    let mut failed: Vec<&str> = Vec::new();
    for (text, want) in crate::tok_vectors::VECTORS {
        let got = m.tok.encode(text);
        if got == *want {
            passed += 1;
        } else {
            failed.push(text);
            println!("  tokenizer MISMATCH for {:?}", text);
            println!("    want {want:?}");
            println!("    got  {got:?}");
        }
    }
    println!(
        "tokenizer   : {}/{} reference strings match tokenizers 0.23 (byte-level BPE + qwen2 pre-split)",
        passed,
        crate::tok_vectors::VECTORS.len()
    );
    if !crate::tok_vectors::NFC_ONLY.is_empty() {
        println!(
            "              {} decomposed-input string(s) differ by design: the reference normalizes NFC, this reader does not (neither does llama.cpp)",
            crate::tok_vectors::NFC_ONLY.len()
        );
    }
    if !failed.is_empty() {
        ok = false;
    }

    // ---- batched prefill vs token-by-token: same prompt, both paths, compare logits ----
    // The batched path is f32 math end to end, so its oracle is the token-by-token forward
    // pass with the f32 reference matvec (`forward_ref`): any difference is f32 summation
    // order only. The production decode path additionally quantizes activations to Q8 (the
    // integer dot), so it is compared against the f32 reference separately, with the bound
    // that Q8 activation noise actually reaches (about 0.5 on these logits, never the
    // argmax).
    {
        let check_ids = m.tok.encode(&chatml_prompt("The capital of France is"));
        m.reset();
        let mut ref_logits = Vec::new();
        let mut int_logits = Vec::new();
        for (i, &id) in check_ids.iter().enumerate() {
            let l = m.forward_ref(id, i);
            if i + 1 == check_ids.len() {
                ref_logits = l.to_vec();
            }
        }
        m.reset();
        for (i, &id) in check_ids.iter().enumerate() {
            let l = m.forward(id, i);
            if i + 1 == check_ids.len() {
                int_logits = l.to_vec();
            }
        }
        m.reset();
        let pf = m.prefill_batched(&check_ids); // forced: prefill() would dispatch this short prompt to the sequential path
        let last = pf.hidden.len() - m.cfg.n_embd;
        let batched_logits = m.hidden_logits_ref(&pf.hidden[last..]).to_vec();
        let mut max_diff = 0.0f64;
        let mut max_rel = 0.0f64;
        for (a, b) in ref_logits.iter().zip(&batched_logits) {
            let d = (*a as f64 - *b as f64).abs();
            max_diff = max_diff.max(d);
            max_rel = max_rel.max(d / (*a as f64).abs().max(1.0));
        }
        let same_pick = argmax(&ref_logits) == argmax(&batched_logits);
        println!();
        println!("prefill check  : batched vs token-by-token (both f32 math), same {} prompt tokens, logits at the last position:", check_ids.len());
        println!(
            "  max |logit diff| {max_diff:.2e} (rel {max_rel:.2e}); next-token argmax {} ({})",
            if same_pick { "identical" } else { "DIFFERS" },
            m.tok.decode(&[argmax(&ref_logits)])
        );
        // Expected scale of the difference: f32 summation order only (GEMM over dequantized
        // weights vs per-block Q4/Q8 f32 dot). A real bug lands in the 1e-1+ range and flips
        // the argmax; rounding sits at 1e-3 or below.
        if !same_pick || max_diff > 0.05 {
            println!("  FAIL: batched prefill does not reproduce the token-by-token f32 logits");
            ok = false;
        }
        // Integer decode path vs the f32 reference: this difference is the Q8 activation
        // quantization, by design. It must stay small and never flip the greedy pick.
        let mut int_diff = 0.0f64;
        for (a, b) in ref_logits.iter().zip(&int_logits) {
            int_diff = int_diff.max((*a as f64 - *b as f64).abs());
        }
        let int_pick_same = argmax(&ref_logits) == argmax(&int_logits);
        println!(
            "decode check   : integer Q4xQ8 matvec vs f32 reference, same prompt: max |logit diff| {int_diff:.2e}; argmax {}",
            if int_pick_same { "identical" } else { "DIFFERS" }
        );
        // Q8 activation noise on this model sits at ~0.5 max over 152k logits. A broken
        // integer kernel (wrong nibble order, dropped block, scale mixup) lands in the 5+
        // range and usually flips the argmax, so 2.0 is a loose but real tripwire.
        if !int_pick_same || int_diff > 2.0 {
            println!("  FAIL: integer decode path diverges from the f32 reference");
            ok = false;
        }
    }

    // ---- greedy generation ----
    let stop: Vec<u32> = m.tok.id_of("<|im_end|>").into_iter().collect();
    println!();
    println!("greedy generation (temperature 0, ChatML, stop at <|im_end|>):");
    let prompts = [
        "What is 2+2? Answer in one short sentence.",
        "Name the capital of Egypt and one famous thing there.",
    ];
    let mut total_decode = 0usize;
    for p in prompts {
        let prompt = chatml_prompt(p);
        let r = m.generate(&prompt, 40, &stop);
        total_decode += r.decode_tokens;
        println!("  user      : {p}");
        println!("  assistant : {}", r.text.replace('\n', " ").trim());
        println!(
            "  tokens    : prefill {} in {:.2} s ({:.1} tok/s) | decode {} in {:.2} s ({:.1} tok/s)",
            r.prefill_tokens,
            r.prefill_s,
            r.prefill_tokens as f64 / r.prefill_s.max(1e-9),
            r.decode_tokens,
            r.decode_s,
            r.decode_tokens as f64 / r.decode_s.max(1e-9)
        );
    }
    if total_decode == 0 {
        println!("  FAIL: generated nothing");
        ok = false;
    }

    // ---- threads vs tokens/s: decode (matvec, RAM-bound) and prefill (GEMM, compute) ----
    println!();
    println!("decode speed vs threads (same prompt, 16 tokens greedy, weights already in RAM):");
    println!("  threads   tok/s   ms/token   note");
    let bench_prompt = chatml_prompt("Write one sentence about memory bandwidth.");
    let mut rates: Vec<(usize, f64)> = Vec::new();
    for th in [1usize, 2, 4] {
        m.set_threads(th);
        let r = m.generate(&bench_prompt, 16, &stop);
        let rate = r.decode_tokens as f64 / r.decode_s.max(1e-9);
        rates.push((th, rate));
        if th == 1 && std::env::var("RUTRIX_STAGES").map(|v| v != "0").unwrap_or(false) {
            println!("  {}", m.head_tensor_kind());
            let rep = m.stage_report();
            let total: f64 = rep.iter().map(|(_, v)| *v).sum();
            println!("  per-stage decode ({} tokens, 1 thread):", m.stage_tokens);
            for (name, ms) in &rep {
                println!("    {:<22} {:>8.3} ms/token  {:>5.1}%", name, ms, 100.0 * ms / total.max(1e-9));
            }
            println!("    {:<22} {:>8.3} ms/token", "sum of stages", total);
        }
        println!(
            "  {:>7}   {:>5.1}   {:>8.1}   {}",
            th,
            rate,
            1000.0 / rate.max(1e-9),
            if th > 1 { "cores permitting" } else { "" }
        );
    }
    if false {
        let rep = m.stage_report();
        let total: f64 = rep.iter().map(|(_, v)| *v).sum();
        println!("  per-stage decode ({} tokens, 1 thread):", m.stage_tokens);
        for (name, ms) in &rep {
            println!("    {:<22} {:>8.3} ms/token  {:>5.1}%", name, ms, 100.0 * ms / total.max(1e-9));
        }
        println!("    {:<22} {:>8.3} ms/token", "sum of stages", total);
    }
    let (_, base) = rates[0];
    if base > 0.0 {
        let scaled = rates.iter().map(|(t, r)| (t, r / base)).collect::<Vec<_>>();
        let line = scaled
            .iter()
            .map(|(t, s)| format!("{t}t {s:.2}x"))
            .collect::<Vec<_>>()
            .join(", ");
        println!("  scaling vs 1 thread: {line}");
    }

    println!();
    let prefill_text = {
        // a real 256-token prompt: the first slice of the perplexity text
        let t = include_str!("../data/ppl.txt");
        let ids = m.tok.encode(t);
        m.tok.decode(&ids[..256.min(ids.len())])
    };
    let prefill_ids = m.tok.encode(&prefill_text);
    println!(
        "prefill speed vs threads ({}-token prompt from data/ppl.txt, batched, weights already in RAM):",
        prefill_ids.len()
    );
    println!("  threads   tok/s   ms/token   note");
    let mut prates: Vec<(usize, f64)> = Vec::new();
    let mut legacy_rates: Vec<(usize, f64)> = Vec::new();
    let mut f32_rates: Vec<(usize, f64)> = Vec::new();
    crate::gemm::init_prefill_legacy_from_env();
    for th in [1usize, 2, 4] {
        m.set_threads(th);
        // best of two alternating runs of the current prefill and of the legacy one
        // (serial non-GEMM work, per-call scratch), in this one process
        let mut best = [0.0f64; 3];
        let saved_ip = m.int_prefill;
        for _ in 0..2 {
            // 0: current (integer prefill GEMM unless disabled), 1: f32 GEMM with the parallel
            // non-GEMM work, 2: legacy (serial non-GEMM work, per-call scratch, f32 GEMM)
            for (k, (legacy, ip)) in [(false, saved_ip), (false, false), (true, false)].into_iter().enumerate() {
                crate::gemm::set_prefill_legacy(legacy);
                m.int_prefill = ip;
                m.reset();
                let pf = m.prefill(&prefill_ids);
                best[k] = best[k].max(pf.tokens as f64 / pf.secs.max(1e-9));
            }
        }
        crate::gemm::set_prefill_legacy(false);
        m.int_prefill = saved_ip;
        f32_rates.push((th, best[1]));
        legacy_rates.push((th, best[2]));
        let rate = best[0];
        prates.push((th, rate));
        println!(
            "  {:>7}   {:>5.1}   {:>8.1}   {}",
            th,
            rate,
            1000.0 / rate.max(1e-9),
            if th > 1 { "cores permitting" } else { "" }
        );
    }
    let (_, pbase) = prates[0];
    if pbase > 0.0 {
        let line = prates
            .iter()
            .map(|(t, r)| format!("{t}t {:.2}x", r / pbase))
            .collect::<Vec<_>>()
            .join(", ");
        println!("  scaling vs 1 thread: {line}");
    }
    {
        let line = f32_rates
            .iter()
            .map(|(t, r)| format!("{t}t {:.1} tok/s ({:.2}x)", r, r / f32_rates[0].1))
            .collect::<Vec<_>>()
            .join(", ");
        println!("  f32-GEMM prefill (parallel non-GEMM work, no integer GEMM), same process: {line}");
    }
    {
        let line = legacy_rates
            .iter()
            .map(|(t, r)| format!("{t}t {:.1} tok/s ({:.2}x)", r, r / legacy_rates[0].1))
            .collect::<Vec<_>>()
            .join(", ");
        println!("  legacy prefill (serial non-GEMM work, per-call scratch), same process: {line}");
    }
    m.set_threads(threads);

    // ---- perplexity (windows are prefilled batched, then scored in one GEMM per window) ----
    let ppl_text = include_str!("../data/ppl.txt");
    // The context the model will actually use: CTX clamped to what the model was
    // trained for (and to the text). Printing the raw CTX overstated it.
    let ppl_ctx = ctx.min(m.max_ctx).min(m.tok.encode(ppl_text).len()).max(3);
    let n_win = m.tok.encode(ppl_text).len() / ppl_ctx;
    println!(
        "  scoring {n_win} windows of {ppl_ctx} tokens (batched prefill; the token-by-token run took about a minute on one core)"
    );
    let ppl = m.perplexity(ppl_text, ppl_ctx);
    println!();
    println!("perplexity (ctx {ppl_ctx}, non-overlapping windows, data/ppl.txt):");
    println!(
        "  {} tokens, {} windows, {} scored, mean NLL {:.4} nats -> PPL {:.2}",
        ppl.tokens, ppl.windows, ppl.scored, ppl.mean_nll, ppl.ppl
    );
    println!(
        "  {} window tokens in {:.1} s = {:.1} tok/s of prefill+scoring (expected PPL 25.06; scored through the f32 GEMM)",
        ppl.windows * ppl_ctx,
        ppl.secs,
        (ppl.windows * ppl_ctx) as f64 / ppl.secs.max(1e-9)
    );
    if m.int_prefill && ppl.windows > 0 {
        let pi = m.perplexity_with(ppl_text, ppl_ctx, true);
        println!(
            "  same text with the integer prefill GEMM (activations rounded to Q8 like decode): PPL {:.2} (mean NLL {:.4}, f32 GEMM {:.4}); {:.1} tok/s",
            pi.ppl, pi.mean_nll, ppl.mean_nll, (pi.windows * ppl_ctx) as f64 / pi.secs.max(1e-9)
        );
    }
    if ppl.windows == 0 {
        println!(
            "  no window could be scored: data/ppl.txt encodes to {} tokens, fewer than the {ppl_ctx}-token window needs",
            ppl.tokens
        );
        ok = false;
    } else if !(ppl.ppl.is_finite() && ppl.ppl > 1.0 && ppl.ppl < 200.0) {
        println!("  FAIL: perplexity {:.2} is outside the sanity range (1, 200)", ppl.ppl);
        ok = false;
    }
    if let Some(mb) = peak_rss_mb() {
        println!("  peak RSS    : {:.0} MB", mb);
    }
    println!();
    println!("  Every number above is this machine, this build. Compare PPL with llama.cpp on the");
    println!("  same file (see README) before trusting the forward pass on a new model.");
    ok
}

#[cfg(test)]
mod decode_tests {
    use super::*;

    /// The vector decode agrees with the software one on every pattern that is not a NaN,
    /// and returns a NaN wherever the software one does. The NaN payloads are the one place
    /// the two instructions differ, and that is asserted rather than glossed.
    #[test]
    fn the_vector_decode_matches_the_software_one_everywhere_but_nan_payloads() {
        let src: Vec<u16> = (0..=u16::MAX).collect();
        let mut got = vec![0.0f32; src.len()];
        decode_f16_row(&src, &mut got);
        let mut nan_patterns = 0;
        for (i, &h) in src.iter().enumerate() {
            let want = f16_to_f32(h);
            let exp = (h >> 10) & 0x1F;
            let mant = h & 0x3FF;
            if exp == 0x1F && mant != 0 {
                nan_patterns += 1;
                assert!(got[i].is_nan() && want.is_nan(), "f16 {i:#06x}: not both NaN");
            } else {
                assert_eq!(got[i].to_bits(), want.to_bits(), "f16 {i:#06x}: got {} want {}", got[i], want);
            }
        }
        assert_eq!(nan_patterns, 2046, "every NaN pattern was covered (2 signs x 1023 payloads)");
    }

    /// A row that is not a multiple of eight still decodes: the tail takes the software
    /// path and the whole row must still match.
    #[test]
    fn a_ragged_row_decodes_too() {
        for n in 0..40usize {
            let src: Vec<u16> = (0..n as u16).map(|i| i.wrapping_mul(259)).collect();
            let mut got = vec![0.0f32; n];
            decode_f16_row(&src, &mut got);
            for (i, &h) in src.iter().enumerate() {
                assert_eq!(got[i].to_bits(), f16_to_f32(h).to_bits(), "n={n} i={i}");
            }
        }
    }
}
