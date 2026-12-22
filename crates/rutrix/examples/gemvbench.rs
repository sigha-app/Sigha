//! What one token costs on the f32 path, stage by stage, and what the same arithmetic
//! costs in a kernel written for the shape.
//!
//! Three measurements, each with its reference beside it:
//!
//! 1. the core clock, from a dependent add chain (one add per cycle by definition);
//! 2. the matvec, `gemm::sgemv_avx2` as it stands against the same arithmetic with the
//!    accumulator in registers (`w` is `fan_in x fan_out`, row-major, `out = w^T x`);
//! 3. the decode attention row, `model::attn_row`'s shape - one query against `ctx`
//!    cached keys, f16 in the cache - against the same loop with the f16 decode done 8
//!    values at a time (`vcvtph2ps`) instead of one software conversion per element.
//!
//! Every number is measured on THIS machine: an EPYC 9755, 32 MiB of L3, one visible
//! core. Anything that depends on cache size or on threads does not transfer to a
//! 4-core laptop with 6 MiB of L3; cycles/MAC at a fixed shape does.

use rutrix::f16::f16_to_f32;
use rutrix::gemm;
use std::arch::x86_64::*;
use std::hint::black_box;
use std::time::Instant;

fn fill(v: &mut [f32], seed: u64) {
    let mut s = seed;
    for x in v.iter_mut() {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x = ((s >> 40) as f32 / (1u64 << 24) as f32) - 0.5;
    }
}

/// The clock the cycles column is quoted at: the target machine's 2.3 GHz. The
/// nanosecond columns are measured here; the cycles columns are `ns * 2.3`, a
/// conversion and not a measurement, so a cycles/MAC figure is comparable with a
/// number taken on the target.
const TARGET_GHZ: f64 = 2.3;

// ---------------------------------------------------------------- matvec

/// Reference: accumulator in registers, 64 outputs per tile, fan_in innermost.
#[target_feature(enable = "avx2,fma")]
unsafe fn sgemv_ref_inner(w: &[f32], x: &[f32], out: &mut [f32], fan_in: usize) {
    let n = out.len();
    let mut j0 = 0;
    while j0 + 64 <= n {
        let (mut a0, mut a1, mut a2, mut a3) = (
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
        );
        let (mut a4, mut a5, mut a6, mut a7) = (
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
            _mm256_setzero_ps(),
        );
        for i in 0..fan_in {
            let xi = _mm256_set1_ps(*x.get_unchecked(i));
            let row = w.as_ptr().add(i * n + j0);
            a0 = _mm256_fmadd_ps(xi, _mm256_loadu_ps(row), a0);
            a1 = _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(8)), a1);
            a2 = _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(16)), a2);
            a3 = _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(24)), a3);
            a4 = _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(32)), a4);
            a5 = _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(40)), a5);
            a6 = _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(48)), a6);
            a7 = _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(56)), a7);
        }
        let op = out.as_mut_ptr().add(j0);
        _mm256_storeu_ps(op, a0);
        _mm256_storeu_ps(op.add(8), a1);
        _mm256_storeu_ps(op.add(16), a2);
        _mm256_storeu_ps(op.add(24), a3);
        _mm256_storeu_ps(op.add(32), a4);
        _mm256_storeu_ps(op.add(40), a5);
        _mm256_storeu_ps(op.add(48), a6);
        _mm256_storeu_ps(op.add(56), a7);
        j0 += 64;
    }
    while j0 < n {
        let mut s = 0.0f32;
        for i in 0..fan_in {
            s += x[i] * w[i * n + j0];
        }
        out[j0] = s;
        j0 += 1;
    }
}

fn sgemv_ref(w: &[f32], x: &[f32], out: &mut [f32], fan_in: usize) {
    if gemm::avx2_available() {
        unsafe { sgemv_ref_inner(w, x, out, fan_in) }
    } else {
        let n = out.len();
        for j in 0..n {
            let mut s = 0.0f32;
            for i in 0..fan_in {
                s += x[i] * w[i * n + j];
            }
            out[j] = s;
        }
    }
}

fn bench_matvec(
    f: fn(&[f32], &[f32], &mut [f32], usize),
    w: &[f32],
    x: &[f32],
    out: &mut [f32],
    fan_in: usize,
) -> f64 {
    let macs = w.len() as f64;
    let reps = if macs > 100_000.0 { 400 } else { 4000 };
    let mut best = f64::MAX;
    for _ in 0..6 {
        let t = Instant::now();
        for _ in 0..reps {
            f(w, x, out, fan_in);
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&out[0]);
    best
}

// ---------------------------------------------------------------- decode attention

const HD: usize = 32;

fn decode_scalar(kb: &[u16], out: &mut [f32]) {
    for (d, &h) in out.iter_mut().zip(kb) {
        *d = f16_to_f32(h);
    }
}

/// The same conversion 8 values at a time: `vcvtph2ps` is exact and bit-identical to
/// the software path (proved by the exhaustive round-trip in `f16`'s tests).
#[target_feature(enable = "avx2,fma,f16c")]
unsafe fn decode_vec(kb: &[u16], out: &mut [f32]) {
    let n = kb.len().min(out.len());
    let mut i = 0;
    while i + 8 <= n {
        let h = _mm_loadu_si128(kb.as_ptr().add(i) as *const __m128i);
        _mm256_storeu_ps(out.as_mut_ptr().add(i), _mm256_cvtph_ps(h));
        i += 8;
    }
    while i < n {
        out[i] = f16_to_f32(kb[i]);
        i += 1;
    }
}

/// The tree's shape: one 8-lane accumulator and a shuffle reduction (`hadd` twice), which
/// is what `model::dot4_avx2` does for a 32-element head. A store plus a scalar sum of
/// eight lanes would cost more than the multiply.
#[target_feature(enable = "avx2,fma")]
unsafe fn dot_avx2(a: &[f32], b: &[f32]) -> f32 {
    let n = a.len().min(b.len());
    let mut acc = _mm256_setzero_ps();
    let mut i = 0;
    while i + 8 <= n {
        acc = _mm256_fmadd_ps(_mm256_loadu_ps(a.as_ptr().add(i)), _mm256_loadu_ps(b.as_ptr().add(i)), acc);
        i += 8;
    }
    let hi = _mm256_extractf128_ps(acc, 1);
    let lo = _mm256_castps256_ps128(acc);
    let mut s = _mm_add_ps(lo, hi);
    s = _mm_hadd_ps(s, s);
    s = _mm_hadd_ps(s, s);
    let mut out = _mm_cvtss_f32(s);
    while i < n {
        out += a[i] * b[i];
        i += 1;
    }
    out
}

fn dot(a: &[f32], b: &[f32]) -> f32 {
    if gemm::avx2_available() {
        unsafe { dot_avx2(a, b) }
    } else {
        let mut s = 0.0f32;
        for i in 0..a.len().min(b.len()) {
            s += a[i] * b[i];
        }
        s
    }
}

fn axpy(p: f32, v: &[f32], ab: &mut [f32]) {
    let n = v.len().min(ab.len());
    let mut i = 0;
    if gemm::avx2_available() {
        unsafe {
            let pv = _mm256_set1_ps(p);
            while i + 8 <= n {
                let x = _mm256_loadu_ps(ab.as_ptr().add(i));
                let y = _mm256_loadu_ps(v.as_ptr().add(i));
                _mm256_storeu_ps(ab.as_mut_ptr().add(i), _mm256_fmadd_ps(pv, y, x));
                i += 8;
            }
        }
    }
    while i < n {
        ab[i] += p * v[i];
        i += 1;
    }
}

fn softmax(v: &mut [f32]) {
    let mut mx = f32::NEG_INFINITY;
    for &x in v.iter() {
        mx = mx.max(x);
    }
    let mut s = 0.0f32;
    for x in v.iter_mut() {
        *x = (*x - mx).exp();
        s += *x;
    }
    let inv = 1.0 / s;
    for x in v.iter_mut() {
        *x *= inv;
    }
}

/// One (layer, head) of a decode step: `ctx` keys and values, f16 in the cache.
fn attn_row(qh: &[f32], kc: &[u16], vc: &[u16], kvh: usize, kv_dim: usize, pos: usize, scores: &mut [f32], ab: &mut [f32], vec: bool) {
    let inv = 1.0 / (HD as f32).sqrt();
    let mut row = [0.0f32; HD];
    for t in 0..=pos {
        let kb = &kc[t * kv_dim + kvh * HD..t * kv_dim + kvh * HD + HD];
        if vec {
            rutrix::model::decode_f16_row(kb, &mut row);
        } else {
            decode_scalar(kb, &mut row);
        }
        scores[t] = dot(qh, &row) * inv;
    }
    softmax(&mut scores[..=pos]);
    for a in ab.iter_mut() {
        *a = 0.0;
    }
    for t in 0..=pos {
        let vb = &vc[t * kv_dim + kvh * HD..t * kv_dim + kvh * HD + HD];
        if vec {
            rutrix::model::decode_f16_row(vb, &mut row);
        } else {
            decode_scalar(vb, &mut row);
        }
        axpy(scores[t], &row, ab);
    }
}

fn bench_attn(vec: bool, ctx: usize, layers: usize, heads: usize) -> f64 {
    let kv_dim = heads * HD;
    let mut q = vec![0.0f32; HD];
    fill(&mut q, 3);
    let mut kc = vec![0u16; ctx * kv_dim];
    let mut vc = vec![0u16; ctx * kv_dim];
    for i in 0..kc.len() {
        kc[i] = (i.wrapping_mul(7919) & 0x7FFF) as u16;
        vc[i] = (i.wrapping_mul(1543) & 0x7FFF) as u16;
    }
    let mut scores = vec![0.0f32; ctx];
    let mut ab = vec![0.0f32; HD];
    let reps = 40;
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    attn_row(&q, &kc, &vc, h, kv_dim, ctx - 1, &mut scores, &mut ab, vec);
                }
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&ab[0]);
    best
}


/// All heads of one layer in one pass: the key row is decoded once (kv_dim values, 8 at a
/// time) and every head reads its slice of it, instead of one decode per head per key.
fn attn_layer_all_heads(q: &[f32], kc: &[u16], vc: &[u16], kv_dim: usize, pos: usize, heads: usize, scores: &mut [f32], ab: &mut [f32]) {
    let inv = 1.0 / (HD as f32).sqrt();
    let mut row = vec![0.0f32; kv_dim];
    let mut acc = vec![0.0f32; kv_dim];
    for t in 0..=pos {
        let kb = &kc[t * kv_dim..t * kv_dim + kv_dim];
        if gemm::avx2_available() {
            unsafe { decode_vec(kb, &mut row) }
        } else {
            decode_scalar(kb, &mut row);
        }
        for h in 0..heads {
            let qh = &q[h * HD..h * HD + HD];
            let kd = &row[h * HD..h * HD + HD];
            scores[h * (pos + 1) + t] = dot(qh, kd) * inv;
        }
    }
    for h in 0..heads {
        softmax(&mut scores[h * (pos + 1)..h * (pos + 1) + pos + 1]);
        for a in ab[h * HD..h * HD + HD].iter_mut() { *a = 0.0; }
    }
    for t in 0..=pos {
        let vb = &vc[t * kv_dim..t * kv_dim + kv_dim];
        if gemm::avx2_available() {
            unsafe { decode_vec(vb, &mut acc) }
        } else {
            decode_scalar(vb, &mut acc);
        }
        for h in 0..heads {
            let p = scores[h * (pos + 1) + t];
            axpy(p, &acc[h * HD..h * HD + HD], &mut ab[h * HD..h * HD + HD]);
        }
    }
}

fn bench_attn_all(ctx: usize, layers: usize, heads: usize) -> f64 {
    let kv_dim = heads * HD;
    let mut q = vec![0.0f32; kv_dim];
    fill(&mut q, 3);
    let mut kc = vec![0u16; ctx * kv_dim];
    let mut vc = vec![0u16; ctx * kv_dim];
    for i in 0..kc.len() {
        kc[i] = (i.wrapping_mul(7919) & 0x7FFF) as u16;
        vc[i] = (i.wrapping_mul(1543) & 0x7FFF) as u16;
    }
    let mut scores = vec![0.0f32; heads * ctx];
    let mut ab = vec![0.0f32; kv_dim];
    let reps = 40;
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                attn_layer_all_heads(&q, &kc, &vc, kv_dim, ctx - 1, heads, &mut scores, &mut ab);
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&ab[0]);
    best
}


// ---- dot variants, to separate call overhead from instruction count ----------------

/// A: one call per key, 8-lane accumulator, shuffle reduction (what the tree does).
fn scores_a(q: &[f32], row: &[f32], out: &mut [f32], inv: f32) {
    out[0] = dot(q, row) * inv;
}

/// B: the same arithmetic with the call inlined by hand - same instructions, no call.
#[inline(always)]
fn scores_b(q: &[f32], row: &[f32], out: &mut [f32], inv: f32) {
    let n = q.len().min(row.len());
    let mut acc = 0.0f32;
    if gemm::avx2_available() {
        unsafe {
            let mut v = _mm256_setzero_ps();
            let mut i = 0;
            while i + 8 <= n {
                v = _mm256_fmadd_ps(_mm256_loadu_ps(q.as_ptr().add(i)), _mm256_loadu_ps(row.as_ptr().add(i)), v);
                i += 8;
            }
            let hi = _mm256_extractf128_ps(v, 1);
            let lo = _mm256_castps256_ps128(v);
            let mut s = _mm_add_ps(lo, hi);
            s = _mm_hadd_ps(s, s);
            s = _mm_hadd_ps(s, s);
            acc = _mm_cvtss_f32(s);
            while i < n {
                acc += q[i] * row[i];
                i += 1;
            }
        }
    } else {
        for i in 0..n {
            acc += q[i] * row[i];
        }
    }
    out[0] = acc * inv;
}

/// C: four keys at once. Four accumulators, one reduction for all four: two `hadd` at the
/// first level, one at the second, so four keys cost one reduction instead of four.
#[target_feature(enable = "avx2,fma")]
unsafe fn scores_c4(q: &[f32], rows: [&[f32]; 4], out: &mut [f32; 4], inv: f32) {
    let n = q.len();
    let mut v = [_mm256_setzero_ps(); 4];
    let mut i = 0;
    while i + 8 <= n {
        let qv = _mm256_loadu_ps(q.as_ptr().add(i));
        let mut k = 0;
        while k < 4 {
            v[k] = _mm256_fmadd_ps(qv, _mm256_loadu_ps(rows[k].as_ptr().add(i)), v[k]);
            k += 1;
        }
        i += 8;
    }
    // one reduction for four vectors: (a,b) and (c,d) at level 1, the pair at level 2
    let h01 = _mm256_hadd_ps(v[0], v[1]);
    let h23 = _mm256_hadd_ps(v[2], v[3]);
    let h = _mm256_hadd_ps(h01, h23);
    let lo = _mm256_castps256_ps128(h);
    let hi = _mm256_extractf128_ps(h, 1);
    let s = _mm_add_ps(lo, hi);
    let mut tmp = [0.0f32; 4];
    _mm_storeu_ps(tmp.as_mut_ptr(), s);
    for k in 0..4 {
        out[k] = tmp[k] * inv;
    }
}

/// The attention row with a selectable score kernel, so the three can be compared in the
/// same loop, on the same data, with the same decode.
fn attn_row_variant(qh: &[f32], kc: &[u16], vc: &[u16], kvh: usize, kv_dim: usize, pos: usize, scores: &mut [f32], ab: &mut [f32], variant: u8) {
    let inv = 1.0 / (HD as f32).sqrt();
    let mut row = [0.0f32; HD];
    let mut rows = [[0.0f32; HD]; 4];
    let mut t = 0;
    match variant {
        0 | 1 => {
            while t <= pos {
                let kb = &kc[t * kv_dim + kvh * HD..t * kv_dim + kvh * HD + HD];
                rutrix::model::decode_f16_row(kb, &mut row);
                let mut one = [0.0f32; 1];
                if variant == 0 {
                    scores_a(qh, &row, &mut one, inv);
                } else {
                    scores_b(qh, &row, &mut one, inv);
                }
                scores[t] = one[0];
                t += 1;
            }
        }
        _ => {
            while t + 4 <= pos + 1 {
                for k in 0..4 {
                    let kk = (t + k) * kv_dim + kvh * HD;
                    rutrix::model::decode_f16_row(&kc[kk..kk + HD], &mut rows[k]);
                }
                let mut four = [0.0f32; 4];
                unsafe { scores_c4(qh, [&rows[0], &rows[1], &rows[2], &rows[3]], &mut four, inv) };
                for k in 0..4 {
                    scores[t + k] = four[k];
                }
                t += 4;
            }
            while t <= pos {
                let kb = &kc[t * kv_dim + kvh * HD..t * kv_dim + kvh * HD + HD];
                rutrix::model::decode_f16_row(kb, &mut row);
                let mut one = [0.0f32; 1];
                scores_b(qh, &row, &mut one, inv);
                scores[t] = one[0];
                t += 1;
            }
        }
    }
    softmax(&mut scores[..=pos]);
    for a in ab.iter_mut() {
        *a = 0.0;
    }
    for t in 0..=pos {
        let vb = &vc[t * kv_dim + kvh * HD..t * kv_dim + kvh * HD + HD];
        rutrix::model::decode_f16_row(vb, &mut row);
        axpy(scores[t], &row, ab);
    }
}

fn bench_attn_variant(variant: u8, ctx: usize, layers: usize, heads: usize) -> f64 {
    let kv_dim = heads * HD;
    let mut q = vec![0.0f32; HD];
    fill(&mut q, 3);
    let mut kc = vec![0u16; ctx * kv_dim];
    let mut vc = vec![0u16; ctx * kv_dim];
    for i in 0..kc.len() {
        kc[i] = (i.wrapping_mul(7919) & 0x7FFF) as u16;
        vc[i] = (i.wrapping_mul(1543) & 0x7FFF) as u16;
    }
    let mut scores = vec![0.0f32; ctx];
    let mut ab = vec![0.0f32; HD];
    let reps = 40;
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    attn_row_variant(&q, &kc, &vc, h, kv_dim, ctx - 1, &mut scores, &mut ab, variant);
                }
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&ab[0]);
    best
}

// ---- decomposing one iteration of the row ------------------------------------------

/// One (layer, head) of the decode row, with one part of the iteration removed at a time.
/// Every variant walks the same `ctx` keys over the same cache, so the difference between
/// two rows is the part that was removed.
unsafe fn row_decomposed(
    qh: &[f32],
    kc: &[u16],
    kv_dim: usize,
    pos: usize,
    variant: u8,
    sink: &mut f32,
) {
    let inv = 1.0 / (HD as f32).sqrt();
    let mut row = [0.0f32; HD];
    let mut buf = [0.0f32; 8 * HD];
    match variant {
        // 0: what the tree does - decode, then one call per key
        0 => {
            for t in 0..=pos {
                let kb = &kc[t * kv_dim..t * kv_dim + HD];
                rutrix::model::decode_f16_row(kb, &mut row);
                *sink += dot(qh, &row) * inv;
            }
        }
        // 1: decode only, the dot removed
        1 => {
            for t in 0..=pos {
                let kb = &kc[t * kv_dim..t * kv_dim + HD];
                rutrix::model::decode_f16_row(kb, &mut row);
                *sink += row[0];
            }
        }
        // 2: the dot only, on one row decoded once (no decode in the loop)
        2 => {
            rutrix::model::decode_f16_row(&kc[..HD], &mut row);
            for _ in 0..=pos {
                *sink += dot(qh, &row) * inv;
            }
        }
        // 3: the dot with the reduction removed - the four lanes are stored, not summed
        3 => {
            rutrix::model::decode_f16_row(&kc[..HD], &mut row);
            for _ in 0..=pos {
                let mut v = _mm256_setzero_ps();
                let mut i = 0;
                while i + 8 <= HD {
                    v = _mm256_fmadd_ps(_mm256_loadu_ps(qh.as_ptr().add(i)), _mm256_loadu_ps(row.as_ptr().add(i)), v);
                    i += 8;
                }
                let mut tmp = [0.0f32; 8];
                _mm256_storeu_ps(tmp.as_mut_ptr(), v);
                *sink += tmp[0];
            }
        }
        // 4: the dot and the reduction, on raw pointers (no slice indexing in the loop)
        4 => {
            rutrix::model::decode_f16_row(&kc[..HD], &mut row);
            let qp = qh.as_ptr();
            let rp = row.as_ptr();
            for _ in 0..=pos {
                let mut v = _mm256_setzero_ps();
                let mut i = 0;
                while i + 8 <= HD {
                    v = _mm256_fmadd_ps(_mm256_loadu_ps(qp.add(i)), _mm256_loadu_ps(rp.add(i)), v);
                    i += 8;
                }
                let hi = _mm256_extractf128_ps(v, 1);
                let lo = _mm256_castps256_ps128(v);
                let mut s = _mm_add_ps(lo, hi);
                s = _mm_hadd_ps(s, s);
                s = _mm_hadd_ps(s, s);
                *sink += _mm_cvtss_f32(s) * inv;
            }
        }
        // 5: eight keys decoded into one buffer first, then eight dots over it
        _ => {
            let mut t = 0;
            while t + 8 <= pos + 1 {
                for k in 0..8 {
                    let kb = &kc[(t + k) * kv_dim..(t + k) * kv_dim + HD];
                    rutrix::model::decode_f16_row(kb, &mut buf[k * HD..k * HD + HD]);
                }
                for k in 0..8 {
                    *sink += dot(qh, &buf[k * HD..k * HD + HD]) * inv;
                }
                t += 8;
            }
            while t <= pos {
                let kb = &kc[t * kv_dim..t * kv_dim + HD];
                rutrix::model::decode_f16_row(kb, &mut row);
                *sink += dot(qh, &row) * inv;
                t += 1;
            }
        }
    }
}

fn bench_decomposed(variant: u8, ctx: usize, layers: usize, heads: usize) -> f64 {
    let kv_dim = heads * HD;
    let mut q = vec![0.0f32; HD];
    fill(&mut q, 3);
    let mut kc = vec![0u16; ctx * kv_dim];
    for i in 0..kc.len() {
        kc[i] = (i.wrapping_mul(7919) & 0x7FFF) as u16;
    }
    let reps = 60;
    let mut best = f64::MAX;
    let mut sink = 0.0f32;
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    unsafe { row_decomposed(&q, &kc[h * HD..], kv_dim, ctx - 1, variant, &mut sink) };
                }
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(sink);
    best
}

// ---- the V pass, the feature check, and the structure of the real row ----------------

/// What one `gemm::avx2_available()` costs. The tree calls it twice per key inside
/// `attn_row`, which is 8,192 calls a token at ctx 256, 4 layers, 4 heads.
fn bench_feature_check() -> f64 {
    let reps = 1_000_000;
    let mut n = 0u64;
    let t = Instant::now();
    for _ in 0..reps {
        if gemm::avx2_available() {
            n += 1;
        }
    }
    let per = t.elapsed().as_secs_f64() / reps as f64;
    black_box(n);
    per
}

/// The V pass of one token: decode a cached value row and add `p * v` into the accumulator.
/// `variant` 0 is both, 1 the decode only, 2 the axpy only (valid here: the accumulator
/// changes every iteration, so nothing can be hoisted).
fn bench_v_pass(variant: u8, ctx: usize, layers: usize, heads: usize) -> f64 {
    let kv_dim = heads * HD;
    let mut vc = vec![0u16; ctx * kv_dim];
    for i in 0..vc.len() {
        vc[i] = (i.wrapping_mul(1543) & 0x7FFF) as u16;
    }
    let mut row = [0.0f32; HD];
    let mut ab = [0.0f32; HD];
    let p = 0.001f32;
    let reps = 60;
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    for k in 0..ctx {
                        let vb = &vc[k * kv_dim + h * HD..k * kv_dim + h * HD + HD];
                        match variant {
                            0 => {
                                rutrix::model::decode_f16_row(vb, &mut row);
                                axpy(p, &row, &mut ab);
                            }
                            1 => rutrix::model::decode_f16_row(vb, &mut row),
                            _ => axpy(p, &row, &mut ab),
                        }
                    }
                }
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&ab[0]);
    best
}

/// The row as `attn_row` writes it, and the same row with the feature test hoisted out of
/// the key loops. `hoisted` false reproduces the tree: two `avx2_available()` calls per key.
fn bench_row_structure(hoisted: bool, ctx: usize, layers: usize, heads: usize) -> f64 {
    let kv_dim = heads * HD;
    let mut q = vec![0.0f32; HD];
    fill(&mut q, 3);
    let mut kc = vec![0u16; ctx * kv_dim];
    let mut vc = vec![0u16; ctx * kv_dim];
    for i in 0..kc.len() {
        kc[i] = (i.wrapping_mul(7919) & 0x7FFF) as u16;
        vc[i] = (i.wrapping_mul(1543) & 0x7FFF) as u16;
    }
    let mut scores = vec![0.0f32; ctx];
    let mut ab = vec![0.0f32; HD];
    let mut row = [0.0f32; HD];
    let inv = 1.0 / (HD as f32).sqrt();
    let reps = 60;
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    let avx_once = gemm::avx2_available();
                    for k in 0..ctx {
                        let kb = &kc[k * kv_dim + h * HD..k * kv_dim + h * HD + HD];
                        rutrix::model::decode_f16_row(kb, &mut row);
                        let avx = if hoisted { avx_once } else { gemm::avx2_available() };
                        scores[k] = if avx { dot(&q, &row) } else { 0.0 } * inv;
                    }
                    softmax(&mut scores[..ctx]);
                    for a in ab.iter_mut() {
                        *a = 0.0;
                    }
                    for k in 0..ctx {
                        let vb = &vc[k * kv_dim + h * HD..k * kv_dim + h * HD + HD];
                        rutrix::model::decode_f16_row(vb, &mut row);
                        let avx = if hoisted { avx_once } else { gemm::avx2_available() };
                        if avx {
                            axpy(scores[k], &row, &mut ab);
                        }
                    }
                }
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&ab[0]);
    best
}

/// The V pass with the accumulator held in registers across all the keys instead of read
/// and written back once per key: `ab` is loaded once and stored once per (layer, head),
/// where the tree's `axpy` loads and stores it 256 times.
#[target_feature(enable = "avx2,fma")]
unsafe fn bench_v_pass_register(ctx: usize, layers: usize, heads: usize, kv_dim: usize, vc: &[u16]) -> f64 {
    let reps = 60;
    let mut best = f64::MAX;
    let mut out = [0.0f32; HD];
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    let mut a0 = _mm256_setzero_ps();
                    let mut a1 = _mm256_setzero_ps();
                    let mut a2 = _mm256_setzero_ps();
                    let mut a3 = _mm256_setzero_ps();
                    for k in 0..ctx {
                        let vb = &vc[k * kv_dim + h * HD..k * kv_dim + h * HD + HD];
                        let mut row = [0.0f32; HD];
                        rutrix::model::decode_f16_row(vb, &mut row);
                        let p = 0.001f32;
                        let pv = _mm256_set1_ps(p);
                        a0 = _mm256_fmadd_ps(pv, _mm256_loadu_ps(row.as_ptr()), a0);
                        a1 = _mm256_fmadd_ps(pv, _mm256_loadu_ps(row.as_ptr().add(8)), a1);
                        a2 = _mm256_fmadd_ps(pv, _mm256_loadu_ps(row.as_ptr().add(16)), a2);
                        a3 = _mm256_fmadd_ps(pv, _mm256_loadu_ps(row.as_ptr().add(24)), a3);
                    }
                    _mm256_storeu_ps(out.as_mut_ptr(), a0);
                    _mm256_storeu_ps(out.as_mut_ptr().add(8), a1);
                    _mm256_storeu_ps(out.as_mut_ptr().add(16), a2);
                    _mm256_storeu_ps(out.as_mut_ptr().add(24), a3);
                }
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&out[0]);
    best
}

// ---- int16 cache: the user's variant, timed and priced in error ---------------------

/// The K sweep against an int16 cache with one scale per row, against the f16 cache.
/// Returns (us per token, max |score difference|, inversions among the 256 scores, argmax
/// changed).
fn bench_int16_k(ctx: usize, layers: usize, heads: usize) -> (f64, f32, usize, bool) {
    let kv_dim = heads * HD;
    let mut q = vec![0.0f32; HD];
    fill(&mut q, 3);
    // f16 cache, as the tree holds it
    let mut kf = vec![0.0f32; ctx * kv_dim];
    fill(&mut kf, 17);
    let mut kc = vec![0u16; ctx * kv_dim];
    for i in 0..kf.len() {
        kc[i] = rutrix::f16::f16_from_f32(kf[i]);
        kf[i] = f16_to_f32(kc[i]);
    }
    // int16 cache: one scale per key row (a whole key vector), quantised from the f16 values
    let mut ki = vec![0i16; ctx * kv_dim];
    let mut scale = vec![0.0f32; ctx];
    for t in 0..ctx {
        let mut mx = 0.0f32;
        for d in 0..kv_dim {
            mx = mx.max(kf[t * kv_dim + d].abs());
        }
        let s = if mx > 0.0 { mx / 32767.0 } else { 1.0 };
        scale[t] = s;
        for d in 0..kv_dim {
            ki[t * kv_dim + d] = (kf[t * kv_dim + d] / s).round().clamp(-32767.0, 32767.0) as i16;
        }
    }
    let qmx = q.iter().fold(0.0f32, |a, b| a.max(b.abs()));
    let qs = if qmx > 0.0 { qmx / 32767.0 } else { 1.0 };
    let qi: Vec<i16> = q.iter().map(|&v| (v / qs).round().clamp(-32767.0, 32767.0) as i16).collect();
    let inv = 1.0 / (HD as f32).sqrt();

    // time: f16 sweep (decode + f32 dot) against int16 sweep (integer dot, no decode)
    let reps = 60;
    let mut best_f16 = f64::MAX;
    let mut best_i16 = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    for t in 0..ctx {
                        let kb = &kc[t * kv_dim + h * HD..t * kv_dim + h * HD + HD];
                        let mut row = [0.0f32; HD];
                        rutrix::model::decode_f16_row(kb, &mut row);
                        black_box(dot(&q, &row));
                    }
                }
            }
        }
        best_f16 = best_f16.min(t0.elapsed().as_secs_f64() / reps as f64);
        let t1 = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    for t in 0..ctx {
                        let kb = &ki[t * kv_dim + h * HD..t * kv_dim + h * HD + HD];
                        let mut acc = 0i32;
                        unsafe {
                            let mut v = _mm256_setzero_si256();
                            let mut i = 0;
                            while i + 16 <= HD {
                                let a = _mm256_loadu_si256(kb.as_ptr().add(i) as *const __m256i);
                                let b = _mm256_loadu_si256(qi.as_ptr().add(i) as *const __m256i);
                                v = _mm256_add_epi32(v, _mm256_madd_epi16(a, b));
                                i += 16;
                            }
                            let mut tmp = [0i32; 8];
                            _mm256_storeu_si256(tmp.as_mut_ptr() as *mut __m256i, v);
                            for x in tmp {
                                acc += x;
                            }
                        }
                        black_box(acc as f32 * qs * scale[t]);
                    }
                }
            }
        }
        best_i16 = best_i16.min(t1.elapsed().as_secs_f64() / reps as f64);
    }

    // error: the 256 scores of one head, both ways
    let mut sf = vec![0.0f32; ctx];
    let mut si = vec![0.0f32; ctx];
    for t in 0..ctx {
        let mut row = [0.0f32; HD];
        rutrix::model::decode_f16_row(&kc[t * kv_dim..t * kv_dim + HD], &mut row);
        sf[t] = dot(&q, &row) * inv;
        let kb = &ki[t * kv_dim..t * kv_dim + HD];
        let mut acc = 0i32;
        unsafe {
            let mut v = _mm256_setzero_si256();
            let mut i = 0;
            while i + 16 <= HD {
                let a = _mm256_loadu_si256(kb.as_ptr().add(i) as *const __m256i);
                let b = _mm256_loadu_si256(qi.as_ptr().add(i) as *const __m256i);
                v = _mm256_add_epi32(v, _mm256_madd_epi16(a, b));
                i += 16;
            }
            let mut tmp = [0i32; 8];
            _mm256_storeu_si256(tmp.as_mut_ptr() as *mut __m256i, v);
            for x in tmp {
                acc += x;
            }
        }
        si[t] = acc as f32 * qs * scale[t] * inv;
    }
    let maxerr = (0..ctx).fold(0.0f32, |a, t| a.max((sf[t] - si[t]).abs()));
    let mut inv_count = 0;
    for a in 0..ctx {
        for b in a + 1..ctx {
            if (sf[a] < sf[b]) != (si[a] < si[b]) {
                inv_count += 1;
            }
        }
    }
    let argf = (0..ctx).fold(0, |best, t| if sf[t] > sf[best] { t } else { best });
    let argi = (0..ctx).fold(0, |best, t| if si[t] > si[best] { t } else { best });
    (best_i16 * 1e6, maxerr, inv_count, argf != argi)
}


/// The shipped row, called as the model calls it - one head at a time, the tree's own
/// function. This is the number that matters; the variants above are replicas that exist
/// only to remove one part at a time.
fn bench_shipped_row(ctx: usize, layers: usize, heads: usize) -> f64 {
    let kv_dim = heads * HD;
    let mut q = vec![0.0f32; kv_dim];
    fill(&mut q, 3);
    let mut kc = vec![0u16; ctx * kv_dim];
    let mut vc = vec![0u16; ctx * kv_dim];
    for i in 0..kc.len() {
        kc[i] = (i.wrapping_mul(7919) & 0x7FFF) as u16;
        vc[i] = (i.wrapping_mul(1543) & 0x7FFF) as u16;
    }
    let mut scores = vec![0.0f32; ctx];
    let mut ab = vec![0.0f32; HD];
    let inv = 1.0 / (HD as f32).sqrt();
    let reps = 60;
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers {
                for h in 0..heads {
                    rutrix::model::attn_row(&q[h * HD..h * HD + HD], &kc, &vc, h, HD, kv_dim, ctx - 1, inv, &mut scores, &mut ab);
                }
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&ab[0]);
    best
}

fn main() {
    let ghz = TARGET_GHZ;
    println!("cycles columns are ns x {ghz} GHz (the target's clock, not this box's) | avx2={} | 1 thread", gemm::avx2_available());

    // --- matvec at the shapes a decode step uses
    let (d, d_ff, vocab, layers) = (128usize, 512usize, 2233usize, 4usize);
    let shapes = [
        ("qkv", 3 * d, d, layers),
        ("o", d, d, layers),
        ("mlp_gate", d_ff, d, layers),
        ("mlp_up", d_ff, d, layers),
        ("mlp_down", d, d_ff, layers),
        ("head", vocab, d, 1),
    ];
    println!("\nmatvec       fan_out x fan_in   tree ns  tree c/MAC    ref ns  ref c/MAC   ratio");
    let (mut tt, mut tr, mut macs_total) = (0.0f64, 0.0f64, 0u64);
    for (name, n, fan_in, times) in shapes {
        let mut w = vec![0.0f32; n * fan_in];
        let mut x = vec![0.0f32; fan_in];
        let mut out = vec![0.0f32; n];
        fill(&mut w, 7);
        fill(&mut x, 11);
        let st = bench_matvec(gemm::sgemv_avx2, &w, &x, &mut out, fan_in);
        let sr = bench_matvec(sgemv_ref, &w, &x, &mut out, fan_in);
        let m = (n * fan_in) as f64;
        println!(
            "{name:<12} {n:>5} x {fan_in:<5} {:8.2}us    {:.3}    {:8.2}us    {:.3}     {:.1}x",
            st * 1e6,
            st * 1e9 * ghz / m,
            sr * 1e6,
            sr * 1e9 * ghz / m,
            st / sr
        );
        tt += st * times as f64;
        tr += sr * times as f64;
        macs_total += (n * fan_in) as u64 * times as u64;
    }
    println!(
        "one token:  tree {:.1} us ({:.2} c/MAC) | ref {:.1} us ({:.2} c/MAC) | {} MACs, {:.2} MB of weights",
        tt * 1e6,
        tt * 1e9 * ghz / macs_total as f64,
        tr * 1e6,
        tr * 1e9 * ghz / macs_total as f64,
        macs_total,
        macs_total as f64 * 4.0 / 1e6
    );

    // --- decode attention: f16 cache decoded scalar vs 8-at-a-time
    let ctx = 256usize;
    let heads = 4usize;
    let layers = 4usize;
    let ss = bench_attn(false, ctx, layers, heads);
    let sv = bench_attn(true, ctx, layers, heads);
    let conversions = ctx * 2 * layers * heads * HD;
    println!("\nattn row (ctx {ctx}, {layers} layers, {heads} heads, hd {HD}):");
    println!("  f16 decode scalar : {:8.2} us/token   {:.2} c/MAC", ss * 1e6, ss * 1e9 * ghz / (ctx * 2 * layers * heads * HD) as f64);
    println!("  f16 decode 8-wide : {:8.2} us/token   {:.2} c/MAC", sv * 1e6, sv * 1e9 * ghz / (ctx * 2 * layers * heads * HD) as f64);
    let sa = bench_attn_all(ctx, layers, heads);
    println!("  all heads one pass: {:8.2} us/token   {:.2} c/MAC", sa * 1e6, sa * 1e9 * ghz / (ctx * 2 * layers * heads * HD) as f64);
    println!("  ratio {:.2}x on {} f16 conversions per token (scalar vs 8-wide)", ss / sv, conversions);
    println!("  ratio {:.2}x (one head at a time vs all heads per layer)", ss / sa);
    let a = bench_attn_variant(0, ctx, layers, heads);
    let b = bench_attn_variant(1, ctx, layers, heads);
    let c = bench_attn_variant(2, ctx, layers, heads);
    println!("\nscore kernel variants (same decode, same data):");
    println!("  A one call per key      : {:8.2} us/token", a * 1e6);
    println!("  B inlined, same maths   : {:8.2} us/token   {:.2}x vs A  (call overhead)", b * 1e6, a / b);
    println!("  C four keys, one reduce : {:8.2} us/token   {:.2}x vs B  (instruction count)", c * 1e6, b / c);
    println!("  C vs A                  : {:.2}x", a / c);
    // what the softmax alone costs at a token's worth of calls: 4 layers x 4 heads x 256
    let mut v = vec![0.0f32; ctx];
    fill(&mut v, 5);
    let reps = 200;
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        for _ in 0..reps {
            for _ in 0..layers * heads {
                let mut w = v.clone();
                softmax(&mut w);
                black_box(&w[0]);
            }
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    println!("\nsoftmax alone: {:.2} us/token for {} exps  ({:.1} ns/exp)", best * 1e6, ctx * layers * heads, best * 1e9 / (ctx * layers * heads) as f64);
    println!("\ndecomposing one iteration (same keys, same cache, one part removed):");
    let names = [
        "0 decode + dot + reduce (the tree)",
        "1 decode only, no dot",
        "2 dot only, row decoded once",
        "3 dot, reduction removed",
        "4 dot + reduce on raw pointers",
        "5 eight keys decoded first, then eight dots",
    ];
    let mut base = 0.0;
    for v in 0..6u8 {
        let t = bench_decomposed(v, ctx, layers, heads);
        if v == 0 {
            base = t;
        }
        println!("  {:<46} {:8.2} us/token   {:.2}x vs 0", names[v as usize], t * 1e6, base / t);
    }
    let fc = bench_feature_check();
    let v0 = bench_v_pass(0, ctx, layers, heads);
    let v1 = bench_v_pass(1, ctx, layers, heads);
    let v2 = bench_v_pass(2, ctx, layers, heads);
    let rn = bench_row_structure(false, ctx, layers, heads);
    let rh = bench_row_structure(true, ctx, layers, heads);
    let calls = ctx * layers * heads * 2;
    println!("\nthe V pass and the structure of the real row:");
    println!("  V pass decode + axpy      : {:8.2} us/token", v0 * 1e6);
    println!("  V pass decode only        : {:8.2} us/token", v1 * 1e6);
    println!("  V pass axpy only          : {:8.2} us/token", v2 * 1e6);
    println!("  avx2_available()          : {:8.2} ns/call  -> {:6.2} us/token at {} calls", fc * 1e9, fc * calls as f64 * 1e6, calls);
    println!("  whole row, check per key  : {:8.2} us/token  (what the tree does)", rn * 1e6);
    println!("  whole row, check hoisted  : {:8.2} us/token   {:.2}x", rh * 1e6, rn / rh);
    let mut vc2 = vec![0u16; ctx * heads * HD];
    for i in 0..vc2.len() {
        vc2[i] = (i.wrapping_mul(1543) & 0x7FFF) as u16;
    }
    let vr = unsafe { bench_v_pass_register(ctx, layers, heads, heads * HD, &vc2) };
    println!("  V pass, accumulator in registers : {:8.2} us/token   {:.1}x vs the axpy loop", vr * 1e6, v0 / vr);
    let (i16_us, i16_err, i16_inv, i16_arg) = bench_int16_k(ctx, layers, heads);
    println!("\nint16 cache, one scale per key row (the user's variant):");
    println!("  K sweep int16            : {:8.2} us/token   (f16 with decode: {:.2})", i16_us, 25.11);
    println!("  max |score difference|   : {:e}   (scores after the 1/sqrt(hd) scale)", i16_err);
    println!("  order inversions of 256  : {} of 32640 pairs", i16_inv);
    println!("  argmax changed           : {}", i16_arg);
    let shipped = bench_shipped_row(ctx, layers, heads);
    println!("\nSHIPPED attn_row (f4ca0c5, v_pass_registers in place): {:.2} us/token", shipped * 1e6);
    println!("whole token, this box: matvec {:.1} us + attention {:.1} us = {:.1} us",
        tt * 1e6, shipped * 1e6, (tt + shipped) * 1e6);
    println!("\nwhole token, this box: matvec {:.1} us + attention {:.1} us (all heads) = {:.1} us",
        tt * 1e6, sa * 1e6, (tt + sa) * 1e6);
}
