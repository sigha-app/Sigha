//! f32 GEMM: `C[m x n] = A[m x k] * B[k x n]`, row-major and contiguous.
//!
//! Three implementations, from slowest/simplest to fastest:
//!
//! * [`sgemm_naive`] - textbook ijk loops. The anchor every other kernel is checked against.
//! * [`sgemm_blocked_scalar`] - packed + blocked, portable 6x16 scalar microkernel.
//! * [`sgemm_blocked_avx2`] - same packing, 6x16 AVX2/FMA microkernel (needs avx2+fma).
//!
//! The blocking constants, the packing routines and both microkernels are carried over
//! from the earlier `matmul_bench` experiment; what changed here is that the product is
//! general `m x k x n` (matmul_bench was square-only) and the `matrixmultiply` dependency
//! is gone, so correctness is checked against an f64 reference instead.

use std::arch::x86_64::*;

/// Rows of C handled by one microkernel tile.
pub const MR: usize = 6;
/// Columns of C handled by one microkernel tile (16 f32 = two 256-bit vectors).
pub const NR: usize = 16;
/// Rows of A packed per block (multiple of MR).
pub const MC: usize = 120;
/// Depth packed per block.
pub const KC: usize = 256;
/// Columns of B packed per block (multiple of NR).
pub const NC: usize = 512;

/// True when this CPU reports AVX2, FMA and F16C (every AVX2 CPU since Haswell has all three).
pub fn avx2_available() -> bool {
    is_x86_feature_detected!("avx2") && is_x86_feature_detected!("fma") && is_x86_feature_detected!("f16c")
}

// ---------------------------------------------------------------- threading

/// Run `f(thread_id, row0, row1, rows_of_c)` over the rows of C, split across `threads`
/// threads. The thread id lets the caller hand each worker its own scratch slice.
fn par_rows<F>(c: &mut [f32], m: usize, n: usize, threads: usize, f: F)
where
    F: Fn(usize, usize, usize, &mut [f32]) + Sync,
{
    assert_eq!(c.len(), m * n, "C must be m*n elements");
    // `n == 0` made `rows_per * n` zero and `chunks_mut(0)` panic (with >= 2 threads).
    if m == 0 || n == 0 {
        return;
    }
    let threads = threads.max(1).min(m);
    let rows_per = m.div_ceil(threads);
    if threads == 1 {
        f(0, 0, m, c);
        return;
    }
    std::thread::scope(|s| {
        for (t, chunk) in c.chunks_mut(rows_per * n).enumerate() {
            let r0 = t * rows_per;
            let r1 = (r0 + rows_per).min(m);
            let f = &f;
            s.spawn(move || f(t, r0, r1, chunk));
        }
    });
}

/// Legacy prefill: `RUTRIX_PREFILL_LEGACY=1` restores the old per-call scratch behaviour (serial zero-filled
/// allocation in the caller, fresh pages every call, serial zeroing of C) and, in the model, the
/// serial non-GEMM prefill work, so one machine can A/B the two (`cargo run --release` with and
/// without it). Read once.
pub fn prefill_legacy() -> bool {
    PREFILL_LEGACY.load(std::sync::atomic::Ordering::Relaxed)
}

/// Switch the legacy prefill behaviour on or off (the bench uses it to A/B in one process).
pub fn set_prefill_legacy(on: bool) {
    PREFILL_LEGACY.store(on, std::sync::atomic::Ordering::Relaxed);
}

static PREFILL_LEGACY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Called once at start: honours `RUTRIX_PREFILL_LEGACY=1`.
pub fn init_prefill_legacy_from_env() {
    if std::env::var("RUTRIX_PREFILL_LEGACY").map(|v| v == "1").unwrap_or(false) {
        set_prefill_legacy(true);
    }
}

thread_local! {
    static TL_PA: std::cell::RefCell<Vec<f32>> = const { std::cell::RefCell::new(Vec::new()) };
    static TL_PB: std::cell::RefCell<Vec<f32>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Scratch of `n` f32 for the packed panels. It is zero-filled: `set_len` on a fresh
/// `Vec<f32>` handed out uninitialized memory, which is UB to read (and what Clippy's
/// `uninit_vec` denies) and saved only a `KC*NC + MC*KC` memset per call (about 0.6 MB
/// per thread per matrix at the defaults).
fn panel_scratch(n: usize) -> Vec<f32> {
    vec![0.0f32; n]
}

// ---------------------------------------------------------------- naive

/// Textbook ijk product, f32 accumulation. Slow; used as the simple reference.
pub fn sgemm_naive(a: &[f32], b: &[f32], c: &mut [f32], m: usize, k: usize, n: usize, threads: usize) {
    assert_eq!(a.len(), m * k);
    assert_eq!(b.len(), k * n);
    par_rows(c, m, n, threads, |_t, r0, r1, cc| {
        for i in r0..r1 {
            for j in 0..n {
                let mut s = 0.0f32;
                for p in 0..k {
                    s += a[i * k + p] * b[p * n + j];
                }
                cc[(i - r0) * n + j] = s;
            }
        }
    });
}

/// Same product accumulated in f64 and rounded once to f32. The test oracle.
pub fn reference_f64(a: &[f32], b: &[f32], m: usize, k: usize, n: usize) -> Vec<f32> {
    assert_eq!(a.len(), m * k);
    assert_eq!(b.len(), k * n);
    let mut c = vec![0.0f32; m * n];
    for i in 0..m {
        for j in 0..n {
            let mut s = 0.0f64;
            for p in 0..k {
                s += a[i * k + p] as f64 * b[p * n + j] as f64;
            }
            c[i * n + j] = s as f32;
        }
    }
    c
}

/// max|C - R| / max|R|, the relative error used by the tests and the bench.
pub fn max_rel_err(c: &[f32], r: &[f32]) -> f64 {
    assert_eq!(c.len(), r.len());
    let mut md = 0.0f64;
    let mut mr = 0.0f64;
    for (x, y) in c.iter().zip(r) {
        md = md.max((*x as f64 - *y as f64).abs());
        mr = mr.max((*y as f64).abs());
    }
    md / mr.max(1e-30)
}

// ---------------------------------------------------------------- packing

/// Pack a MC x KC panel of A (row-major, lda = k) into MR-interleaved order.
fn pack_a(a: &[f32], lda: usize, ic: usize, mc: usize, pc: usize, kc: usize, buf: &mut [f32]) {
    let mut o = 0;
    let mut ir = 0;
    while ir < mc {
        for p in 0..kc {
            for i in 0..MR {
                buf[o] = if ir + i < mc {
                    a[(ic + ir + i) * lda + pc + p]
                } else {
                    0.0
                };
                o += 1;
            }
        }
        ir += MR;
    }
}

/// Pack a KC x NC panel of B (row-major, ldb = n) into NR-interleaved order.
fn pack_b(b: &[f32], ldb: usize, pc: usize, kc: usize, jc: usize, nc: usize, buf: &mut [f32]) {
    let mut o = 0;
    let mut jr = 0;
    while jr < nc {
        for p in 0..kc {
            let row = &b[(pc + p) * ldb..(pc + p) * ldb + ldb];
            for j in 0..NR {
                buf[o] = if jr + j < nc { row[jc + jr + j] } else { 0.0 };
                o += 1;
            }
        }
        jr += NR;
    }
}

// ---------------------------------------------------------------- microkernels

type Micro = unsafe fn(usize, *const f32, *const f32, *mut f32, usize, usize, usize);

/// Portable scalar 6x16 microkernel: accumulates `mr x nr` into C. Edge tiles write only
/// the valid part, so the padding in the packed panels never reaches the output.
unsafe fn micro_scalar(kc: usize, a: *const f32, b: *const f32, c: *mut f32, ldc: usize, mr: usize, nr: usize) {
    // flat accumulator + a copied B row: slices let the compiler vectorise the inner loop
    let mut acc = [0.0f32; MR * NR];
    let mut bv = [0.0f32; NR];
    for p in 0..kc {
        std::ptr::copy_nonoverlapping(b.add(p * NR), bv.as_mut_ptr(), NR);
        for i in 0..MR {
            let av = *a.add(p * MR + i);
            let row = &mut acc[i * NR..(i + 1) * NR];
            for j in 0..NR {
                row[j] += av * bv[j];
            }
        }
    }
    for i in 0..mr {
        for j in 0..nr {
            *c.add(i * ldc + j) += acc[i * NR + j];
        }
    }
}

/// AVX2/FMA 6x16 microkernel: 12 ymm accumulators, 2 ymm for B, one broadcast for A.
#[target_feature(enable = "avx2,fma")]
unsafe fn micro_avx2(kc: usize, a: *const f32, b: *const f32, c: *mut f32, ldc: usize, mr: usize, nr: usize) {
    let mut acc = [[_mm256_setzero_ps(); 2]; MR];
    for p in 0..kc {
        let b0 = _mm256_loadu_ps(b.add(p * NR));
        let b1 = _mm256_loadu_ps(b.add(p * NR + 8));
        for (i, acc_i) in acc.iter_mut().enumerate() {
            let av = _mm256_set1_ps(*a.add(p * MR + i));
            acc_i[0] = _mm256_fmadd_ps(av, b0, acc_i[0]);
            acc_i[1] = _mm256_fmadd_ps(av, b1, acc_i[1]);
        }
    }
    if mr == MR && nr == NR {
        for (i, acc_i) in acc.iter().enumerate() {
            let p = c.add(i * ldc);
            _mm256_storeu_ps(p, _mm256_add_ps(_mm256_loadu_ps(p), acc_i[0]));
            _mm256_storeu_ps(p.add(8), _mm256_add_ps(_mm256_loadu_ps(p.add(8)), acc_i[1]));
        }
    } else {
        let mut tmp = [0.0f32; MR * NR];
        for (i, acc_i) in acc.iter().enumerate() {
            _mm256_storeu_ps(tmp.as_mut_ptr().add(i * NR), acc_i[0]);
            _mm256_storeu_ps(tmp.as_mut_ptr().add(i * NR + 8), acc_i[1]);
        }
        for i in 0..mr {
            for j in 0..nr {
                *c.add(i * ldc + j) += tmp[i * NR + j];
            }
        }
    }
}

// ---------------------------------------------------------------- driver

/// The three sizes a GEMM is called with: rows of A, the shared dimension, columns of B.
#[derive(Clone, Copy)]
struct Dim {
    m: usize,
    k: usize,
    n: usize,
}

fn gemm_packed(micro: Micro, a: &[f32], b: &[f32], c: &mut [f32], d: Dim, threads: usize) {
    let Dim { m, k, n } = d;
    assert_eq!(a.len(), m * k);
    assert_eq!(b.len(), k * n);
    let threads = threads.max(1).min(m.max(1));
    // one allocation for all threads' A and B scratch, up front, so the allocator sees
    // two big blocks per GEMM call instead of two per thread
    let mut pa_all: Vec<f32> = panel_scratch(threads * MC * KC);
    let mut pb_all: Vec<f32> = panel_scratch(threads * KC * NC);
    let pa_ptr: usize = pa_all.as_mut_ptr() as usize;
    let pb_ptr: usize = pb_all.as_mut_ptr() as usize;
    par_rows(c, m, n, threads, |t, r0, r1, cc| {
        cc.fill(0.0);
        // SAFETY: thread t uses only its own MC*KC / KC*NC slice of the shared scratch.
        let pa = unsafe {
            std::slice::from_raw_parts_mut((pa_ptr as *mut f32).add(t * MC * KC), MC * KC)
        };
        let pb = unsafe {
            std::slice::from_raw_parts_mut((pb_ptr as *mut f32).add(t * KC * NC), KC * NC)
        };
        let cp = cc.as_mut_ptr();
        let mut jc = 0;
        while jc < n {
            let nc = NC.min(n - jc);
            let mut pc = 0;
            while pc < k {
                let kc = KC.min(k - pc);
                pack_b(b, n, pc, kc, jc, nc, pb);
                let mut ic = r0;
                while ic < r1 {
                    let mc = MC.min(r1 - ic);
                    pack_a(a, k, ic, mc, pc, kc, pa);
                    let mut jr = 0;
                    while jr < nc {
                        let nr = NR.min(nc - jr);
                        let mut ir = 0;
                        while ir < mc {
                            let mr = MR.min(mc - ir);
                            unsafe {
                                micro(
                                    kc,
                                    pa.as_ptr().add(ir * kc),
                                    pb.as_ptr().add(jr * kc),
                                    cp.add((ic + ir - r0) * n + jc + jr),
                                    n,
                                    mr,
                                    nr,
                                );
                            }
                            ir += MR;
                        }
                        jr += NR;
                    }
                    ic += MC;
                }
                pc += KC;
            }
            jc += NC;
        }
    });
}

/// Packed + blocked with the scalar 6x16 microkernel. Runs on any x86_64.
pub fn sgemm_blocked_scalar(a: &[f32], b: &[f32], c: &mut [f32], m: usize, k: usize, n: usize, threads: usize) {
    gemm_packed(micro_scalar, a, b, c, Dim { m, k, n }, threads);
}

/// Packed + blocked with the AVX2/FMA 6x16 microkernel.
///
/// Panics if the CPU does not report avx2+fma: call [`avx2_available`] first.
pub fn sgemm_blocked_avx2(a: &[f32], b: &[f32], c: &mut [f32], m: usize, k: usize, n: usize, threads: usize) {
    assert!(avx2_available(), "AVX2+FMA not available on this CPU");
    gemm_packed(micro_avx2, a, b, c, Dim { m, k, n }, threads);
}

/// `out = w^T x` for a weight matrix stored `fan_in x fan_out`, row-major.
///
/// This is the shape a single-token step needs, and the blocked gemm is the wrong tool
/// for it: with `m = 1` its packer copies the whole weight matrix into panels to
/// multiply one vector, and five of the six microkernel rows do nothing. Here the
/// weights are read once, in order, and each one meets the input element it multiplies.
pub fn sgemv_avx2(w: &[f32], x: &[f32], out: &mut [f32], fan_in: usize) {
    assert_eq!(x.len(), fan_in, "sgemv: x has the wrong length");
    assert_eq!(w.len(), fan_in * out.len(), "sgemv: w has the wrong shape");
    if avx2_available() {
        unsafe { sgemv_inner(w, x, out, fan_in) }
    } else {
        let n = out.len();
        out.fill(0.0);
        for i in 0..fan_in {
            let xi = x[i];
            for j in 0..n {
                out[j] += xi * w[i * n + j];
            }
        }
    }
}

#[target_feature(enable = "avx2,fma")]
unsafe fn sgemv_inner(w: &[f32], x: &[f32], out: &mut [f32], fan_in: usize) {
    let n = out.len();
    let op = out.as_mut_ptr();
    for o in out.iter_mut() {
        *o = 0.0;
    }
    for i in 0..fan_in {
        let xi = _mm256_set1_ps(*x.get_unchecked(i));
        let row = w.as_ptr().add(i * n);
        let mut j = 0;
        while j + 16 <= n {
            let a = _mm256_loadu_ps(op.add(j));
            let b = _mm256_loadu_ps(op.add(j + 8));
            _mm256_storeu_ps(op.add(j), _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(j)), a));
            _mm256_storeu_ps(op.add(j + 8), _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(j + 8)), b));
            j += 16;
        }
        while j + 8 <= n {
            let a = _mm256_loadu_ps(op.add(j));
            _mm256_storeu_ps(op.add(j), _mm256_fmadd_ps(xi, _mm256_loadu_ps(row.add(j)), a));
            j += 8;
        }
        while j < n {
            *op.add(j) += *x.get_unchecked(i) * *row.add(j);
            j += 1;
        }
    }
}

/// Square helper: `C = A * B` with all three n x n.
pub fn sgemm_square_avx2(a: &[f32], b: &[f32], c: &mut [f32], n: usize, threads: usize) {
    sgemm_blocked_avx2(a, b, c, n, n, n, threads);
}

// ---------------------------------------------------------------- packed-B driver
//
// The prefill GEMM multiplies activations by a *quantized* weight matrix, so B is not a
// slice of f32: it is decoded from packed Q4/Q8 blocks. `gemm_packed_bq` is the same
// packed + blocked driver as above, except the B panel is produced on demand by a
// callback and the threading is over the *columns* of C, not the rows.
//
// Why the change: with the weight matrix as B, m (prompt tokens) is small and n (weight
// rows) is huge. Splitting over m duplicated the whole B packing in every thread and left
// the dequantize single threaded, which is exactly what capped prefill scaling at ~1.3x
// on 4 threads. Splitting over n gives every thread a disjoint slice of weight rows: the
// decode+pack work divides evenly and nothing is duplicated except packing A (m x k, a
// few hundred KB).

/// Pack callback for [`gemm_packed_bq`]: fill `buf` (length KC*NC) with the panel
/// `B[pc..pc+kc, jc..jc+nc]` in NR-interleaved order (for each 16-column tile, k-major
/// then column), zero-filled outside the valid range.
pub type PackB<'a> = &'a (dyn Fn(usize, usize, usize, usize, &mut [f32]) + Sync);

/// One packed multiply: which microkernel, the two matrices, the shape, the thread count, how
/// a block of `b` is produced, and the pool to run it on. Named together so a call says which
/// number is which instead of counting positions.
struct Job<'a> {
    micro: Micro,
    a: &'a [f32],
    c: &'a mut [f32],
    m: usize,
    k: usize,
    n: usize,
    threads: usize,
    pack_b: PackB<'a>,
    pool: Option<&'a crate::pool::Pool>,
}

fn gemm_packed_bq(job: Job<'_>) {
    let Job { micro, a, c, m, k, n, threads, pack_b, pool } = job;
    assert_eq!(a.len(), m * k);
    assert_eq!(c.len(), m * n);
    if m == 0 || n == 0 {
        return;
    }
    let threads = threads.max(1).min(n.div_ceil(NR));
    let cols_per = n.div_ceil(threads);
    let c_addr = c.as_mut_ptr() as usize;
    // A panels are the *activations*: m x k, small next to the weights, but the pre-fix
    // loop packed them once per column block (`jc`) as well as once per `pc`/`ic` pair, so
    // with a wide output (the output projection has ~300 column blocks) the same panels
    // were repacked hundreds of times. Packing them once up front costs one buffer of
    // `n_ic * n_pc * MC * KC` floats per thread; when that buffer would be large (wide k,
    // long prompts) the old per-block packing is kept instead, because a big allocation
    // plus its first-touch cost is worse than the repacking it saves.
    const A_HOIST_FLOATS: usize = 512 * 1024; // 2 MB per thread
    let n_ic = m.div_ceil(MC);
    let n_pc = k.div_ceil(KC);
    let hoist = n_ic * n_pc * MC * KC <= A_HOIST_FLOATS;
    let pa_stride = if hoist { n_ic * n_pc * MC * KC } else { MC * KC };
    // one allocation for all threads' A and B scratch, up front: no zero fill (the pack
    // callbacks write every element the microkernel reads before it runs)
    // Scratch is per thread and kept between calls (thread-local, grown on demand): the old
    // code zero-filled `threads * (pa_stride + KC*NC)` floats (up to ~10 MB) in the caller,
    // serially, for every one of the ~170 GEMMs of a prefill, and the fresh pages faulted in
    // again each time. That serial cost grew with the thread count. Every element the
    // microkernel reads is written by the pack calls first, so stale contents are never read.
    let legacy = prefill_legacy();
    if legacy {
        // what the old driver did, serially in the caller, every call
        let mut v = panel_scratch(threads * pa_stride + threads * KC * NC);
        v[0] = 1.0;
        std::hint::black_box(&v);
        c.fill(0.0);
    }
    let run = |_t: usize, j0: usize, j1: usize| {
        if legacy {
            TL_PA.with(|c| c.borrow_mut().clear());
            TL_PB.with(|c| c.borrow_mut().clear());
        }
        let mut pa_vec = TL_PA.with(|c| std::mem::take(&mut *c.borrow_mut()));
        let mut pb_vec = TL_PB.with(|c| std::mem::take(&mut *c.borrow_mut()));
        if pa_vec.len() < pa_stride {
            pa_vec = panel_scratch(pa_stride);
        }
        if pb_vec.len() < KC * NC {
            pb_vec = panel_scratch(KC * NC);
        }
        let pa = pa_vec.as_mut_ptr();
        let pb = &mut pb_vec[..KC * NC];
        let cp = c_addr as *mut f32;
        // zero this thread's own columns of C (it used to be one serial `c.fill(0.0)`)
        for r in 0..m {
            // SAFETY: columns [j0, j1) of C belong to this thread alone.
            unsafe { std::ptr::write_bytes(cp.add(r * n + j0), 0, j1 - j0) };
        }
        if hoist {
            for ii in 0..n_ic {
                let ic = ii * MC;
                let mc = MC.min(m - ic);
                for pi in 0..n_pc {
                    let pc = pi * KC;
                    let kc = KC.min(k - pc);
                    // SAFETY: this thread owns pa[0..pa_stride], and the offset is in range.
                    let panel = unsafe { std::slice::from_raw_parts_mut(pa.add((ii * n_pc + pi) * MC * KC), MC * KC) };
                    pack_a(a, k, ic, mc, pc, kc, panel);
                }
            }
        }
        let mut jc = j0;
        while jc < j1 {
            let nc = NC.min(j1 - jc);
            let mut pc = 0;
            while pc < k {
                let kc = KC.min(k - pc);
                pack_b(pc, kc, jc, nc, pb);
                let mut ic = 0;
                let mut ii = 0;
                while ic < m {
                    let mc = MC.min(m - ic);
                    let pa_block = if hoist {
                        // SAFETY: packed above, in this thread's own slice.
                        unsafe { pa.add((ii * n_pc + pc / KC) * MC * KC) }
                    } else {
                        // SAFETY: single MC*KC panel in this thread's own slice.
                        let panel = unsafe { std::slice::from_raw_parts_mut(pa, MC * KC) };
                        pack_a(a, k, ic, mc, pc, kc, panel);
                        pa
                    };
                    let mut jr = 0;
                    while jr < nc {
                        let nr = NR.min(nc - jr);
                        let mut ir = 0;
                        while ir < mc {
                            let mr = MR.min(mc - ir);
                            // SAFETY: threads own disjoint column slices [j0, j1) of C, so
                            // this thread alone writes columns jc..jc+nc.
                            unsafe {
                                micro(
                                    kc,
                                    pa_block.add(ir * kc),
                                    pb.as_ptr().add(jr * kc),
                                    cp.add((ic + ir) * n + jc + jr),
                                    n,
                                    mr,
                                    nr,
                                );
                            }
                            ir += MR;
                        }
                        jr += NR;
                    }
                    ic += MC;
                    ii += 1;
                }
                pc += KC;
            }
            jc += NC;
        }
        if !legacy {
            TL_PA.with(|c| *c.borrow_mut() = pa_vec);
            TL_PB.with(|c| *c.borrow_mut() = pb_vec);
        }
    };
    if threads == 1 {
        run(0, 0, n);
        return;
    }
    // With a persistent pool the workers are already running and the caller is
    // participant 0, so there is no thread spawn per GEMM and no idle caller.
    if let Some(pool) = pool {
        if pool.threads() >= threads {
            pool.run(&|t: usize| {
                if t < threads {
                    let j0 = t * cols_per;
                    let j1 = (j0 + cols_per).min(n);
                    if j0 < j1 {
                        run(t, j0, j1);
                    }
                }
            });
            return;
        }
    }
    std::thread::scope(|s| {
        for t in 0..threads {
            let j0 = t * cols_per;
            let j1 = (j0 + cols_per).min(n);
            if j0 < j1 {
                let run = &run;
                s.spawn(move || run(t, j0, j1));
            }
        }
    });
}

/// `C[m x n] = A[m x k] * B[k x n]`, scalar microkernel, B packed on demand by `pack_b`.
/// Threads split the columns of C. C is zeroed first.
pub fn sgemm_packed_bq_scalar(a: &[f32], c: &mut [f32], m: usize, k: usize, n: usize, threads: usize, pack_b: PackB) {
    gemm_packed_bq(Job { micro: micro_scalar, a, c, m, k, n, threads, pack_b, pool: None });
}

/// Same as [`sgemm_packed_bq_scalar`] with the AVX2/FMA microkernel.
///
/// Panics if the CPU does not report avx2+fma: call [`avx2_available`] first.
pub fn sgemm_packed_bq_avx2(a: &[f32], c: &mut [f32], m: usize, k: usize, n: usize, threads: usize, pack_b: PackB) {
    assert!(avx2_available(), "AVX2+FMA not available on this CPU");
    gemm_packed_bq(Job { micro: micro_avx2, a, c, m, k, n, threads, pack_b, pool: None });
}

/// Square helper: `C = A * B` with all three n x n, scalar microkernel.
pub fn sgemm_square_scalar(a: &[f32], b: &[f32], c: &mut [f32], n: usize, threads: usize) {
    sgemm_blocked_scalar(a, b, c, n, n, n, threads);
}

/// [`sgemm_packed_bq_avx2`] on a persistent [`crate::pool::Pool`] (no thread spawn per call).
pub fn sgemm_packed_bq_avx2_pool(a: &[f32], c: &mut [f32], m: usize, k: usize, n: usize, pool: &crate::pool::Pool, pack_b: PackB) {
    assert!(avx2_available(), "AVX2+FMA not available on this CPU");
    gemm_packed_bq(Job { micro: micro_avx2, a, c, m, k, n, threads: pool.threads(), pack_b, pool: Some(pool) });
}
