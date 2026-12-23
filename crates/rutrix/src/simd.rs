//! The AVX2 kernels, in one place.
//!
//! Nothing outside this module writes `unsafe` for SIMD. Every function here takes slices,
//! checks the CPU and the lengths itself, and answers with the number the scalar loop makes:
//! integer addition is associative, and each kernel widens to `i64` before a partial sum can
//! leave the range its inputs allow. The `// SAFETY:` line over a block is the condition that
//! keeps it sound - the length the loop tests, the alignment `loadu`/`storeu` do not require,
//! and the feature the caller checked - so a reader can check one small function instead of a
//! forward pass.
//!
//! The kernels are private to the crate: they are the arithmetic, not the interface.

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

/// Whether the CPU reports what the kernels below need.
fn avx2() -> bool {
    crate::gemm::avx2_available()
}

/// The integer dot of two activation rows, sixteen lanes at a time on AVX2.
///
/// Same products, same sum, widened to 64 bits before any of it is added, so the score a head
/// reads is the number the scalar loop produced.
pub(crate) fn dot_i16(a: &[i16], b: &[i16]) -> i64 {
    debug_assert_eq!(a.len(), b.len(), "the two rows are the same width");
    #[cfg(target_arch = "x86_64")]
    if avx2() && a.len() >= 16 {
        // SAFETY: `avx2()` is the runtime feature test the kernel needs, and the length test
        // keeps every 16-lane read inside both slices.
        return unsafe { dot_i16_avx2(a, b) };
    }
    a.iter().zip(b).map(|(&x, &y)| x as i64 * y as i64).sum()
}

/// Sixteen weight/activation pairs per step, as eight 32-bit pair sums widened into four
/// 64-bit lanes.
///
/// The products are the same integers the scalar loop makes and integer addition is
/// associative, so this is the same number, not a nearby one: `madd_epi16` sums two products
/// into an i32 (at most `2 * 128 * 32767`, well inside it) and each of those is widened to
/// i64 before it is added, so nothing accumulates in 32 bits.
pub(crate) fn dot_i8_i16(w: &[i8], x: &[i16]) -> i64 {
    debug_assert!(x.len() >= w.len(), "the activation covers the row");
    #[cfg(target_arch = "x86_64")]
    if avx2() && w.len() >= 16 {
        // SAFETY: `avx2()` is the runtime feature test the kernel needs, and the length test
        // keeps every 16-lane read inside both slices.
        return unsafe { dot_i8_i16_avx2(w, x) };
    }
    w.iter().zip(x).map(|(&q, &xv)| q as i64 * xv as i64).sum()
}

/// Every row of a layer against the same activation, into `out`.
///
/// The kernel and the CPU check are chosen once for the layer and not once per row: a row of
/// this layer is the hot loop of the forward, and a feature test inside it is a branch the
/// loop pays for sixty-five thousand times. `use_i32` is the caller's bound
/// (`lm_int::i32_lanes_hold`), and it only picks which kernel is entered.
pub(crate) fn row_dots(w: &[i8], cols: usize, x: &[i16], out: &mut [i64], use_i32: bool) {
    assert!(x.len() >= cols, "the activation covers the row");
    assert_eq!(w.len(), out.len() * cols, "the weights are `rows` rows of `cols`");
    #[cfg(target_arch = "x86_64")]
    if avx2() && cols >= 16 {
        for (r, o) in out.iter_mut().enumerate() {
            let row = &w[r * cols..(r + 1) * cols];
            // SAFETY: `avx2()` was checked once above, `cols >= 16` keeps every 16-lane read
            // inside the row and the activation, and `i32` lanes are exact under the bound
            // the caller states in `use_i32`.
            *o = unsafe {
                if use_i32 { dot_i8_i16_i32_avx2(row, x) } else { dot_i8_i16_avx2(row, x) }
            };
        }
        return;
    }
    for (r, o) in out.iter_mut().enumerate() {
        *o = w[r * cols..(r + 1) * cols].iter().zip(x).map(|(&q, &xv)| q as i64 * xv as i64).sum();
    }
}

/// The smallest and largest of `values`, four at a time on AVX2.
///
/// AVX2 carries no 64-bit integer min/max, so one step is a compare and a blend: the mask says
/// which of the two is larger and the blend keeps the other. The numbers are the same two a
/// scalar loop over the same values leaves; only the number of instructions changes.
pub(crate) fn min_max_i64(values: &[i64]) -> (i64, i64) {
    if values.is_empty() {
        return (i64::MAX, i64::MIN);
    }
    #[cfg(target_arch = "x86_64")]
    if avx2() && values.len() >= 4 {
        // SAFETY: `avx2()` is the runtime feature test the kernel needs, and the length test
        // keeps every four-lane read inside the slice.
        return unsafe { min_max_avx2(values) };
    }
    values.iter().fold((i64::MAX, i64::MIN), |(lo, hi), &v| (lo.min(v), hi.max(v)))
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dot_i16_avx2(a: &[i16], b: &[i16]) -> i64 {
    let n = a.len();
    let mut acc = _mm256_setzero_si256();
    let mut i = 0usize;
    while i + 16 <= n {
        // SAFETY: `i + 16 <= n` keeps both reads inside their slices.
        let x16 = unsafe { _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i) };
        let y16 = unsafe { _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i) };
        let p32 = _mm256_madd_epi16(x16, y16);
        let lo = _mm256_cvtepi32_epi64(_mm256_castsi256_si128(p32));
        let hi = _mm256_cvtepi32_epi64(_mm256_extracti128_si256(p32, 1));
        acc = _mm256_add_epi64(acc, _mm256_add_epi64(lo, hi));
        i += 16;
    }
    let mut lanes = [0i64; 4];
    // SAFETY: four i64 lanes fit the array exactly.
    unsafe { _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, acc) };
    let mut total = lanes.iter().sum::<i64>();
    while i < n {
        total += a[i] as i64 * b[i] as i64;
        i += 1;
    }
    total
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dot_i8_i16_avx2(w: &[i8], x: &[i16]) -> i64 {
    let n = w.len();
    let mut acc = _mm256_setzero_si256();
    let mut i = 0usize;
    while i + 16 <= n {
        // SAFETY: the loop condition keeps both reads inside their slices, and the caller is
        // on a CPU that reported avx2.
        let w8 = unsafe { _mm_loadu_si128(w.as_ptr().add(i) as *const __m128i) };
        let w16 = _mm256_cvtepi8_epi16(w8);
        let x16 = unsafe { _mm256_loadu_si256(x.as_ptr().add(i) as *const __m256i) };
        let p32 = _mm256_madd_epi16(w16, x16);
        let lo = _mm256_cvtepi32_epi64(_mm256_castsi256_si128(p32));
        let hi = _mm256_cvtepi32_epi64(_mm256_extracti128_si256(p32, 1));
        acc = _mm256_add_epi64(acc, _mm256_add_epi64(lo, hi));
        i += 16;
    }
    let mut lanes = [0i64; 4];
    // SAFETY: four i64 lanes fit the array exactly.
    unsafe { _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, acc) };
    let mut total = lanes.iter().sum::<i64>();
    while i < n {
        total += w[i] as i64 * x[i] as i64;
        i += 1;
    }
    total
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dot_i8_i16_i32_avx2(w: &[i8], x: &[i16]) -> i64 {
    let n = w.len();
    let mut acc = _mm256_setzero_si256();
    let mut i = 0usize;
    while i + 16 <= n {
        // SAFETY: the loop condition keeps both reads inside their slices, and the caller is
        // on a CPU that reported avx2.
        let w8 = unsafe { _mm_loadu_si128(w.as_ptr().add(i) as *const __m128i) };
        let w16 = _mm256_cvtepi8_epi16(w8);
        let x16 = unsafe { _mm256_loadu_si256(x.as_ptr().add(i) as *const __m256i) };
        acc = _mm256_add_epi32(acc, _mm256_madd_epi16(w16, x16));
        i += 16;
    }
    let mut lanes = [0i32; 8];
    // SAFETY: eight i32 lanes fit the array exactly.
    unsafe { _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, acc) };
    let mut total: i64 = lanes.iter().map(|&v| v as i64).sum();
    while i < n {
        total += w[i] as i64 * x[i] as i64;
        i += 1;
    }
    total
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn min_max_avx2(values: &[i64]) -> (i64, i64) {
    let n = values.len();
    let mut lo = _mm256_set1_epi64x(i64::MAX);
    let mut hi = _mm256_set1_epi64x(i64::MIN);
    let mut i = 0usize;
    while i + 4 <= n {
        // SAFETY: `i + 4 <= n` keeps the load inside the slice.
        let v = unsafe { _mm256_loadu_si256(values.as_ptr().add(i) as *const __m256i) };
        let below = _mm256_cmpgt_epi64(lo, v);
        lo = _mm256_blendv_epi8(lo, v, below);
        let above = _mm256_cmpgt_epi64(v, hi);
        hi = _mm256_blendv_epi8(hi, v, above);
        i += 4;
    }
    let mut l = [0i64; 4];
    let mut h = [0i64; 4];
    // SAFETY: four i64 lanes fit each array exactly.
    unsafe {
        _mm256_storeu_si256(l.as_mut_ptr() as *mut __m256i, lo);
        _mm256_storeu_si256(h.as_mut_ptr() as *mut __m256i, hi);
    }
    let mut rlo = l[0].min(l[1]).min(l[2]).min(l[3]);
    let mut rhi = h[0].max(h[1]).max(h[2]).max(h[3]);
    while i < n {
        rlo = rlo.min(values[i]);
        rhi = rhi.max(values[i]);
        i += 1;
    }
    (rlo, rhi)
}
