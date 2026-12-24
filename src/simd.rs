//! The dot product in the width a portable build spends sixteen lanes of.
//!
//! Two paths and one answer. The scalar path is `i16` lanes into an `i32`, written so a
//! portable build can widen it: `pmaddwd` is what the default target produces. The AVX2
//! path is the same product in one instruction of sixteen lanes, taken only when the
//! processor says it has AVX2 at run time - the binary is built for the portable target and
//! stays portable.
//!
//! # Why the accumulator cannot leave `i32`
//!
//! The bound rests on the **weight**, not on the activation. A lane of `a` is a weight and
//! is at most [`crate::model::QMAX`] = 127 in magnitude; a lane of `b` is an activation and
//! is an `i16`, so at most 32767 whatever the pass reaches. A term is then at most
//! `127 * 32767 = 4_161_409`, and a row is at most `64` wide - the widest a block has - so
//! a sum is at most `266_330_176`, a factor of eight under `i32::MAX`.
//!
//! Both paths add with `wrapping_add`, so a lane that left `i32` would be a wrong number
//! that looks right and not a refusal. What keeps it inside is the weight bound, and it is
//! a precondition of this module: **every lane of `a` is at most `QMAX` in magnitude.**
//! [`dot_i16`] asserts it in a debug build; the weights themselves are built inside `QMAX`
//! by construction (`model::Weights`), which is where the promise is kept.
//!
//! The widest activation a pass is measured at today, 15844, gives `128_780_032` - a factor
//! of sixteen under `i32::MAX` - and that is the number the test at the bottom pins. It is
//! not what makes the arithmetic safe; the `i16` type and `QMAX` are.

//! # The readout is not this product
//!
//! A readout against 256 addresses over 512 values is the shape that looks like a fit and is
//! not one. At that width the bound above reads `127 * 32767 * 512 = 2_130_641_408` against
//! `i32::MAX = 2_147_483_647`: a margin of **0.8%**, not eight times. And the state a
//! readout holds reaches `3.6e4`, past `i16::MAX` - the lanes do not fit the type, so no cap
//! on the activation rescues it, and shrinking `QMAX` to 63 to make them fit was measured to
//! cost the model its discrimination. The blocker is the state's range, which is a training
//! question and not a code one.
//!
//! Measured, on this tree's own numbers (256 addresses x 512 values, cycles per address):
//! scalar 354-361, this file's `vpmaddwd` 41-44, and bit-slice 6_657-6_698. The product here
//! is 8.4x the scalar one and still not the one a readout can use.
//! `examples/readout_bench.rs` is that measurement.

/// Whether this processor has AVX2, asked once and kept.
///
/// `is_x86_feature_detected!` caches the `cpuid` answer itself, but it still reads that
/// cache and branches on every call, and this is the innermost function of a row. One
/// `OnceLock` moves both out of the call.
#[cfg(target_arch = "x86_64")]
fn avx2() -> bool {
    static HAS_AVX2: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *HAS_AVX2.get_or_init(|| std::is_x86_feature_detected!("avx2"))
}

/// The dot product of two slices of `i16` lanes, accumulated into `i32`.
///
/// The shorter of the two lengths is what is read: a lane with no partner is not a term.
///
/// # The precondition
///
/// **Every lane of `a` is a weight, at most [`crate::model::QMAX`] in magnitude.** That is
/// what keeps the `i32` accumulator inside its type when a lane of `b` is any `i16` at all;
/// a weight past it wraps silently instead of refusing, which is why the bound is stated
/// here and asserted in a debug build rather than left to the reader.
#[inline]
pub fn dot_i16(a: &[i16], b: &[i16]) -> i32 {
    debug_assert!(
        a.iter().all(|w| i64::from(*w).abs() <= crate::model::QMAX),
        "a weight is at most QMAX in magnitude, or the i32 accumulator wraps"
    );
    #[cfg(target_arch = "x86_64")]
    {
        if avx2() {
            // SAFETY: `avx2()` reported the feature at run time, and the function reads no
            // lane past `min(a.len(), b.len())`.
            return unsafe { dot_avx2(a, b) };
        }
    }
    dot_scalar(a, b)
}

/// The portable path: sixteen lanes multiplied and added into `i32`, eight at a time. The
/// guard for [`dot_i16`] on a processor without AVX2, and the answer the AVX2 path is tested
/// against - it stays because without it the fast path has nothing to fall back to.
#[inline]
pub fn dot_scalar(a: &[i16], b: &[i16]) -> i32 {
    let n = a.len().min(b.len());
    let mut acc = [0i32; 8];
    let mut i = 0;
    while i + 16 <= n {
        for (k, lane) in acc.iter_mut().enumerate() {
            let at = i + 2 * k;
            *lane += i32::from(a[at]) * i32::from(b[at]) + i32::from(a[at + 1]) * i32::from(b[at + 1]);
        }
        i += 16;
    }
    let mut sum = 0i32;
    for lane in acc {
        sum = sum.wrapping_add(lane);
    }
    while i < n {
        sum = sum.wrapping_add(i32::from(a[i]) * i32::from(b[i]));
        i += 1;
    }
    sum
}

/// The AVX2 path: sixteen lanes in one `vpmaddwd`.
///
/// # Safety
///
/// The caller must have established that the processor has AVX2. Both slices are read with
/// unaligned loads, sixteen `i16` at a time, and no lane past `min(a.len(), b.len())` is
/// touched; the accumulator is stored into an array of eight `i32`, which is one vector.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dot_avx2(a: &[i16], b: &[i16]) -> i32 {
    use std::arch::x86_64::{
        _mm256_add_epi32, _mm256_loadu_si256, _mm256_madd_epi16, _mm256_setzero_si256,
        _mm256_storeu_si256, __m256i,
    };
    let n = a.len().min(b.len());
    let mut acc = _mm256_setzero_si256();
    let mut i = 0;
    while i + 16 <= n {
        // SAFETY: `i + 16 <= n`, and `n` is the shorter length, so both loads read sixteen
        // `i16` inside their own slice; `loadu` needs no alignment.
        let va = unsafe { _mm256_loadu_si256(a.as_ptr().add(i).cast::<__m256i>()) };
        // SAFETY: the same bound, on the same length.
        let vb = unsafe { _mm256_loadu_si256(b.as_ptr().add(i).cast::<__m256i>()) };
        acc = _mm256_add_epi32(acc, _mm256_madd_epi16(va, vb));
        i += 16;
    }
    let mut lanes = [0i32; 8];
    // SAFETY: `lanes` is eight `i32`, which is exactly one `__m256i`.
    unsafe { _mm256_storeu_si256(lanes.as_mut_ptr().cast::<__m256i>(), acc) };
    let mut sum = 0i32;
    for lane in lanes {
        sum = sum.wrapping_add(lane);
    }
    while i < n {
        sum = sum.wrapping_add(i32::from(a[i]) * i32::from(b[i]));
        i += 1;
    }
    sum
}

/// The dot of an `i16` weight row against an `i32` stream: the one product whose stream is
/// past `i16` and still inside `i32`.
///
/// # The precondition
///
/// The accumulator is `i32` and the sums wrap in it, so every lane of `b` must be at most
/// `i32::MAX / (QMAX * len)` in magnitude - 264,207 over a sixty-four wide row. That is what
/// `model::lanes_wide` checks before it builds the stream; a lane past it is refused there
/// and the checked product takes over, so this path is exact and not a bet.
#[inline]
pub fn dot_i32(a: &[i16], b: &[i32]) -> i32 {
    #[cfg(target_arch = "x86_64")]
    {
        if avx2() {
            // SAFETY: `avx2()` reported the feature at run time, and the function reads no
            // lane past `min(a.len(), b.len())`.
            return unsafe { dot_i32_avx2(a, b) };
        }
    }
    dot_i32_scalar(a, b)
}

/// The portable path: one lane at a time, widened to `i32`. The guard for [`dot_i32`], for
/// the same reason.
#[inline]
pub fn dot_i32_scalar(a: &[i16], b: &[i32]) -> i32 {
    let mut sum = 0i32;
    for (weight, lane) in a.iter().zip(b) {
        sum = sum.wrapping_add(i32::from(*weight).wrapping_mul(*lane));
    }
    sum
}

/// The AVX2 path: eight lanes in one `vpmulld`, widened from `i16` in one instruction.
///
/// # Safety
///
/// The caller must have established that the processor has AVX2. Both slices are read with
/// unaligned loads, eight lanes at a time, and no lane past `min(a.len(), b.len())` is
/// touched; the accumulator is stored into an array of eight `i32`, which is one vector.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dot_i32_avx2(a: &[i16], b: &[i32]) -> i32 {
    use std::arch::x86_64::{
        __m128i, __m256i, _mm_loadu_si128, _mm256_add_epi32, _mm256_cvtepi16_epi32,
        _mm256_loadu_si256, _mm256_mullo_epi32, _mm256_setzero_si256, _mm256_storeu_si256,
    };
    let n = a.len().min(b.len());
    let mut acc = _mm256_setzero_si256();
    let mut i = 0;
    while i + 8 <= n {
        // SAFETY: `i + 8 <= n`, and `n` is the shorter length, so both loads read eight lanes
        // inside their own slice; `loadu` needs no alignment.
        let va = unsafe { _mm_loadu_si128(a.as_ptr().add(i).cast::<__m128i>()) };
        // SAFETY: the same bound, on the same length.
        let vb = unsafe { _mm256_loadu_si256(b.as_ptr().add(i).cast::<__m256i>()) };
        acc = _mm256_add_epi32(acc, _mm256_mullo_epi32(_mm256_cvtepi16_epi32(va), vb));
        i += 8;
    }
    let mut lanes = [0i32; 8];
    // SAFETY: `lanes` is eight `i32`, which is exactly one `__m256i`.
    unsafe { _mm256_storeu_si256(lanes.as_mut_ptr().cast::<__m256i>(), acc) };
    let mut sum = 0i32;
    for lane in lanes {
        sum = sum.wrapping_add(lane);
    }
    while i < n {
        sum = sum.wrapping_add(i32::from(a[i]).wrapping_mul(b[i]));
        i += 1;
    }
    sum
}

/// A matrix of sixteen-lane rows against one sixteen-lane stream, four rows at a time.
///
/// `wu` is the shape this exists for: sixty-four rows of sixteen lanes, a thousand and
/// twenty-four products a position. The row-at-a-time product pays one horizontal sum a row -
/// eight `i32` lanes reduced to one - and that reduction is most of the cost of a row that is
/// one `vpmaddwd` wide. Four rows at a time makes four `vpmaddwd`s share one reduction: two
/// `vphaddd` pairs give the four sums' halves and one permutation adds the halves together.
///
/// Measured on the pass's own shape - sixty-four rows, sixteen lanes, the model's own `wu`
/// and a stream of the magnitude `wu` reads - cycles a position: the row-at-a-time product
/// 814, this one 185.
///
/// The product is the same product. `vpmaddwd` is the pair-wise multiply-add [`dot_i16`]
/// spends and the sums are the same sums, so `the_four_row_product_is_the_row_product`
/// compares the two row by row rather than trusting the shapes to match.
///
/// `e` is the exponent of a row - the shift [`crate::model::QMat`] scales a row by - and the
/// answer is `(row . x) >> e[row]` in `i64`. `None` when a slice is shorter than the rows it
/// would answer.
pub fn matvec16_i16(q: &[i16], rows: usize, x: &[i16], e: &[u32], out: &mut [i64]) -> Option<()> {
    if q.len() < rows.checked_mul(16)? || x.len() < 16 || e.len() < rows || out.len() < rows {
        return None;
    }
    #[cfg(target_arch = "x86_64")]
    {
        if avx2() {
            // SAFETY: `avx2()` reported the feature at run time, and the lengths are checked
            // above, so every row read is inside `q` and every shift inside `e`.
            unsafe { matvec16_avx2(q, rows, x, e, out) };
            return Some(());
        }
    }
    // The portable path: the row-at-a-time product, and the guard for the intrinsics.
    for (r, cell) in out.iter_mut().enumerate().take(rows) {
        let base = r.checked_mul(16)?;
        let row = q.get(base..base.checked_add(16)?)?;
        *cell = i64::from(dot_i16(row, x).checked_shr(*e.get(r)?)?);
    }
    Some(())
}

/// The AVX2 path of [`matvec16_i16`]: four rows a reduction.
///
/// # Safety
///
/// The caller must have established that the processor has AVX2, that `q` holds `rows * 16`
/// lanes, that `x` holds sixteen, and that `e` and `out` hold `rows` entries. Every load is
/// unaligned and reads one row inside `q`; the store is eight `i32` into a local array.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn matvec16_avx2(q: &[i16], rows: usize, x: &[i16], e: &[u32], out: &mut [i64]) {
    use std::arch::x86_64::{
        __m256i, _mm256_add_epi32, _mm256_hadd_epi32, _mm256_loadu_si256, _mm256_madd_epi16,
        _mm256_permute4x64_epi64, _mm256_storeu_si256,
    };
    debug_assert!(
        q.iter()
            .take(rows.saturating_mul(16))
            .all(|w| i64::from(*w).abs() <= crate::model::QMAX),
        "a weight is at most QMAX in magnitude, or the i32 accumulator wraps"
    );
    // SAFETY: the caller checked the lengths; `r + 4 <= rows` bounds every row read, and the
    // stream is read once into one vector.
    unsafe {
        let xv = _mm256_loadu_si256(x.as_ptr().cast::<__m256i>());
        let mut sums = [0i32; 8];
        let mut r = 0;
        while r + 4 <= rows {
            let a0 = _mm256_madd_epi16(
                _mm256_loadu_si256(q.as_ptr().add(r * 16).cast::<__m256i>()),
                xv,
            );
            let a1 = _mm256_madd_epi16(
                _mm256_loadu_si256(q.as_ptr().add((r + 1) * 16).cast::<__m256i>()),
                xv,
            );
            let a2 = _mm256_madd_epi16(
                _mm256_loadu_si256(q.as_ptr().add((r + 2) * 16).cast::<__m256i>()),
                xv,
            );
            let a3 = _mm256_madd_epi16(
                _mm256_loadu_si256(q.as_ptr().add((r + 3) * 16).cast::<__m256i>()),
                xv,
            );
            let h01 = _mm256_hadd_epi32(a0, a1);
            let h23 = _mm256_hadd_epi32(a2, a3);
            // [row r's low half, r + 1's, r + 2's, r + 3's | the four high halves], and the
            // permutation adds each row's two halves together in the low four lanes.
            let h = _mm256_hadd_epi32(h01, h23);
            let t = _mm256_add_epi32(h, _mm256_permute4x64_epi64(h, 0x4E));
            _mm256_storeu_si256(sums.as_mut_ptr().cast::<__m256i>(), t);
            out[r] = i64::from(sums[0]).checked_shr(*e.get_unchecked(r)).unwrap_or(0);
            out[r + 1] = i64::from(sums[1]).checked_shr(*e.get_unchecked(r + 1)).unwrap_or(0);
            out[r + 2] = i64::from(sums[2]).checked_shr(*e.get_unchecked(r + 2)).unwrap_or(0);
            out[r + 3] = i64::from(sums[3]).checked_shr(*e.get_unchecked(r + 3)).unwrap_or(0);
            r += 4;
        }
        while r < rows {
            let acc = _mm256_madd_epi16(
                _mm256_loadu_si256(q.as_ptr().add(r * 16).cast::<__m256i>()),
                xv,
            );
            _mm256_storeu_si256(sums.as_mut_ptr().cast::<__m256i>(), acc);
            let mut sum = 0i32;
            for lane in sums {
                sum = sum.wrapping_add(lane);
            }
            out[r] = i64::from(sum).checked_shr(*e.get_unchecked(r)).unwrap_or(0);
            r += 1;
        }
    }
}

/// A matrix of sixty-four-lane rows against one sixty-four-lane stream, four rows at a time.
///
/// `wd` is the shape: sixteen rows of sixty-four lanes, a thousand and twenty-four products a
/// position, and a stream of `i32` because the activation reaches 43,549 and past `i16`. The
/// row-at-a-time product pays a horizontal sum a row and reloads the stream a row; four rows
/// at a time loads the stream once into eight registers, multiplies four rows against it, and
/// reduces the four rows with two `vphaddd` pairs and one permutation.
///
/// Measured on the pass's own shape - sixteen rows of sixty-four lanes, the model's own `wd`
/// and a stream of the magnitude `wd` reads - cycles a position: the row product 419, the
/// stream hoisted 309, this one 172.
///
/// The numbers are the same numbers: `vpmulld` of the widened weight against the stream is the
/// product [`dot_i32`] spends, and `the_four_row_product_is_the_row_product_i32` compares the
/// two paths row by row. The portable row product stays as the guard for a processor without
/// AVX2.
///
/// `None` when a slice is shorter than the rows it would answer.
pub fn matvec64_i32(q: &[i16], rows: usize, x: &[i32], e: &[u32], out: &mut [i64]) -> Option<()> {
    if q.len() < rows.checked_mul(64)? || x.len() < 64 || e.len() < rows || out.len() < rows {
        return None;
    }
    #[cfg(target_arch = "x86_64")]
    {
        if avx2() {
            // SAFETY: `avx2()` reported the feature at run time, and the lengths are checked
            // above, so every row read is inside `q` and every shift inside `e`.
            unsafe { matvec64_avx2(q, rows, x, e, out) };
            return Some(());
        }
    }
    // The portable path: the row-at-a-time product, and the guard for the intrinsics.
    for (r, cell) in out.iter_mut().enumerate().take(rows) {
        let base = r.checked_mul(64)?;
        let row = q.get(base..base.checked_add(64)?)?;
        *cell = i64::from(dot_i32(row, x).checked_shr(*e.get(r)?)?);
    }
    Some(())
}

/// The AVX2 path of [`matvec64_i32`]: the stream in eight registers, four rows a reduction.
///
/// # Safety
///
/// The caller must have established that the processor has AVX2, that `q` holds `rows * 64`
/// lanes, that `x` holds sixty-four, and that `e` and `out` hold `rows` entries. Every load is
/// unaligned and reads one row inside `q`; the store is eight `i32` into a local array.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn matvec64_avx2(q: &[i16], rows: usize, x: &[i32], e: &[u32], out: &mut [i64]) {
    use std::arch::x86_64::{
        __m128i, __m256i, _mm_loadu_si128, _mm256_add_epi32, _mm256_cvtepi16_epi32,
        _mm256_hadd_epi32, _mm256_loadu_si256, _mm256_mullo_epi32, _mm256_permute4x64_epi64,
        _mm256_setzero_si256, _mm256_storeu_si256,
    };
    // SAFETY: the caller checked the lengths; the stream is read once, eight vectors of eight
    // lanes, and every row read is `r * 64 + k * 8` for `r < rows` and `k < 8`.
    unsafe {
        let mut stream = [_mm256_setzero_si256(); 8];
        for (k, lane) in stream.iter_mut().enumerate() {
            *lane = _mm256_loadu_si256(x.as_ptr().add(k * 8).cast::<__m256i>());
        }
        let mut sums = [0i32; 8];
        let mut r = 0;
        while r + 4 <= rows {
            let mut acc = [_mm256_setzero_si256(); 4];
            for (k, lane) in stream.iter().enumerate() {
                for (j, a) in acc.iter_mut().enumerate() {
                    let w = _mm_loadu_si128(q.as_ptr().add((r + j) * 64 + k * 8).cast::<__m128i>());
                    *a = _mm256_add_epi32(*a, _mm256_mullo_epi32(_mm256_cvtepi16_epi32(w), *lane));
                }
            }
            let h01 = _mm256_hadd_epi32(acc[0], acc[1]);
            let h23 = _mm256_hadd_epi32(acc[2], acc[3]);
            // [row r's low half, r + 1's, r + 2's, r + 3's | the four high halves], and the
            // permutation adds each row's two halves together in the low four lanes.
            let h = _mm256_hadd_epi32(h01, h23);
            let t = _mm256_add_epi32(h, _mm256_permute4x64_epi64(h, 0x4E));
            _mm256_storeu_si256(sums.as_mut_ptr().cast::<__m256i>(), t);
            out[r] = i64::from(sums[0]).checked_shr(*e.get_unchecked(r)).unwrap_or(0);
            out[r + 1] = i64::from(sums[1]).checked_shr(*e.get_unchecked(r + 1)).unwrap_or(0);
            out[r + 2] = i64::from(sums[2]).checked_shr(*e.get_unchecked(r + 2)).unwrap_or(0);
            out[r + 3] = i64::from(sums[3]).checked_shr(*e.get_unchecked(r + 3)).unwrap_or(0);
            r += 4;
        }
        while r < rows {
            let mut sum = 0i32;
            for (k, lane) in stream.iter().enumerate() {
                let w = _mm_loadu_si128(q.as_ptr().add(r * 64 + k * 8).cast::<__m128i>());
                let a = _mm256_mullo_epi32(_mm256_cvtepi16_epi32(w), *lane);
                _mm256_storeu_si256(sums.as_mut_ptr().cast::<__m256i>(), a);
                for cell in sums {
                    sum = sum.wrapping_add(cell);
                }
            }
            out[r] = i64::from(sum).checked_shr(*e.get_unchecked(r)).unwrap_or(0);
            r += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A number in `[-range, range]` from a generator written in the test: fixed, so a
    /// failure is the same failure on the next run.
    fn spread(s: &mut u64, range: i64) -> i16 {
        *s = s
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let span = 2 * range + 1;
        i16::try_from(((*s >> 33) % (span as u64)) as i64 - range).unwrap_or(0)
    }

    /// Weights at their bound and activations across the range a pass reaches: every length
    /// from zero to a row, and the two paths are one answer at each of them.
    #[test]
    fn the_two_paths_are_one_answer() {
        let mut s = 7u64;
        for len in 0..=64usize {
            let a: Vec<i16> = (0..len).map(|_| spread(&mut s, crate::model::QMAX)).collect();
            let b: Vec<i16> = (0..len).map(|_| spread(&mut s, 15_844)).collect();
            assert_eq!(dot_i16(&a, &b), dot_scalar(&a, &b), "length {len}");
        }
        // The widest lane the type has, which is past what a pass reaches: the accumulator
        // still holds, because the weight is what the bound rests on.
        let a = [crate::model::QMAX as i16; 64];
        let b = [i16::MAX; 64];
        assert_eq!(dot_i16(&a, &b), dot_scalar(&a, &b), "the widest lane the type has");
    }

    /// The two paths of the `i32` dot are one answer, at every length from zero to a row and
    /// at the widest lane the accumulator takes.
    #[test]
    fn the_i32_paths_are_one_answer() {
        let mut s = 11u64;
        for len in 0..=64usize {
            let a: Vec<i16> = (0..len).map(|_| spread(&mut s, crate::model::QMAX)).collect();
            let b: Vec<i32> = (0..len).map(|_| i32::from(spread(&mut s, 40)) * 5_000).collect();
            assert_eq!(dot_i32(&a, &b), dot_i32_scalar(&a, &b), "length {len}");
        }
        let a = [crate::model::QMAX as i16; 64];
        let b = [crate::model::WIDE; 64];
        assert_eq!(dot_i32(&a, &b), dot_i32_scalar(&a, &b), "the widest lane the bound takes");
    }

    /// The AVX2 path called by name, so the comparison is a path against a path on every
    /// machine that has one: `dot_i16` on a processor without AVX2 compares the scalar path
    /// with itself and proves nothing about the intrinsics.
    #[test]
    #[cfg(target_arch = "x86_64")]
    fn the_avx2_path_is_the_portable_path() {
        if !avx2() {
            return;
        }
        let mut s = 11u64;
        for len in 0..=64usize {
            let a: Vec<i16> = (0..len).map(|_| spread(&mut s, crate::model::QMAX)).collect();
            let b: Vec<i16> = (0..len).map(|_| spread(&mut s, 15_844)).collect();
            // SAFETY: `avx2()` said the processor has the feature, and the function reads no
            // lane past `min(a.len(), b.len())`.
            let fast = unsafe { dot_avx2(&a, &b) };
            assert_eq!(fast, dot_scalar(&a, &b), "length {len}");
        }
    }

    /// The four-row product is the row product, on every row of the model's own `wu`.
    ///
    /// The intrinsics path and the portable path are compared through the function the model
    /// calls, so a machine without AVX2 compares the row product with itself and proves
    /// nothing - which is the same shape as `the_avx2_path_is_the_portable_path`, and why
    /// that one calls `dot_avx2` by name.
    #[test]
    fn the_four_row_product_is_the_row_product() {
        let m = crate::model::Model::seeded(7, crate::model::ADDRESSES, 1);
        let wu = &m.blocks[0].wu;
        assert_eq!(wu.cols, 16, "the shape this product is for");
        let x: Vec<i16> = (0..16).map(|i| ((i * 977) % 16_877) as i16 - 8_438).collect();
        let mut out = vec![0i64; wu.rows];
        matvec16_i16(&wu.q, wu.rows, &x, &wu.e, &mut out).expect("the shape fits");
        for r in 0..wu.rows {
            let base = r * 16;
            let want = i64::from(
                dot_i16(&wu.q[base..base + 16], &x)
                    .checked_shr(wu.e[r])
                    .expect("the exponent is the model's own"),
            );
            assert_eq!(out[r], want, "row {r}");
        }
        assert!(matvec16_i16(&wu.q, wu.rows, &x[..15], &wu.e, &mut out).is_none(), "a short stream");
        assert!(matvec16_i16(&wu.q, wu.rows, &x, &wu.e, &mut out[..8]).is_none(), "a short answer");
        assert!(matvec16_i16(&wu.q[..16], 2, &x, &wu.e, &mut out).is_none(), "a short matrix");
    }

    /// The four-row product of `wd` is the row product, on every row of the model's own `wd`.
    #[test]
    fn the_four_row_product_is_the_row_product_i32() {
        let m = crate::model::Model::seeded(7, crate::model::ADDRESSES, 1);
        let wd = &m.blocks[0].wd;
        assert_eq!(wd.cols, 64, "the shape this product is for");
        let x: Vec<i32> = (0..64i32).map(|i| (i * 1_009) % 87_099 - 43_549).collect();
        let mut out = vec![0i64; wd.rows];
        matvec64_i32(&wd.q, wd.rows, &x, &wd.e, &mut out).expect("the shape fits");
        for r in 0..wd.rows {
            let base = r * 64;
            let want = i64::from(
                dot_i32(&wd.q[base..base + 64], &x)
                    .checked_shr(wd.e[r])
                    .expect("the exponent is the model's own"),
            );
            assert_eq!(out[r], want, "row {r}");
        }
        assert!(matvec64_i32(&wd.q, wd.rows, &x[..63], &wd.e, &mut out).is_none(), "a short stream");
        assert!(matvec64_i32(&wd.q, wd.rows, &x, &wd.e, &mut out[..8]).is_none(), "a short answer");
        assert!(matvec64_i32(&wd.q[..64], 2, &x, &wd.e, &mut out).is_none(), "a short matrix");
    }

    /// The widest row the model has: 64 lanes of the largest magnitudes, and the sum is
    /// still inside `i32` by the bound this file states.
    #[test]
    fn the_widest_row_is_inside_the_accumulator() {
        let a = [127i16; 64];
        let b = [15_844i16; 64];
        let want = 127i64 * 15_844 * 64;
        assert!(want < i64::from(i32::MAX), "the bound holds");
        assert_eq!(i64::from(dot_i16(&a, &b)), want);
    }
}
