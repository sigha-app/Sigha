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
//! A weight is at most [`crate::model::QMAX`] = 127 and the widest activation a pass reaches
//! is 15844, so a term is at most `2_012_188`. A row is at most `64` wide - the widest a
//! block has - so a sum is at most `128_780_032`, a factor of sixteen under `i32::MAX`. The
//! bound is stated here and checked by the caller, which refuses an activation that is not
//! an `i16` before a lane is built.

/// The dot product of two slices of `i16` lanes, accumulated into `i32`.
///
/// The shorter of the two lengths is what is read: a lane with no partner is not a term.
#[inline]
pub fn dot_i16(a: &[i16], b: &[i16]) -> i32 {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx2") {
            // SAFETY: the processor reported AVX2 at run time, and the function reads no
            // lane past `min(a.len(), b.len())`.
            return unsafe { dot_avx2(a, b) };
        }
    }
    dot_scalar(a, b)
}

/// The portable path: sixteen lanes multiplied and added into `i32`, eight at a time.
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

#[cfg(test)]
mod tests {
    use super::*;

    /// The two paths are one answer: every length from zero to a row, at the magnitudes a
    /// pass reaches, and the AVX2 path is the one that is wrong if they ever differ.
    #[test]
    fn the_two_paths_are_one_answer() {
        let mut s = 7u64;
        let mut next = || {
            s = s
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            ((s >> 33) % 255) as i16 - 127
        };
        for len in 0..=64usize {
            let a: Vec<i16> = (0..len).map(|_| next()).collect();
            let b: Vec<i16> = (0..len).map(|_| next()).collect();
            assert_eq!(dot_i16(&a, &b), dot_scalar(&a, &b), "length {len}");
        }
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
