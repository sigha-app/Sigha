//! Matrix multiplication over the Eisenstein integers.
//!
//! The model's arithmetic is this product and nothing else, so the shape of the loop is
//! the shape of the whole engine's cost. This file is the clear version: row-major, the
//! output allocated once, and the loop ordered `i, k, j` so that the row of `B` is read
//! in order and the row of `C` stays in registers for the whole of `k`.
//!
//! The accumulator is `i128` and the check is at the end, once per element: a product of
//! two `i64` coefficients fits in `i128`, and a sum of `n` of them does too for every `n`
//! this engine runs (`n <= 256` and coefficients below `2^31`), while a per-product check
//! would be `n^3` checks for a question whose answer is decided once per element.

use crate::eis::Eis;

/// The rows of a square matrix, `n` elements each, or `None` when the slice is not `n*n`.
fn rows(m: &[Eis], n: usize) -> Option<impl Iterator<Item = &[Eis]>> {
    if n == 0 || m.len() != n * n {
        return None;
    }
    Some(m.chunks_exact(n))
}

/// `C = A * B`, both `n x n`, row-major.
///
/// `None` when either input is not `n*n`, or when a coefficient of the result does not
/// fit in `i64`. The second is not a rounding: a coefficient that does not fit is a
/// product this representation cannot state, and a wrapped one would be a wrong answer
/// that looks right.
pub fn matmul_eis(a: &[Eis], b: &[Eis], n: usize) -> Option<Vec<Eis>> {
    let b_rows: Vec<&[Eis]> = rows(b, n)?.collect();
    let mut out = vec![Eis::ZERO; n * n];
    for (a_row, out_row) in rows(a, n)?.zip(out.chunks_exact_mut(n)) {
        // `i` is this row; the accumulator for the row lives here until the row is done.
        let mut acc = vec![(0i128, 0i128); n];
        for (&aik, b_row) in a_row.iter().zip(b_rows.iter()) {
            let (a1, a2) = (i128::from(aik.a), i128::from(aik.b));
            for (slot, &bkj) in acc.iter_mut().zip(b_row.iter()) {
                let (b1, b2) = (i128::from(bkj.a), i128::from(bkj.b));
                slot.0 += a1 * b1 - a2 * b2;
                slot.1 += a1 * b2 + a2 * b1 - a2 * b2;
            }
        }
        for (cell, (re, im)) in out_row.iter_mut().zip(acc.iter()) {
            *cell = Eis { a: i64::try_from(*re).ok()?, b: i64::try_from(*im).ok()? };
        }
    }
    Some(out)
}

/// The determinant of a `3 x 3` matrix of Eisenstein integers, row-major, nine elements.
pub fn det3(m: &[Eis]) -> Option<Eis> {
    let r: Vec<&[Eis]> = rows(m, 3)?.collect();
    let at = |row: usize, col: usize| -> Option<Eis> { r.get(row)?.get(col).copied() };
    let mul = |x: Eis, y: Eis| x.checked_mul(y);
    let ei = mul(at(1, 1)?, at(2, 2)?)?;
    let fh = mul(at(1, 2)?, at(2, 1)?)?;
    let di = mul(at(1, 0)?, at(2, 2)?)?;
    let fg = mul(at(1, 2)?, at(2, 0)?)?;
    let dh = mul(at(1, 0)?, at(2, 1)?)?;
    let eg = mul(at(1, 1)?, at(2, 0)?)?;
    let first = mul(at(0, 0)?, ei.checked_sub(fh)?)?;
    let second = mul(at(0, 1)?, di.checked_sub(fg)?)?;
    let third = mul(at(0, 2)?, dh.checked_sub(eg)?)?;
    first.checked_sub(second)?.checked_add(third)
}


/// The same product with the two coefficients of every element in their own array.
///
/// `Eis` is `{ a: i64, b: i64 }`, so the inner loop of `matmul_eis` reads a struct,
/// unpacks it, and does four `i128` products. Here the `a`s and the `b`s sit in two
/// contiguous arrays each, so the inner loop walks numbers that are next to each other
/// and the unpacking happens once per element of `A`, not once per product.
///
/// The arithmetic is the same arithmetic and the check is the same check: `i128`
/// accumulators, `i64::try_from` once per element, `None` when it does not fit.
pub fn matmul_eis_soa(a: &[Eis], b: &[Eis], n: usize) -> Option<Vec<Eis>> {
    if n == 0 || a.len() != n * n || b.len() != n * n {
        return None;
    }
    let ar: Vec<i64> = a.iter().map(|e| e.a).collect();
    let ai: Vec<i64> = a.iter().map(|e| e.b).collect();
    let br: Vec<i64> = b.iter().map(|e| e.a).collect();
    let bi: Vec<i64> = b.iter().map(|e| e.b).collect();
    let mut out = vec![Eis::ZERO; n * n];
    for ((a_row_re, a_row_im), out_row) in ar
        .chunks_exact(n)
        .zip(ai.chunks_exact(n))
        .zip(out.chunks_exact_mut(n))
    {
        let mut acc_re = vec![0i128; n];
        let mut acc_im = vec![0i128; n];
        for ((&a1, &a2), (b_re, b_im)) in a_row_re
            .iter()
            .zip(a_row_im.iter())
            .zip(br.chunks_exact(n).zip(bi.chunks_exact(n)))
        {
            let (a1, a2) = (i128::from(a1), i128::from(a2));
            for (((slot_re, slot_im), &b1), &b2) in acc_re
                .iter_mut()
                .zip(acc_im.iter_mut())
                .zip(b_re.iter())
                .zip(b_im.iter())
            {
                let (b1, b2) = (i128::from(b1), i128::from(b2));
                *slot_re += a1 * b1 - a2 * b2;
                *slot_im += a1 * b2 + a2 * b1 - a2 * b2;
            }
        }
        for ((cell, &re), &im) in out_row.iter_mut().zip(acc_re.iter()).zip(acc_im.iter()) {
            *cell = Eis { a: i64::try_from(re).ok()?, b: i64::try_from(im).ok()? };
        }
    }
    Some(out)
}


/// The same product, with the row of `C` walked in blocks of `block` columns.
///
/// `matmul_eis` walks `k` in the middle and `j` innermost, so the whole row of `C` and
/// the whole row of `B` are live for the entire `k` loop. At `n = 512` those rows stop
/// fitting in cache and the rate falls by half; a block of columns keeps the part of `C`
/// that is being written, and the part of `B` it is written from, small enough to stay.
///
/// Same arithmetic, same `i128` accumulators, same one check per element.
pub fn matmul_eis_tiled(a: &[Eis], b: &[Eis], n: usize, block: usize) -> Option<Vec<Eis>> {
    if n == 0 || block == 0 || a.len() != n * n || b.len() != n * n {
        return None;
    }
    let b_rows: Vec<&[Eis]> = b.chunks_exact(n).collect();
    let mut out = vec![Eis::ZERO; n * n];
    for (a_row, out_row) in a.chunks_exact(n).zip(out.chunks_exact_mut(n)) {
        let mut start = 0usize;
        while start < n {
            let end = (start + block).min(n);
            let mut acc = vec![(0i128, 0i128); end - start];
            for (&aik, b_row) in a_row.iter().zip(b_rows.iter()) {
                let b_slice = b_row.get(start..end)?;
                let (a1, a2) = (i128::from(aik.a), i128::from(aik.b));
                for (slot, &bkj) in acc.iter_mut().zip(b_slice.iter()) {
                    let (b1, b2) = (i128::from(bkj.a), i128::from(bkj.b));
                    slot.0 += a1 * b1 - a2 * b2;
                    slot.1 += a1 * b2 + a2 * b1 - a2 * b2;
                }
            }
            for (cell, (re, im)) in out_row.get_mut(start..end)?.iter_mut().zip(acc.iter()) {
                *cell = Eis { a: i64::try_from(*re).ok()?, b: i64::try_from(*im).ok()? };
            }
            start = end;
        }
    }
    Some(out)
}

#[cfg(test)]
#[allow(clippy::expect_used)] // the message on each says which product or determinant failed
mod tests {
    use super::*;

    /// A matrix whose diagonal is one and whose off-diagonal entries are zero.
    fn identity(n: usize) -> Vec<Eis> {
        let mut out = vec![Eis::ZERO; n * n];
        for (i, cell) in out.iter_mut().enumerate() {
            if i / n == i % n {
                *cell = Eis::ONE;
            }
        }
        out
    }

    fn sample(n: usize, seed: i64) -> Vec<Eis> {
        (0..n * n)
            .map(|i| {
                let k = i as i64 + seed;
                Eis::new(k % 7 - 3, (k * 5) % 11 - 5)
            })
            .collect()
    }

    #[test]
    fn a_matrix_times_the_identity_is_itself() {
        let n = 4;
        let a = sample(n, 3);
        let i = identity(n);
        assert_eq!(matmul_eis(&a, &i, n), Some(a.clone()));
        assert_eq!(matmul_eis(&i, &a, n), Some(a));
    }

    #[test]
    fn the_norm_of_the_determinant_is_multiplicative() {
        let a = sample(3, 1);
        let b = sample(3, 5);
        let ab = matmul_eis(&a, &b, 3).expect("3x3 product fits");
        let det_ab = det3(&ab).expect("determinant fits");
        let det_a = det3(&a).expect("determinant fits");
        let det_b = det3(&b).expect("determinant fits");
        let left = det_ab.norm().expect("norm fits");
        let right = det_a
            .norm()
            .expect("norm fits")
            .checked_mul(det_b.norm().expect("norm fits"))
            .expect("product of two small norms fits");
        assert_eq!(left, right);
    }

    #[test]
    fn element_multiplication_is_commutative() {
        let x = Eis::new(-4, 9);
        let y = Eis::new(6, -2);
        assert_eq!(x.checked_mul(y), y.checked_mul(x));
    }

    #[test]
    fn the_split_arrays_compute_the_same_product() {
        let n = 5;
        let a = sample(n, 2);
        let b = sample(n, 9);
        assert_eq!(matmul_eis(&a, &b, n), matmul_eis_soa(&a, &b, n));
    }

    #[test]
    fn the_tiled_product_is_the_same_product() {
        let n = 7;
        let a = sample(n, 4);
        let b = sample(n, 11);
        let plain = matmul_eis(&a, &b, n);
        for block in [1usize, 2, 3, 4, 7, 8] {
            assert_eq!(matmul_eis_tiled(&a, &b, n, block), plain, "block {block}");
        }
    }

    #[test]
    fn a_slice_of_the_wrong_length_is_none() {
        assert_eq!(matmul_eis(&[], &[], 0), None);
        assert_eq!(matmul_eis(&[Eis::ONE], &[Eis::ONE, Eis::ONE], 2), None);
    }
}
