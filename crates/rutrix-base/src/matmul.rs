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
    fn a_slice_of_the_wrong_length_is_none() {
        assert_eq!(matmul_eis(&[], &[], 0), None);
        assert_eq!(matmul_eis(&[Eis::ONE], &[Eis::ONE, Eis::ONE], 2), None);
    }
}
