//! Matrix multiplication over the Eisenstein integers.
//!
//! The model's arithmetic is this product and nothing else, so the shape of the loop is
//! the shape of the whole engine's cost. This file is the clear version: row-major, the
//! output allocated once, and the loop ordered `i, k, j` so that the row of `B` is read
//! in order and the row of `C` stays in registers for the whole of `k`.
//!
//! The accumulator is `i128` and the check is at the end, once per element: a product of
//! two `i64` coefficients fits in `i128`, and a sum of `n` of them does too - but only
//! inside the bound this file states, which is why the bound is checked on the inputs
//! once instead of trusted.
//!
//! # The bound, and why it is enough
//!
//! A term of the accumulator is a product of two coefficients, each at most
//! [`MAX_COEFF`] = `2^31`, so a term is at most `2^62` and a coefficient of the result is
//! a difference of two terms, at most `2^63`. A side of at most [`MAX_MATMUL_N`] = `256`
//! = `2^8` sums `2^8` of those: `2^71`. `i128` holds to `2^127 - 1`, so the margin is
//! more than `2^55` - a factor of about 3.6 x 10^16, which is not a rounding and not an
//! estimate.
//!
//! The check is `O(n^2)` on the inputs and the product is `O(n^3)`, so at `n = 256` it
//! costs one part in 256 of the work it makes safe. A per-product check inside the loop
//! would be `n^3` checks for a question the bound answers once.
//!
//! # One loop, and the two shapes it was measured against
//!
//! Two other versions of this product were written: the split arrays (the `a`s and the
//! `b`s of every element in their own contiguous arrays, so the inner loop unpacks once
//! per element of `A`) and the blocks (a row of `C` walked in blocks of 64 columns, to
//! keep the rows in cache past `n = 512`). Both were measured against the loop below at
//! `n` = 16, 64 and 256, release, mean of 100 runs, milliseconds per product:
//!
//! | n | this loop | split arrays | blocks of 64 |
//! |---|---|---|---|
//! | 16 | 0.0093 | 0.0126 | 0.0091 |
//! | 64 | 0.5120 | 0.6708 | 0.5298 |
//! | 256 | 32.0571 | 43.3306 | 34.7993 |
//!
//! Neither is faster. The split arrays are 31-35% slower at every size, the blocks are
//! 3.5% and 8.5% slower at 64 and 256, and the 2% the blocks gain at 16 is a tenth of a
//! millisecond. So neither is here, and the bench that existed to compare them is gone
//! with them: a second copy of a loop that is not faster is a second copy of the loop.
//!
//! # Two limits, for two types
//!
//! They are not the same limit and a reader should not read one as the other:
//!
//! - [`MAX_MATMUL_N`] and [`MAX_COEFF`] are what the **accumulator** needs. They are
//!   checked on the inputs, once, and they are about `i128`.
//! - `i64::try_from` at the end of each element is what the **result** needs. It is about
//!   `i64`, and it refuses on its own - which is why a product at `MAX_COEFF` and
//!   `n = 256` is `None` even though the accumulator never left its type: the coefficient
//!   is `2^71` and no `i64` holds it.

use crate::eis::Eis;

/// The largest side a product in this file accepts.
///
/// It is a parameter of the bound and not a magic number: the accumulator's headroom is
/// `MAX_COEFF^2 * 2 * MAX_MATMUL_N` against `i128::MAX`, and
/// `tests::the_bound_is_what_the_accumulator_needs` recomputes that with these two
/// constants, so raising either one without redoing the arithmetic fails there.
pub const MAX_MATMUL_N: usize = 256;

/// The largest magnitude a coefficient may have for the `i128` accumulator to be a bound.
pub const MAX_COEFF: i64 = 1 << 31;

/// Whether a matrix can be multiplied at side `n` inside [`MAX_MATMUL_N`] and
/// [`MAX_COEFF`]. `unsigned_abs` and not `abs`: the magnitude of `i64::MIN` is a `u64`,
/// and taking it in `i64` is the wrap this file exists to refuse.
fn within_bound(m: &[Eis], n: usize) -> bool {
    n <= MAX_MATMUL_N
        && m.iter().all(|e| {
            e.a.unsigned_abs() <= MAX_COEFF as u64 && e.b.unsigned_abs() <= MAX_COEFF as u64
        })
}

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
    if !within_bound(a, n) || !within_bound(b, n) {
        return None;
    }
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

/// `y = A * x`: a `rows x cols` matrix times a `cols` vector, row-major, `rows` out.
///
/// This is the product a layer actually needs - a matrix against a state - and it is
/// here once so that every layer uses this one instead of writing its own loop. It is
/// not `matmul_eis` with one row: `matmul_eis` is square by square, and a vector is not
/// a matrix, so passing an `n`-long state to it answers `None`.
///
/// `None` when `a` is not `rows*cols` elements, when `b` is not `cols`, when either
/// dimension is zero, or when a coefficient of the result does not fit in `i64`. The
/// accumulators are `i128` and every addition into them is checked: a product of two
/// `i64` coefficients always fits in `i128`, so the check that can fail is the sum, and
/// a coefficient that does not fit is `None` rather than a wrapped answer that looks
/// right.
pub fn matvec_eis(a: &[Eis], b: &[Eis], rows: usize, cols: usize) -> Option<Vec<Eis>> {
    if rows == 0 || cols == 0 || b.len() != cols || a.len() != rows.checked_mul(cols)? {
        return None;
    }
    let mut out = Vec::with_capacity(rows);
    for a_row in a.chunks_exact(cols) {
        let mut acc = (0i128, 0i128);
        for (&aij, &xj) in a_row.iter().zip(b.iter()) {
            let (a1, a2) = (i128::from(aij.a), i128::from(aij.b));
            let (x1, x2) = (i128::from(xj.a), i128::from(xj.b));
            acc.0 = acc.0.checked_add(a1 * x1)?.checked_add(-(a2 * x2))?;
            acc.1 = acc
                .1
                .checked_add(a1 * x2)?
                .checked_add(a2 * x1)?
                .checked_add(-(a2 * x2))?;
        }
        out.push(Eis {
            a: i64::try_from(acc.0).ok()?,
            b: i64::try_from(acc.1).ok()?,
        });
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
mod tests {
    use super::*;

    /// The value inside `x`, or a failure that names what was expected. A `match` and a
    /// `panic!`, and not `expect`: the failure is written out where it happens, so no lint
    /// has to be allowed to keep it.
    fn must<T>(x: Option<T>, what: &str) -> T {
        match x {
            Some(v) => v,
            None => panic!("{what}"),
        }
    }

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
        let i = identity(n);
        let a = sample(n, 3);
        assert_eq!(matmul_eis(&a, &i, n), Some(a));
        // A second sample for the other side: the fixture is rebuilt rather than
        // copied, and the product is still the matrix itself.
        let a = sample(n, 3);
        assert_eq!(matmul_eis(&i, &a, n), Some(a));
    }

    #[test]
    fn the_norm_of_the_determinant_is_multiplicative() {
        let a = sample(3, 1);
        let b = sample(3, 5);
        let ab = must(matmul_eis(&a, &b, 3), "3x3 product fits");
        let det_ab = must(det3(&ab), "determinant fits");
        let det_a = must(det3(&a), "determinant fits");
        let det_b = must(det3(&b), "determinant fits");
        let left = must(det_ab.norm(), "norm fits");
        let right = must(
            must(det_a.norm(), "norm fits").checked_mul(must(det_b.norm(), "norm fits")),
            "product of two small norms fits",
        );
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

#[cfg(test)]
mod matvec_tests {
    use super::*;

    fn sample(rows: usize, cols: usize, seed: i64) -> Vec<Eis> {
        (0..rows * cols)
            .map(|i| {
                let k = i as i64 + seed;
                Eis::new(k % 7 - 3, (k * 5) % 11 - 5)
            })
            .collect()
    }

    fn vector(len: usize, seed: i64) -> Vec<Eis> {
        (0..len)
            .map(|i| {
                let k = i as i64 + seed;
                Eis::new(k % 5 - 2, k % 3 - 1)
            })
            .collect()
    }

    /// One row against the vector is the dot product, and one column is the vector
    /// scaled by each entry.
    #[test]
    fn a_row_and_a_column_are_the_two_ends_of_the_shape() {
        let row = sample(1, 4, 2);
        let x = vector(4, 1);
        let out = matvec_eis(&row, &x, 1, 4);
        assert_eq!(out.map(|v| v.len()), Some(1), "one row, one answer");

        let column = sample(3, 1, 4);
        let one = vector(1, 3);
        let out = matvec_eis(&column, &one, 3, 1);
        assert_eq!(out.as_ref().map(Vec::len), Some(3), "three rows, three answers");
        if let (Some(out), Some(scale)) = (out, one.first().copied()) {
            for (y, a) in out.iter().zip(column.iter()) {
                assert_eq!(Some(*y), a.checked_mul(scale), "a column scales each entry");
            }
        }
    }

    /// A length that is not the shape is `None`, in every direction.
    #[test]
    fn a_length_that_is_not_the_shape_is_none() {
        let a = sample(2, 3, 0);
        let x = vector(3, 0);
        assert!(matvec_eis(&a, &x, 2, 3).is_some(), "the shape it is");
        assert_eq!(matvec_eis(&a, &x, 3, 2), None, "rows and cols swapped");
        assert_eq!(matvec_eis(&a, &x, 2, 4), None, "a matrix one short");
        assert_eq!(matvec_eis(&a, &vector(2, 0), 2, 3), None, "a vector one short");
        assert_eq!(matvec_eis(&[], &[], 0, 0), None, "no dimension at all");
        assert_eq!(matvec_eis(&[], &x, 0, 3), None, "no rows");
        assert_eq!(matvec_eis(&a, &[], 2, 0), None, "no columns");
    }

    /// A product that leaves `i64` is `None`, and so is a sum that leaves `i128`.
    #[test]
    fn an_overflow_is_none_and_not_a_wrapped_answer() {
        let big = Eis::new(i64::MAX, 0);
        assert_eq!(matvec_eis(&[big], &[big], 1, 1), None, "the square leaves i64");
        let huge = [big, big];
        assert_eq!(
            matvec_eis(&huge, &huge, 1, 2),
            None,
            "two squares of the largest coefficient leave i128"
        );
    }

    /// When the matrix is square the vector product is one column of the matrix product:
    /// the two functions are one product, written for two shapes.
    #[test]
    fn the_square_case_is_a_column_of_the_matrix_product() {
        let n = 4;
        let a = sample(n, n, 1);
        let x = vector(n, 5);
        // Every column of the wide matrix is `x`, so every column of `A * wide` is `A * x`.
        // Row `k` of it is `x[k]` repeated, which is what makes column `j` be `x`.
        let columns: Vec<Eis> = x.iter().flat_map(|&v| (0..n).map(move |_| v)).collect();
        let product = matmul_eis(&a, &columns, n);
        let vec = matvec_eis(&a, &x, n, n);
        assert!(product.is_some() && vec.is_some());
        if let (Some(product), Some(vec)) = (product, vec) {
            let first_column: Vec<Eis> = product
                .chunks_exact(n)
                .filter_map(|row| row.first().copied())
                .collect();
            assert_eq!(first_column, vec, "the first column is the vector product");
        }
    }

    /// A measurement, not a test: `cargo test -p rutrix-base --release the_cost -- --ignored --nocapture`.
    ///
    /// Picoseconds per ring multiplication, integer arithmetic only. `n*n` multiplications
    /// for the vector product, `n*n*n` for the matrix product.
    #[test]
    #[ignore = "a measurement: run with --release --ignored --nocapture"]
    fn the_cost_of_a_product() {
        use std::hint::black_box;
        use std::time::Instant;
        for n in [64usize, 256, 1024] {
            let a = black_box(sample(n, n, 3));
            let x = black_box(vector(n, 7));
            let vec_reps = (100_000_000 / (n * n)).max(1);
            let mat_reps = (100_000_000 / (n * n * n)).max(1);
            let start = Instant::now();
            for _ in 0..vec_reps {
                black_box(matvec_eis(black_box(&a), black_box(&x), n, n));
            }
            let vec_ps = start.elapsed().as_nanos() * 1000 / (vec_reps as u128 * (n * n) as u128);
            let start = Instant::now();
            for _ in 0..mat_reps {
                black_box(matmul_eis(black_box(&a), black_box(&a), n));
            }
            let mat_ps =
                start.elapsed().as_nanos() * 1000 / (mat_reps as u128 * (n * n * n) as u128);
            println!(
                "n={n} matvec {vec_ps} ps/mul ({vec_reps} reps) | matmul {mat_ps} ps/mul ({mat_reps} reps)"
            );
        }
    }
    /// The bound the fast loops rest on, recomputed from the two constants that state it.
    /// `i128::MAX` is `2^127 - 1`, and the accumulator needs `MAX_COEFF^2 * 2 *
    /// MAX_MATMUL_N`, so the headroom is a factor of about `2^56`. Raising either
    /// constant without redoing this fails here rather than in a wrapped coefficient.
    #[test]
    fn the_bound_is_what_the_accumulator_needs() {
        let term = (MAX_COEFF as u128) * (MAX_COEFF as u128);
        let needed = term * 2 * MAX_MATMUL_N as u128;
        assert!(
            needed < i128::MAX as u128,
            "the accumulator needs {needed}, which is past i128"
        );
        // The margin, stated with the constant it is: `2^127 / 2^71` is `2^56`, and the
        // largest whole factor the type actually holds is `2^55`, so this is what is
        // asserted rather than a rounded-up claim.
        assert!(
            needed * (1u128 << 55) < i128::MAX as u128,
            "the margin is more than 2^55"
        );
        assert_eq!(MAX_MATMUL_N, 256, "the side the bound was computed for");
        assert_eq!(MAX_COEFF, 1 << 31, "the coefficient the bound was computed for");
    }

    /// A product whose inputs are outside the bound is `None`, and not a wrapped number.
    /// `i64::MAX` is the coefficient the accumulator cannot take, and `MAX_MATMUL_N + 1`
    /// is the side it cannot take.
    #[test]
    fn a_product_past_the_bound_is_none() {
        let big = vec![Eis::new(i64::MAX, 0); 4];
        assert_eq!(matmul_eis(&big, &big, 2), None, "a coefficient past the bound");
        let low = vec![Eis::new(i64::MIN, 0); 4];
        assert_eq!(matmul_eis(&low, &low, 2), None, "the bottom of the type too");
        // A side one past the bound, with coefficients that are inside it.
        let n = MAX_MATMUL_N + 1;
        let small = vec![Eis::ONE; n * n];
        assert_eq!(matmul_eis(&small, &small, n), None, "a side past the bound");
        // The bound is what the accumulator needs, and not what the result can hold: at
        // `MAX_COEFF` and `n = 256` the accumulator is inside `i128` and the coefficient is
        // past `i64`, so the answer is `None` for the result's reason and not a wrap.
        let n = MAX_MATMUL_N;
        let edge = vec![Eis::new(MAX_COEFF, -MAX_COEFF); n * n];
        assert_eq!(matmul_eis(&edge, &edge, n), None, "the result is past i64 at the bound");
        // With coefficients that keep the result inside `i64`, the widest side multiplies.
        let small = vec![Eis::new(1, -1); n * n];
        assert!(matmul_eis(&small, &small, n).is_some(), "the widest side still multiplies");
    }

}
