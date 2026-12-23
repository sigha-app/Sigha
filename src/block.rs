//! One block: `y = act(norm(W * x)) + x`, over the ring and with no float.
//!
//! The shape is the one a transformer's feed-forward has, written where the arithmetic
//! is exact: the state is a vector of points of `Z[w]`, `W` is a square matrix of them,
//! the product is [`matvec_eis`], the size is [`Eis::norm`], and the activation is
//! [`ops::quadratic_with_linear`] - `t*t + t` at the caller's shift. The residual is the addition, which
//! is what keeps the `w` coefficient: a stage that measures size writes its answer on
//! the real axis, and `+ x` is how the direction the state already had survives it.
//!
//! Why the norm and not the point: `act` is a function of a whole number, and a point of
//! the ring is not one. The norm is the whole number a point has - multiplicative, never
//! negative, zero only at zero - so it is the number the activation is asked about, and
//! the direction is the residual's job.
//!
//! # The scale, and the measurement behind it
//!
//! The activation's shift is the caller's: `ops::quadratic_with_linear(t, shift)` is `(t*t >> shift) + t`,
//! so the shift says what one means in this stream. The default here, [`ACT_SHIFT`], is
//! 6.
//!
//! The number that measurement fixed is the embedding's scale, not the shift: at 2, 3,
//! 4, 6, 8, 12, 16 and 24, the head's average stays within one lattice unit of the exact
//! one and its relative error falls as `1/scale` - 25% at 2, 16.7% at 6, 4.2% at 12 and
//! at 24 - and scaling the keys instead moves the total and changes nothing, because a
//! proportion cancels its total. `EMBED_SCALE = 12` is that measurement's answer, and a
//! block that runs after that embedding sees coordinates of that size.
//!
//! # What the block costs, and why its state does not fit a register
//!
//! Measured at `D = 16` with the values the model builds, `rdtsc`, best of 50: the block is
//! **1468 cycles** with the checked `i64`/`i128` product, and **928** with the same product
//! over `i16` lanes ([`crate::simd::dot_i16`]) - a factor of 1.58. The product is 95% of it:
//! **1398 against 790** for the product alone (1.77x), so the norm, the activation and the
//! residual together are about seventy cycles.
//!
//! The 1.77x is not the shape's ceiling and is not a promise: it is a naive port that calls
//! `dot_i16` four times per row and reduces each horizontally. A register-resident version is
//! **estimated** at 300-400 cycles, about 4x, and has **not** been measured.
//!
//! The register budget is measured, and it is the reason a register-resident version is not
//! free: the state is 16 points = 32 `i16` = 64 bytes = **2 ymm**, and the weights are
//! 16 x 16 points = 512 `i16` = 1024 bytes = **32 ymm** - twice the sixteen-register file. A
//! 16 x 16 product over points does not fit in registers; four rows at a time does (8 ymm of
//! weights, 2 for the state, 2 accumulators).
//!
//! And the block refuses a state of large coefficients before any of that matters: the
//! activation squares the norm, so a state whose coefficients are `15844` leaves `i64` in
//! `t*t` at shift eight and the block answers `None`. At `127`-magnitude weights and `D = 16`
//! the coefficients have to stay under about `7` for the block to answer at all.

//! # What the block promises
//!
//! The dimension is preserved: `n` in, `n` out, with `W` an `n x n` matrix. `None` when
//! `W` is not `n*n`, or when a product, a sum or the residual leaves `i64` - every step
//! the block takes itself is checked, and [`ops::quadratic_with_linear`] is checked too - its square, its
//! shift and its sum all refuse instead of wrapping, so a stream whose norms are past
//! `i64` is `None` here and not a wrong number. A block that could not finish is not a
//! block that returned zeros.

use crate::eis::Eis;
use crate::matmul::matvec_eis;

use crate::ops;

/// The shift the activation runs at by default.
///
/// One integer unit of an activation is `2^-shift` of the stream's scale, so the shift is
/// what says how big a step the quadratic term takes: `quadratic_with_linear(t, 8)` is
/// `t + t*t/256`, and at `6` it is `t + t*t/64`, four times the curvature.
///
/// The shift is not a constant of the ring, it is a fact about the stream it runs in. Six
/// was the shift of a nine-cell state whose largest activation was `85,248`; the sixteen-cell
/// state that `forward::WIDTH = 4` writes reaches past what six can carry and the training
/// refused with `None` on an overflow, so the shift is eight.
///
/// A wider window moves it again: a five or six wide state writes larger coordinates than
/// four does, and the shift has to be recomputed against the sizes that stream actually
/// reaches - `forward::activation` prints them on every run, and the bound is
/// `isqrt(i64::MAX)` on the largest one. A stream with a different unit passes its own shift
/// to [`block_with_shift`].
pub const ACT_SHIFT: u32 = 8;

/// The block at the default shift: `y = act(norm(W * x)) + x`.
///
/// `x` is the state, `weights` is `W` row-major and `n*n` for `n = x.len()`.
pub fn block(x: &[Eis], weights: &[Eis]) -> Option<Vec<Eis>> {
    block_with_shift(x, weights, ACT_SHIFT)
}

/// The block at a caller's shift.
///
/// `None` when `x` is empty, when `weights` is not `n*n`, and when any stage refuses: the
/// product leaves `i64`, the size does, the activation's square or sum does, or the
/// residual's sum does. There is no partial answer.
pub fn block_with_shift(x: &[Eis], weights: &[Eis], shift: u32) -> Option<Vec<Eis>> {
    let n = x.len();
    // The product's own vector is the answer's: the activation reads each cell of `W * x`
    // and writes the residual over it, so the block allocates once instead of twice.
    let mut out = matvec_eis(weights, x, n, n)?;
    for (z, carried) in out.iter_mut().zip(x.iter()) {
        let size = z.norm()?;
        let fired = ops::quadratic_with_linear(size, shift)?;
        *z = Eis::new(fired, 0).checked_add(*carried)?;
    }
    Some(out)
}

/// The block with the direction activation: `y = dir(W x) + x`, where `dir` is the sector of
/// the mixed point scaled by its linear magnitude ([`ops::direction_activation`]).
///
/// What differs from [`block_with_shift`] is what the activation reads: that one takes the
/// norm of the mixed point and squares it, which is why its stream has to keep its
/// coefficients under about seven; this one reads the point's direction and a linear size, so
/// there is no square and no ceiling of that shape. It writes a point and not a real number,
/// which is the same type the residual adds to.
///
/// `None` when `x` is empty, when `weights` is not `n*n`, and when any step refuses.
pub fn block_direction(x: &[Eis], weights: &[Eis]) -> Option<Vec<Eis>> {
    let n = x.len();
    let mut out = matvec_eis(weights, x, n, n)?;
    for (z, carried) in out.iter_mut().zip(x.iter()) {
        *z = ops::direction_activation(*z)?.checked_add(*carried)?;
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The 3x3 the block is held at: the units on the diagonal and one mixed row.
    const W: [Eis; 9] = [
        Eis::new(1, 0),
        Eis::new(1, 1),
        Eis::new(0, 0),
        Eis::new(0, 1),
        Eis::new(1, -1),
        Eis::new(1, 0),
        Eis::new(-1, 0),
        Eis::new(0, 1),
        Eis::new(1, 1),
    ];

    const X: [Eis; 3] = [Eis::new(12, -3), Eis::new(-5, 7), Eis::new(2, 2)];

    #[test]
    fn the_block_keeps_the_dimension() {
        let out = block(&X, &W);
        assert!(out.is_some(), "the block answers");
        if let Some(out) = out {
            assert_eq!(out.len(), X.len(), "n in, n out");
        }
    }

    #[test]
    fn a_zero_state_comes_back_as_itself() {
        // `W * 0` is zero, its norm is zero, `act(0)` is zero, and the residual is the
        // state: the block's fixed point is the origin.
        let zero = [Eis::ZERO; 3];
        // The block answers with a `Vec`, and the fixture is the array it started
        // as: the two are compared directly instead of the state being copied into
        // a `Vec` to be compared with.
        let out = block(&zero, &W).expect("the block answers");
        assert_eq!(out, zero, "the fixed point is the origin");
    }

    #[test]
    fn the_block_composed_with_itself_is_not_the_block_once() {
        let once = block(&X, &W);
        assert!(once.is_some());
        let twice = once.as_deref().and_then(|once| block(once, &W));
        assert!(twice.is_some());
        assert_ne!(once, twice, "a second block is a second answer");
    }

    #[test]
    fn the_residual_is_the_state_and_the_activation_is_what_it_added() {
        let out = block(&X, &W);
        assert!(out.is_some());
        if let Some(out) = out {
            let mixed = matvec_eis(&W, &X, 3, 3);
            assert!(mixed.is_some());
            for (i, (y, x)) in out.iter().zip(X.iter()).enumerate() {
                let z = mixed.as_ref().and_then(|m| m.get(i).copied());
                let fired = z.and_then(Eis::norm).and_then(|n| ops::quadratic_with_linear(n, ACT_SHIFT));
                assert_eq!(
                    y.a,
                    fired.unwrap_or_default() + x.a,
                    "the real part is the activation plus the residual at {i}"
                );
                assert_eq!(y.b, x.b, "the `w` coefficient is the residual's, untouched at {i}");
            }
        }
    }

    #[test]
    fn a_weight_matrix_that_is_not_n_by_n_is_none() {
        assert_eq!(block(&X, &W[..8]), None, "eight weights for nine cells");
        assert_eq!(block(&X, &[]), None);
        assert_eq!(block(&[], &W), None, "an empty state has no dimension");
    }

    /// The block that reads the direction instead of squaring the norm takes the state the
    /// polynomial one refuses, and it keeps going until the magnitude itself leaves `i64`.
    #[test]
    fn the_direction_block_takes_what_the_polynomial_one_refuses() {
        let w = &W;
        for coefficient in [1_000_000i64, 1_000_000_000] {
            let big = [Eis::new(coefficient, -coefficient); 3];
            assert_eq!(block(&big, w), None, "the polynomial block refuses {coefficient}");
            assert!(
                block_direction(&big, w).is_some(),
                "the direction block refuses {coefficient}"
            );
        }
        // The polynomial block takes 15844 with these weights and refuses a million; the
        // direction block takes both, and stops where the magnitude leaves `i64`.
        let huge = [Eis::new(i64::MAX / 2, 0); 3];
        assert_eq!(block_direction(&huge, w), None, "the magnitude leaves i64");
    }

    /// The activation reads a direction and a size, and the direction is one of the six.
    #[test]
    fn the_direction_is_one_of_the_six_and_the_size_is_linear() {
        use crate::ops::{direction_activation, magnitude, sector};
        let six = [
            Eis::new(1, 0),
            Eis::new(1, 1),
            Eis::new(0, 1),
            Eis::new(-1, 0),
            Eis::new(-1, -1),
            Eis::new(0, -1),
        ];
        for (k, unit) in six.iter().enumerate() {
            assert_eq!(sector(*unit), *unit, "a unit is its own sector, k = {k}");
            assert_eq!(magnitude(*unit), Some(2), "a unit has size two");
            let scaled = direction_activation(unit.checked_mul(Eis::new(9, 0)).unwrap_or(Eis::ONE));
            assert_eq!(scaled, unit.checked_mul(Eis::new(18, 0)), "the size is linear");
        }
        assert_eq!(sector(Eis::ZERO), Eis::ONE, "the origin has no direction");
        assert_eq!(magnitude(Eis::ZERO), Some(0));
        // Inside one wedge the sector is the same and the size grows with the point.
        assert_eq!(sector(Eis::new(5, 1)), Eis::ONE);
        assert_eq!(sector(Eis::new(1, 5)), Eis::ROTOR);
        assert_eq!(magnitude(Eis::new(5, 1)), Some(5 + 1 + 4));
    }

    /// The shift is the caller's, so two shifts are two answers, and the zero shift is
    /// the plain quadratic `t*t + t`.
    #[test]
    fn the_shift_is_the_callers_and_it_changes_the_answer() {
        let coarse = block_with_shift(&X, &W, 0);
        let fine = block_with_shift(&X, &W, ACT_SHIFT);
        assert!(coarse.is_some() && fine.is_some());
        assert_ne!(coarse, fine, "the shift is the scale and the scale is the answer");
        let mixed = matvec_eis(&W, &X, 3, 3);
        if let (Some(z), Some(out)) = (mixed, coarse) {
            for (i, (y, x)) in out.iter().zip(X.iter()).enumerate() {
                let size = z.get(i).and_then(|p| p.norm()).unwrap_or_default();
                assert_eq!(y.a, size * size + size + x.a, "at shift zero, act is t*t + t");
            }
        }
    }
}
