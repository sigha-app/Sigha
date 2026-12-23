//! One block: `y = act(norm(W * x)) + x`, over the ring and with no float.
//!
//! The shape is the one a transformer's feed-forward has, written where the arithmetic
//! is exact: the state is a vector of points of `Z[w]`, `W` is a square matrix of them,
//! the product is the row-by-row one below, the size is [`Eis::norm`], and the activation is
//! [`ops::act`] - `t*t + t` at the caller's shift. The residual is the addition, which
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
//! The activation's shift is the caller's: `ops::act(t, shift)` is `(t*t >> shift) + t`,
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
//! # What the block promises
//!
//! The dimension is preserved: `n` in, `n` out, with `W` an `n x n` matrix. `None` when
//! `W` is not `n*n`, or when a product, a sum or the residual leaves `i64` - every step
//! the block takes itself is checked. [`ops::act`] is plain `i64` arithmetic by its own
//! contract (`(t*t >> shift) + t`), so the shift is the parameter that decides whether a
//! stream's norms fit it. A block that could not finish is not a block that returned zeros.

use rutrix_base::eis::Eis;

use crate::ops;

/// The shift the activation runs at by default.
///
/// `ops::act(t, 6)` is `t + t*t/64`: at the coordinates the model's embedding writes
/// (tens, not thousands) the linear term leads and the quadratic one bends it, and the
/// answer stays inside `i64` for every stream this tree runs. A stream with a different
/// unit passes its own shift to [`block_with_shift`].
pub const ACT_SHIFT: u32 = 6;

/// The block at the default shift: `y = act(norm(W * x)) + x`.
///
/// `x` is the state, `weights` is `W` row-major and `n*n` for `n = x.len()`.
pub fn block(x: &[Eis], weights: &[Eis]) -> Option<Vec<Eis>> {
    block_with_shift(x, weights, ACT_SHIFT)
}

/// `W * x`: the matrix times the state.
///
/// `matmul_eis` multiplies two square matrices, and a state is a vector, so this is the
/// row-by-row form of the same product rather than a second product: row `r` of `W`
/// against the whole state, one ring multiplication and one ring addition at a time.
///
/// `None` when `weights` is not `n*n`, and when a product or a sum leaves `i64`.
fn apply(x: &[Eis], weights: &[Eis]) -> Option<Vec<Eis>> {
    let n = x.len();
    if n == 0 || weights.len() != n.checked_mul(n)? {
        return None;
    }
    let mut out = Vec::new();
    for row in 0..n {
        let mut acc = Eis::ZERO;
        for (column, carried) in x.iter().enumerate() {
            let weight = *weights.get(row.checked_mul(n)?.checked_add(column)?)?;
            acc = acc.checked_add(carried.checked_mul(weight)?)?;
        }
        out.push(acc);
    }
    Some(out)
}

/// The block at a caller's shift.
///
/// `None` when `x` is empty, when `weights` is not `n*n`, and when a stage this
/// function owns refuses: the product leaves `i64`, or the residual's sum does. There is
/// no partial answer.
pub fn block_with_shift(x: &[Eis], weights: &[Eis], shift: u32) -> Option<Vec<Eis>> {
    let mixed = apply(x, weights)?;
    let mut out = Vec::new();
    for (z, carried) in mixed.iter().zip(x.iter()) {
        let size = z.norm()?;
        let fired = ops::act(size, shift);
        out.push(Eis::new(fired, 0).checked_add(*carried)?);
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
        assert_eq!(block(&zero, &W), Some(zero.to_vec()));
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
            let mixed = apply(&X, &W);
            assert!(mixed.is_some());
            for (i, (y, x)) in out.iter().zip(X.iter()).enumerate() {
                let z = mixed.as_ref().and_then(|m| m.get(i).copied());
                let fired = z.and_then(Eis::norm).map(|n| ops::act(n, ACT_SHIFT));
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

    /// The shift is the caller's, so two shifts are two answers, and the zero shift is
    /// the plain quadratic `t*t + t`.
    #[test]
    fn the_shift_is_the_callers_and_it_changes_the_answer() {
        let coarse = block_with_shift(&X, &W, 0);
        let fine = block_with_shift(&X, &W, ACT_SHIFT);
        assert!(coarse.is_some() && fine.is_some());
        assert_ne!(coarse, fine, "the shift is the scale and the scale is the answer");
        let mixed = apply(&X, &W);
        if let (Some(z), Some(out)) = (mixed, coarse) {
            for (i, (y, x)) in out.iter().zip(X.iter()).enumerate() {
                let size = z.get(i).and_then(|p| p.norm()).unwrap_or_default();
                assert_eq!(y.a, size * size + size + x.a, "at shift zero, act is t*t + t");
            }
        }
    }
}
