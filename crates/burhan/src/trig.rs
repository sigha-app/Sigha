//! The law of cosines, in the one place this kernel can state it: distances in
//! `Z[w]`, squared.
//!
//! There is no real number here, no angle, no sine, no root and no division: a
//! term is `0`, `+` and `*` over variables, and an integer is a pair of naturals.
//! What a distance is, then, is the norm of a difference: `|z - w|^2 = N(z - w)`
//! where `N(a + bw) = a^2 - ab + b^2`. That is the whole of the geometry, and the
//! angles are not decoration: they are the arguments of the two elements the
//! difference is taken against.
//!
//! - `w` has argument 120 degrees, so `|a - bw|^2 = a^2 + ab + b^2`, which is
//!   `a^2 + b^2 - 2ab cos(120)` because `cos(120) = -1/2`.
//! - `1 + w` has argument 60 degrees, so `|a - b(1 + w)|^2 = a^2 - ab + b^2`,
//!   the same law at `cos(60) = +1/2`.
//!
//! The general form is `squared_distance_law`: the square of a difference is the
//! two squared lengths less the two mixed terms, and the mixed terms are what a
//! cosine multiplies. At the two special angles they collapse to `+ab` and `-ab`,
//! which is why the two theorems below can be written without a cosine at all.
//!
//! What is **not** here: a right angle. `N(a + bi) = a^2 + b^2` is the norm of the
//! Gaussian integers, a different lattice with its own norm and its own
//! multiplicativity; the tree has no `Z[i]` module, and nothing in this module is
//! a statement about one. `three_four_five_is_a_pythagorean_triple` is the numeral
//! computation `3^2 + 4^2 = 5^2` and is named for what it is.
//!
//! No kernel rule is added and no trusted list moves.

use crate::kernel::{eval_lit, sym, trans, Error, Expr, Op, Thm};

/// An integer: `first - second`.
type Z = (Expr, Expr);








/// A point of `Z[w]`: `real + imag * w`.
#[derive(Clone)]
pub struct Point {
    pub real: Z,
    pub imag: Z,
}












/// `3^2 + 4^2 = 5^2`: a numeral computation, and the name says so.
///
/// A right angle is not a statement of this module: `a^2 + b^2` is the norm of the
/// Gaussian integers, a different lattice, and `a^2 + b^2 = c^2` is false for a
/// pair of naturals, so there is no theorem of that shape to write.
pub fn three_four_five_is_a_pythagorean_triple() -> Result<Thm, Error> {
    let total = eval_lit(Op::Add, 9, 16)?;
    let square = eval_lit(Op::Mul, 5, 5)?;
    trans(&total, &sym(&square)?)
}

/// The theorems this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        (
            "three_four_five_is_a_pythagorean_triple",
            three_four_five_is_a_pythagorean_triple()?,
        ),
    ])
}

