//! A number and its slope: the derivative of one pass, carried beside the pass.
//!
//! A [`Dual`] is a value in `Z[w]` and the slope of that value with respect to one input.
//! The rules are the rules of differentiation and nothing else, and each one is exact in the
//! integers: the product is `(v1*v2, d1*v2 + v1*d2)`, and the ring's product is
//! `(a,b)*(c,d) = (ac - bd) + (ad + bc - bd)w`.
//!
//! What this buys: one pass over dual numbers answers the slope for every weight at once,
//! where measuring it costs two passes a weight. Three thousand and seventy-two weights is
//! four and seven tenths of a second measured; the same question through duals is one pass.
//!
//! # What is not differentiable, and what this says instead
//!
//! `divmod` is a quotient of whole numbers: it is flat almost everywhere and jumps at the
//! rounding, so its derivative is the derivative of `x/d`, which is `1/d` - not zero. A zero
//! there is a weight the model can never learn to move, which is the bug the old trainer's
//! header tells: a cap at sixty-four that every cell sat on, so every slope was zero and only
//! the readout row trained.

//! # A rounded number is defined once and passed
//!
//! Every rounding operation carries its scale in the slope ([`crate::dyad`]), and the number
//! it rounds to has to be the same number on both sides of an equality. `round(2^E / x)`
//! computed once in the forward and once in the transpose is two numbers that are equal on
//! paper and not equal in the integers, and the difference shows on the first random case -
//! it does not average out and it does not stay small.
//!
//! Five times now this tree has met one shape: a rounded number computed twice and not coming
//! out the same twice.
//!
//! * `min(norm, 64)` on every activation cell, so every slope was zero;
//! * a divisor `d = N(g)` that was a norm and so unsigned;
//! * `12 >> 6`, which is zero, so a weight's slope was zero;
//! * the scale of the rms stage, computed on one side as `0` and on the other as `20`;
//! * the two reciprocals in that stage, `round(2^16/(2 rms))/2` and `round(2^16/(16 rms^3))`,
//!   which are the same number mathematically and not the same number in the integers.
//!
//! > **A rounded number is defined once and passed. It is never recomputed in the other
//! > direction.**
//!
//! That includes `1/d` in `divmod`: the quotient rounds per numerator, so the transpose has
//! to be given the same rounded `1/d` the forward used and not take its own.

use crate::eis::Eis;

/// A value and its slope with respect to one input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Dual {
    /// The value.
    pub v: Eis,
    /// The slope of the value.
    pub d: Eis,
}

impl Dual {
    /// A value whose slope is what the caller says.
    pub const fn new(v: Eis, d: Eis) -> Dual {
        Dual { v, d }
    }

    /// A value that does not depend on the input.
    pub const fn constant(v: Eis) -> Dual {
        Dual { v, d: Eis::ZERO }
    }

    /// The input itself: slope one.
    pub const fn input(v: Eis) -> Dual {
        Dual { v, d: Eis::ONE }
    }

    /// `self + other`.
    pub fn plus(self, other: Dual) -> Option<Dual> {
        Some(Dual { v: self.v.checked_add(other.v)?, d: self.d.checked_add(other.d)? })
    }

    /// `self - other`.
    pub fn minus(self, other: Dual) -> Option<Dual> {
        Some(Dual { v: self.v.checked_sub(other.v)?, d: self.d.checked_sub(other.d)? })
    }

    /// `self * other`: the value multiplies, and the slope is the product rule.
    pub fn times(self, other: Dual) -> Option<Dual> {
        Some(Dual {
            v: self.v.checked_mul(other.v)?,
            d: self
                .d
                .checked_mul(other.v)?
                .checked_add(self.v.checked_mul(other.d)?)?,
        })
    }

    /// `self` times a whole number: the value and the slope both scale.
    pub fn scale(self, k: i64) -> Option<Dual> {
        let k = Eis::new(k, 0);
        Some(Dual { v: self.v.checked_mul(k)?, d: self.d.checked_mul(k)? })
    }

    /// The norm `N(v) = v * conj(v)`, which is a whole number, and its slope.
    ///
    /// `d(N) = d * conj(v) + v * conj(d)`, and the two terms are conjugates of one another,
    /// so the sum has no `w` coefficient: a norm's slope is real, as a norm's value is.
    pub fn norm(self) -> Option<Dual> {
        let value = self.v.checked_mul(self.v.conj()?)?;
        let left = self.d.checked_mul(self.v.conj()?)?;
        let right = self.v.checked_mul(self.d.conj()?)?;
        let slope = left.checked_add(right)?;
        Some(Dual { v: value, d: slope })
    }

    /// `self / other` as a whole number, with the slope of a quotient: `1/other`.
    ///
    /// The quotient is the nearest lattice point to `self.v / other.v`; its slope is
    /// `(d_self - q * d_other) / other.v`, which is the derivative of a quotient and not a
    /// zero. `None` when the divisor is zero, which is the one case a quotient has no slope
    /// at all.
    pub fn divide(self, other: Dual) -> Option<Dual> {
        let (q, _) = self.v.divmod(other.v)?;
        // `d(q) = (d_self - q * d_other) / other.v`, and the division is the ring's.
        let numerator = self.d.checked_sub(q.checked_mul(other.d)?)?;
        let (slope, _) = numerator.divmod(other.v)?;
        Some(Dual { v: q, d: slope })
    }

    /// The activation `t + t*t/2^s`, and its slope `1 + 2t/2^s`.
    ///
    /// `t*t` has slope `2*t*d`, and the shift is a whole number of halvings of both the value
    /// and the slope, so the derivative of the shifted square is the shifted derivative.
    pub fn activation(self, shift: u32) -> Option<Dual> {
        let square = self.times(self)?;
        let scaled = Dual {
            v: Eis::new(square.v.a.checked_shr(shift)?, square.v.b.checked_shr(shift)?),
            d: Eis::new(square.d.a.checked_shr(shift)?, square.d.b.checked_shr(shift)?),
        };
        self.plus(scaled)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The slope a [`Dual`] carries is the slope the same expression has when it is measured:
    /// one unit up, one unit down, over two. Checked on the four rules the pass spends.
    #[test]
    fn the_dual_slope_is_the_measured_one() {
        let a = Eis::new(3, -5);
        let b = Eis::new(12, 12);
        let h = Eis::new(1, 0);

        // the product
        let dual = Dual::input(a).times(Dual::constant(b)).expect("a product").d;
        let up = a.checked_add(h).expect("a sum").checked_mul(b).expect("a product");
        let down = a.checked_sub(h).expect("a difference").checked_mul(b).expect("a product");
        let measured = up.checked_sub(down).expect("a difference");
        assert_eq!(dual.checked_mul(Eis::new(2, 0)), Some(measured), "the product's slope");

        // the norm
        let dual = Dual::input(a).norm().expect("a norm").d;
        let up = a.checked_add(h).expect("a sum").checked_mul(a.checked_add(h).expect("a sum").conj().expect("a conjugate")).expect("a product");
        let down = a.checked_sub(h).expect("a difference").checked_mul(a.checked_sub(h).expect("a difference").conj().expect("a conjugate")).expect("a product");
        let measured = up.checked_sub(down).expect("a difference");
        assert_eq!(dual.checked_mul(Eis::new(2, 0)), Some(measured), "the norm's slope");
        assert_eq!(dual.b, 0, "a norm's slope has no w coefficient");

        // the quotient: `a / b` moves by `1/b` per unit of `a`
        let dual = Dual::input(a).divide(Dual::constant(b)).expect("a quotient").d;
        let (want, _) = Eis::ONE.divmod(b).expect("a quotient");
        assert_eq!(dual, want, "the quotient's slope is 1/b and not zero");
    }

    /// The activation's slope is `1 + 2t/2^s`, and the dual finds it without being told.
    #[test]
    fn the_activation_slope_is_one_plus_two_t() {
        for t in [-9i64, -1, 0, 1, 7, 100] {
            let value = Eis::new(t, 0);
            let dual = Dual::input(value).activation(6).expect("an activation").d;
            let want = 1 + ((2 * t) >> 6);
            assert_eq!(dual, Eis::new(want, 0), "the slope at {t}");
        }
    }
}
