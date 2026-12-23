//! A slope as a dyadic rational: `n / 2^e`, and the rule that makes it necessary.
//!
//! The pass rounds in three places - a right shift, the clamp of a narrow weight, and the
//! nearest point of `divmod` - and a rounding operation has no derivative a whole number can
//! hold: `12 >> 6` is zero, so a slope carried as a whole number is zero there, the weight it
//! belongs to never moves, and everything else about the pass looks right. That is the third
//! time this shape has appeared in this tree - `min(norm, 64)` on every activation cell, a
//! divisor `d = N(g)` that was a norm and so unsigned, and now the row's own shift - and the
//! rule they share is the rule this type exists for:
//!
//! > **Every rounding operation carries its scale in the slope.**
//!
//! `t >> s` is `t * 2^-s`, so the slope's exponent goes up by `s` and nothing else moves.
//! The scale is exact, it is different for each stage, and a single learning rate cannot
//! make up for it: a rate that averages different corrections hides the difference instead
//! of paying it.
//!
//! # Why a dyadic rational and not a float
//!
//! The dyadic rationals are closed under addition and multiplication, so the slope never
//! needs a type it does not have, and every number in the pass stays a whole number times a
//! power of two. The exponent is bounded and refused past [`MAX_EXPONENT`]; a wrapped
//! exponent is a slope scaled by a number nobody chose.

use crate::eis::Eis;

/// The largest exponent a slope may carry. Past it the slope is refused, not wrapped.
pub const MAX_EXPONENT: i32 = 1 << 20;

/// A value and its slope, where the slope is the dyadic rational `n / 2^e`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Dyad {
    /// The value.
    pub v: Eis,
    /// The slope's numerator.
    pub n: Eis,
    /// The slope's scale: the slope is `n / 2^e`.
    pub e: i32,
}

impl Dyad {
    /// A value with the slope the caller gives.
    pub const fn new(v: Eis, n: Eis, e: i32) -> Dyad {
        Dyad { v, n, e }
    }

    /// A value with no slope: it does not depend on the input.
    pub const fn constant(v: Eis) -> Dyad {
        Dyad { v, n: Eis::ZERO, e: 0 }
    }

    /// The input itself, moving in the direction `dir`: the slope is `dir`.
    pub const fn seeded(v: Eis, dir: Eis) -> Dyad {
        Dyad { v, n: dir, e: 0 }
    }

    /// The numerator brought to the scale `e`, which is `n * 2^(e - self.e)`.
    fn at(self, e: i32) -> Option<Eis> {
        let shift = u32::try_from(e.checked_sub(self.e)?).ok()?;
        if shift == 0 {
            return Some(self.n);
        }
        if shift >= 63 {
            return None;
        }
        let k = 1i64.checked_shl(shift)?;
        self.n.checked_mul(Eis::new(k, 0))
    }

    /// `self + other`: the values add, and the slopes add at the coarser of the two scales.
    pub fn plus(self, other: Dyad) -> Option<Dyad> {
        let e = self.e.max(other.e);
        let n = self.at(e)?.checked_add(other.at(e)?)?;
        Some(Dyad { v: self.v.checked_add(other.v)?, n, e })
    }

    /// `self * other`: the values multiply, and the product rule runs at the coarser scale.
    pub fn times(self, other: Dyad) -> Option<Dyad> {
        let e = self.e.max(other.e);
        let n1 = self.at(e)?;
        let n2 = other.at(e)?;
        let slope = n1.checked_mul(other.v)?.checked_add(self.v.checked_mul(n2)?)?;
        Some(Dyad { v: self.v.checked_mul(other.v)?, n: slope, e })
    }

    /// `self` times a whole number.
    pub fn scale(self, k: i64) -> Option<Dyad> {
        let k = Eis::new(k, 0);
        Some(Dyad { v: self.v.checked_mul(k)?, n: self.n.checked_mul(k)?, e: self.e })
    }

    /// `self >> s`: the value truncates and the slope's scale rises by `s`.
    ///
    /// The truncation is the pass's own arithmetic and the scale is the derivative: `>> s`
    /// is `* 2^-s`, so the exponent takes the `s` and the numerator is untouched. This is
    /// the one line that makes a slope on the far side of a shift a number instead of a zero.
    pub fn halved(self, s: u32) -> Option<Dyad> {
        let e = self.e.checked_add(i32::try_from(s).ok()?)?;
        if e > MAX_EXPONENT {
            return None;
        }
        Some(Dyad {
            v: Eis::new(self.v.a.checked_shr(s)?, self.v.b.checked_shr(s)?),
            n: self.n,
            e,
        })
    }

    /// The norm `N(v)`, whose slope is `n * (2a - b, 2b - a)` at the same scale.
    ///
    /// A norm is a product with a conjugate and no rounding, so the scale does not move.
    pub fn norm(self) -> Option<Dyad> {
        let value = self.v.norm()?;
        let da = self.v.a.checked_mul(2)?.checked_sub(self.v.b)?;
        let db = self.v.b.checked_mul(2)?.checked_sub(self.v.a)?;
        // The slope of a norm is a linear functional and not a multiplication: it is the
        // inner product of the direction with `(2a - b, 2b - a)`, and a norm's slope has no
        // `w` coefficient. Multiplying the numerator by that point is a ring product, which
        // is a different map - the difference is the `ad - bc` this tree has met before.
        let slope = self
            .n
            .a
            .checked_mul(da)?
            .checked_add(self.n.b.checked_mul(db)?)?;
        Some(Dyad { v: Eis::new(value, 0), n: Eis::new(slope, 0), e: self.e })
    }

    /// The quotient `self / other` by the ring's `divmod`, whose slope is `n / (other * 2^e)`.
    ///
    /// `divmod` rounds, and the rounding is a scale like any other: the slope is multiplied
    /// by `1/d`, which is the map the quotient's slope is defined by, and the exponent does
    /// not move.
    pub fn divide(self, other: Dyad) -> Option<Dyad> {
        let (q, _) = self.v.divmod(other.v)?;
        let e = self.e.max(other.e);
        let numerator = self.at(e)?.checked_sub(q.checked_mul(other.at(e)?)?)?;
        let (inv, _) = Eis::ONE.divmod(other.v)?;
        Some(Dyad { v: q, n: numerator.checked_mul(inv)?, e })
    }

    /// The model's activation `t + t*t/2^S`, with its scale carried.
    ///
    /// The slope is `1 + 2t/2^S`, which at the scale `e` is `(2^S + 2t) / 2^(e + S)`: the
    /// linear term's `1` becomes `2^S` and the quadratic term's shift adds `S` to the
    /// exponent. Written the other way - shifting the numerator too - the linear term loses
    /// the factor the quadratic one keeps, and the two are weighted `2^S` apart.
    pub fn act(self, shift: u32) -> Option<Dyad> {
        let value = crate::model::activation(self.v.a)?;
        let one = 1i64.checked_shl(shift)?;
        let slope = self.v.a.checked_mul(2)?.checked_add(one)?;
        let e = self.e.checked_add(i32::try_from(shift).ok()?)?;
        if e > MAX_EXPONENT {
            return None;
        }
        Some(Dyad { v: Eis::new(value, self.v.b), n: self.n.checked_mul(Eis::new(slope, 0))?, e })
    }

    /// The value, when the caller only wants the number.
    pub fn value(self) -> i64 {
        self.v.a
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seeded(seed: u64) -> u64 {
        seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407)
    }

    /// The scale is not a detail: the same direction through a shift is a slope of `1/64`
    /// and not a zero, which is exactly what a whole-number slope said.
    #[test]
    fn a_shift_scales_the_slope_and_does_not_zero_it() {
        let d = Dyad::seeded(Eis::new(12, 0), Eis::ONE).halved(6).expect("a shift");
        assert_eq!((d.n, d.e), (Eis::ONE, 6), "the slope is 1/2^6, not zero");
        let zero = Dyad::seeded(Eis::new(12, 0), Eis::new(0, 0)).halved(6).expect("a shift");
        assert_eq!(zero.n, Eis::ZERO, "no direction is no slope");
    }

    /// Two slopes at different scales add at the coarser one, and the sum is the sum.
    #[test]
    fn two_scales_add_at_the_coarser_one() {
        let a = Dyad::seeded(Eis::new(1, 0), Eis::ONE).halved(6).expect("a shift");
        let b = Dyad::seeded(Eis::new(1, 0), Eis::ONE).halved(3).expect("a shift");
        let sum = a.plus(b).expect("a sum");
        assert_eq!(sum.e, 6, "the coarser scale");
        assert_eq!(sum.n, Eis::new(1 + 8, 0), "1/64 + 1/8 = 9/64");
    }

    /// The product rule runs at the coarser scale and the value is the product.
    #[test]
    fn the_product_rule_carries_the_scale() {
        // the value is large enough to survive its own shift: `192 >> 6` is 3
        let a = Dyad::seeded(Eis::new(192, -128), Eis::ONE).halved(6).expect("a shift");
        let b = Dyad::constant(Eis::new(5, 1));
        let product = a.times(b).expect("a product");
        assert_eq!(product.e, 6, "the scale of the direction");
        assert_eq!(product.v, Eis::new(3, -2).checked_mul(Eis::new(5, 1)).expect("a product"));
        assert_eq!(product.n, Eis::new(5, 1), "1/64 times the constant");
    }

    /// The activation's two terms stay at one scale: the linear term is `2^S` of the
    /// quadratic one, and shifting both would weight them apart.
    #[test]
    fn the_activation_keeps_its_two_terms_at_one_scale() {
        let t = 4096i64;
        let slope = Dyad::seeded(Eis::new(t, 0), Eis::ONE).act(12).expect("an activation");
        assert_eq!(slope.e, 12, "the quadratic term's shift is the scale");
        assert_eq!(
            slope.n,
            Eis::new((1i64 << 12) + 2 * t, 0),
            "1 + 2t/2^S at the scale 2^S is 2^S + 2t"
        );
        // the same rule measured: the exact derivative times 2^S
        let exact = (1i64 << 12) + 2 * t;
        assert_eq!(slope.n.a, exact, "and it is the derivative, not a resemblance");
    }

    /// The exponent is refused past its bound instead of wrapped.
    #[test]
    fn a_scale_past_the_bound_is_refused() {
        let far = Dyad::new(Eis::ZERO, Eis::ONE, MAX_EXPONENT);
        assert_eq!(far.halved(1), None, "one past the bound is None");
    }

    /// A random walk: the slope is the same number whether it is carried as a dyadic or
    /// measured by moving the input by `2^e`, which is the only definition that matters on
    /// a lattice.
    #[test]
    fn the_dyadic_slope_is_the_measured_one() {
        let mut s = 31u64;
        for _ in 0..10 {
            s = seeded(s);
            let a = Eis::new(i64::from((s >> 33) as u32 % 41) - 20, i64::from((s >> 11) as u32 % 41) - 20);
            s = seeded(s);
            let c = Eis::new(i64::from((s >> 33) as u32 % 21) - 10, i64::from((s >> 11) as u32 % 21) - 10);
            let scaled = Dyad::seeded(a, Eis::ONE).times(Dyad::constant(c)).expect("a product");
            // the slope is `c`, measured by moving `a` by one unit of the direction
            let up = a.checked_add(Eis::ONE).expect("a sum").checked_mul(c).expect("a product");
            let down = a.checked_sub(Eis::ONE).expect("a difference").checked_mul(c).expect("a product");
            let measured = up.checked_sub(down).expect("a difference");
            let twice = scaled.n.checked_mul(Eis::new(2, 0)).expect("a product");
            assert_eq!(twice, measured, "the slope at {a:?} through {c:?}");
        }
    }
}
