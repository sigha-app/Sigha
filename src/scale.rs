//! A number carried as `n / 2^k`: the scale is in the number and not in a rounding.
//!
//! The pass has one place it cannot avoid a quotient - the attention divides `num` by `den`
//! once per position - and that division is a step: the loss along a weight of `wq` jumps by
//! two hundred thousand and comes back, where the loss along a weight of `wd` is an arithmetic
//! progression. A step in the middle of a pass is a pass that is not differentiable there.
//!
//! So the quotient is not taken. Every number is a whole number and the power of two it is
//! read at: a product multiplies the numerators and adds the exponents, a sum brings the two
//! to one exponent, and a division by a whole number `d` is `k += bits(d)` with the numerator
//! left alone - a shift in the scale and not a rounding in the number. The one rounding left
//! is at the readout, where a number has to be a number.
//!
//! # Where bits are lost, and it is one place
//!
//! A sum brings the coarser term up to the finer exponent. When that shift does not fit the
//! numerator, the two are brought down to the coarser exponent instead and the finer term
//! loses its low bits: at most one unit of the coarser scale, and counted.

use crate::eis::Eis;

/// How many bits a division that is not by a power of two is carried at.
pub const PRECISION: u32 = 62;

/// A number carried as `n / 2^k`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Scale {
    /// The numerator.
    pub n: i128,
    /// The exponent: the number is `n / 2^k`.
    pub k: i32,
}

impl Scale {
    /// The zero.
    pub const ZERO: Scale = Scale { n: 0, k: 0 };

    /// A whole number.
    pub const fn whole(n: i128) -> Scale {
        Scale { n, k: 0 }
    }

    /// n shifted left by by, or None when the shift would lose a bit.
    ///
    /// checked_shl refuses a shift past the width and says nothing about the value, so a
    /// numerator shifted past its own width wraps and the sum that follows is a different
    /// number. This asks the round trip.
    fn up(n: i128, by: u32) -> Option<i128> {
        let shifted = n.checked_shl(by)?;
        if shifted.checked_shr(by) == Some(n) { Some(shifted) } else { None }
    }
    /// How many bits a whole number takes, which is what dividing by it costs the scale.
    pub fn bits(n: i128) -> i32 {
        let mut v = n.unsigned_abs();
        let mut bits = 0i32;
        while v > 0 {
            v >>= 1;
            bits += 1;
        }
        bits
    }

    /// `self * other`: the numerators multiply and the exponents add.
    pub fn times(self, other: Scale) -> Option<Scale> {
        Some(Scale { n: self.n.checked_mul(other.n)?, k: self.k.checked_add(other.k)? })
    }

    /// `self + other`, at one exponent.
    pub fn plus(self, other: Scale) -> Option<Scale> {
        let mut lost = 0usize;
        self.plus_counted(other, &mut lost)
    }

    /// `self + other`, counting the sums that had to drop low bits.
    pub fn plus_counted(self, other: Scale, lost: &mut usize) -> Option<Scale> {
        let k = self.k.max(other.k);
        let bring = |s: Scale| -> Option<i128> {
            let by = u32::try_from(k.checked_sub(s.k)?).ok()?;
            Scale::up(s.n, by)
        };
        if let (Some(a), Some(b)) = (bring(self), bring(other)) {
            return Some(Scale { n: a.checked_add(b)?, k });
        }
        let k = self.k.min(other.k);
        let down = |s: Scale| -> Option<i128> {
            let by = u32::try_from(s.k.checked_sub(k)?).ok()?;
            s.n.checked_shr(by)
        };
        *lost += 1;
        Some(Scale { n: down(self)?.checked_add(down(other)?)?, k })
    }

    /// `self` with the exponent raised by `by`: the same number, coarser.
    pub fn coarser(self, by: i32) -> Option<Scale> {
        Some(Scale { n: self.n, k: self.k.checked_add(by)? })
    }

    /// `self / d` for a whole `d`: a shift in the scale and not a rounding in the number.
    pub fn over(self, d: i128) -> Option<Scale> {
        if d == 0 {
            return None;
        }
        if d.unsigned_abs().is_power_of_two() {
            return self.coarser(Self::bits(d) - 1);
        }
        let up = Scale::up(self.n, PRECISION)?;
        Some(Scale { n: up.checked_div(d)?, k: self.k.checked_add(PRECISION as i32)? })
    }
    /// The number as a whole one, rounded to the nearest - the one rounding in the pass.
    pub fn rounded(self) -> Option<i128> {
        if self.k <= 0 {
            return self.n.checked_shl(u32::try_from(-self.k).ok()?);
        }
        let by = u32::try_from(self.k).ok()?;
        if by >= 127 {
            return Some(0);
        }
        let half = 1i128.checked_shl(by - 1)?;
        let biased =
            if self.n < 0 { self.n.checked_sub(half)? } else { self.n.checked_add(half)? };
        biased.checked_shr(by)
    }
}

impl PartialOrd for Scale {
    fn partial_cmp(&self, other: &Scale) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Scale {
    /// The order of the numbers, and not of the pairs: `1/2` is below `3/4` whatever the
    /// numerators say. The two are brought to one exponent the way [`Scale::plus`] does.
    fn cmp(&self, other: &Scale) -> core::cmp::Ordering {
        let k = self.k.max(other.k);
        let bring = |s: &Scale| -> Option<i128> { Scale::up(s.n, u32::try_from(k - s.k).ok()?) };
        match (bring(self), bring(other)) {
            (Some(a), Some(b)) => a.cmp(&b),
            _ => {
                let k = self.k.min(other.k);
                let down = |s: &Scale| -> i128 { s.n >> u32::try_from(s.k - k).unwrap_or(0) };
                down(self).cmp(&down(other))
            }
        }
    }
}

/// A point of the ring carried at a scale: two numbers, one exponent each.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ScalePoint {
    /// The `1` coordinate.
    pub a: Scale,
    /// The `w` coordinate.
    pub b: Scale,
}

impl ScalePoint {
    /// A point of the ring at the scale zero.
    pub const fn whole(p: Eis) -> ScalePoint {
        ScalePoint { a: Scale::whole(p.a as i128), b: Scale::whole(p.b as i128) }
    }

    /// `self * c` for a point of the ring `c`, which is the ring's product.
    /// The conjugate: conj is linear, so a point conjugates as a value does.
    pub fn conj(self) -> Option<ScalePoint> {
        let minus = Scale::whole(-1);
        Some(ScalePoint { a: self.a.plus(self.b.times(minus)?)?, b: self.b.times(minus)? })
    }

    /// self + other.
    pub fn plus(self, other: ScalePoint) -> Option<ScalePoint> {
        Some(ScalePoint { a: self.a.plus(other.a)?, b: self.b.plus(other.b)? })
    }

    /// The norm N(v) = v * conj(v), which is a real number.
    pub fn norm(self) -> Option<Scale> {
        let both = self.times(self.conj()?.whole_ring()?)?;
        Some(both.a)
    }

    /// The point of the ring this is, when both coordinates are whole numbers.
    pub fn whole_ring(self) -> Option<Eis> {
        Some(Eis::new(i64::try_from(self.a.n).ok()?, i64::try_from(self.b.n).ok()?))
    }

    pub fn times(self, c: Eis) -> Option<ScalePoint> {
        let ca = Scale::whole(i128::from(c.a));
        let cb = Scale::whole(i128::from(c.b));
        let minus = Scale::whole(-1);
        Some(ScalePoint {
            a: self.a.times(ca)?.plus(self.b.times(cb)?.times(minus)?)?,
            b: self.a.times(cb)?.plus(self.b.times(ca)?)?.plus(self.b.times(cb)?.times(minus)?)?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The product is the product of the numbers: `(3/4) * (2/1)` is `6/4`, and the scale
    /// says so without a division.
    #[test]
    fn a_product_adds_the_exponents() {
        let a = Scale { n: 3, k: 2 };
        let b = Scale { n: 2, k: 0 };
        let p = a.times(b).expect("a product");
        assert_eq!((p.n, p.k), (6, 2), "the numerators multiply, the exponents add");
        assert_eq!(p.rounded(), Some(2), "six quarters is one and a half, rounded to two");
    }

    /// A sum brings the two to the finer exponent and is exact there.
    #[test]
    fn a_sum_is_exact_at_the_finer_exponent() {
        let a = Scale { n: 1, k: 2 };
        let b = Scale { n: 1, k: 0 };
        let mut lost = 0usize;
        let s = a.plus_counted(b, &mut lost).expect("a sum");
        assert_eq!((s.n, s.k), (5, 2), "one quarter and one is five quarters");
        assert_eq!(lost, 0, "nothing was dropped");
    }

    /// A sum that cannot be brought up drops the low bits and says so.
    #[test]
    fn a_sum_that_cannot_be_brought_up_counts_the_bits_it_drops() {
        let a = Scale { n: i128::MAX, k: 0 };
        let b = Scale { n: 1, k: 40 };
        let mut lost = 0usize;
        let s = a.plus_counted(b, &mut lost).expect("a sum");
        assert_eq!(lost, 1, "the shift did not fit and the sum was taken coarser");
        assert_eq!(s.k, 0, "the coarser of the two");
    }

    /// A division by a whole number is a shift in the scale: `1/3` is `1/2^2` and not a zero.
    #[test]
    fn a_division_moves_the_scale_and_does_not_round() {
        let one = Scale::whole(1);
        let third = one.over(3).expect("a division");
        assert_eq!(third.k, 62, "carried at the scale a division is carried at");
        assert_eq!(third.rounded(), Some(0), "and it reads as zero only when it is read");
        let big = Scale::whole(1 << 20).over(1 << 10).expect("a division");
        assert_eq!(big.rounded(), Some(1 << 10), "a division that is exact stays exact");
    }

    /// The order is the order of the numbers and not of the pairs.
    #[test]
    fn the_order_is_the_numbers() {
        let half = Scale { n: 1, k: 1 };
        let three_quarters = Scale { n: 3, k: 2 };
        assert!(half < three_quarters, "a half is below three quarters");
        assert!(Scale::whole(-1) < Scale::ZERO, "and the sign is the sign");
        assert_eq!(Scale { n: 4, k: 2 }.cmp(&Scale::whole(1)), core::cmp::Ordering::Equal, "one is one");
    }

    /// The rounding is the nearest whole number, both ways.
    #[test]
    fn the_rounding_is_to_the_nearest() {
        assert_eq!(Scale { n: 5, k: 1 }.rounded(), Some(3), "two and a half rounds to three");
        assert_eq!(Scale { n: -5, k: 1 }.rounded(), Some(-3), "and its negation");
        assert_eq!(Scale { n: 4, k: 1 }.rounded(), Some(2), "exact stays exact");
    }

    /// A point of the ring multiplies as the ring multiplies.
    #[test]
    fn a_point_multiplies_as_the_ring_multiplies() {
        let p = Eis::new(3, -2);
        let c = Eis::new(1, 1);
        let product = ScalePoint::whole(p).times(c).expect("a product");
        let want = p.checked_mul(c).expect("a product");
        assert_eq!(product.a.rounded(), Some(i128::from(want.a)));
        assert_eq!(product.b.rounded(), Some(i128::from(want.b)));
    }

    /// The conjugate, the sum and the norm are the ring operations.
    #[test]
    fn a_points_conjugate_and_norm_are_the_rings() {
        let p = Eis::new(3, -5);
        let conj = ScalePoint::whole(p).conj().expect("a conjugate");
        assert_eq!(conj.whole_ring(), p.conj(), "the conjugate of a whole point is the rings");
        let sum = ScalePoint::whole(p).plus(ScalePoint::whole(Eis::new(1, 1))).expect("a sum");
        assert_eq!(sum.whole_ring(), p.checked_add(Eis::new(1, 1)), "and the sum is the rings");
        let norm = ScalePoint::whole(p).norm().and_then(|s| s.rounded());
        assert_eq!(norm, p.norm().map(i128::from), "and the norm is the size");
    }
}
