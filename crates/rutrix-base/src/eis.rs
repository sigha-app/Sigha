//! The Eisenstein integers: `a + b*w` with `w*w = -1 - w`, and `a`, `b` whole numbers.
//!
//! Why this ring: it is the smallest one that closes under the multiplication the model
//! needs without a division, so a product of two elements is an element and no rounding
//! enters anywhere. `w` is a primitive cube root of unity, `w^3 = 1`, and the two
//! relations this file uses are `w*w = -1 - w` and `conj(w) = -1 - w`.
//!
//! Overflow is decided here and not left to the compiler: every product is computed in
//! `i128` and converted back with `i64::try_from`, so a product that does not fit is
//! `None` and never a wrapped number. In release the compiler does not check overflow,
//! and a wrapped coefficient in this ring is a wrong answer that looks like a right one.

/// An element `a + b*w` of the Eisenstein integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Eis {
    pub a: i64,
    pub b: i64,
}

impl Eis {
    pub const ZERO: Eis = Eis { a: 0, b: 0 };
    pub const ONE: Eis = Eis { a: 1, b: 0 };
    /// `w` itself.
    pub const W: Eis = Eis { a: 0, b: 1 };

    pub const fn new(a: i64, b: i64) -> Self {
        Eis { a, b }
    }

    pub const fn add(self, other: Eis) -> Eis {
        Eis { a: self.a + other.a, b: self.b + other.b }
    }

    pub const fn sub(self, other: Eis) -> Eis {
        Eis { a: self.a - other.a, b: self.b - other.b }
    }

    /// `(a1 + a2 w)(b1 + b2 w) = (a1 b1 - a2 b2) + (a1 b2 + a2 b1 - a2 b2) w`.
    ///
    /// `None` when a coefficient does not fit in `i64`, checked in `i128`.
    pub fn checked_mul(self, other: Eis) -> Option<Eis> {
        let (a1, a2) = (i128::from(self.a), i128::from(self.b));
        let (b1, b2) = (i128::from(other.a), i128::from(other.b));
        let real = a1 * b1 - a2 * b2;
        let imag = a1 * b2 + a2 * b1 - a2 * b2;
        Some(Eis { a: i64::try_from(real).ok()?, b: i64::try_from(imag).ok()? })
    }

    /// The conjugate `a + b w -> a + b w^2`, which is `(a - b) - b w`.
    pub const fn conj(self) -> Eis {
        Eis { a: self.a - self.b, b: -self.b }
    }

    /// The norm `a^2 - a b + b^2`, the product with the conjugate.
    ///
    /// A norm is a whole number and it is multiplicative, which is what the determinant
    /// test in `matmul` leans on.
    pub fn norm(self) -> Option<i64> {
        let (a, b) = (i128::from(self.a), i128::from(self.b));
        i64::try_from(a * a - a * b + b * b).ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn w_squared_is_minus_one_minus_w() {
        let w2 = Eis::W.checked_mul(Eis::W);
        assert_eq!(w2, Some(Eis::new(-1, -1)));
    }

    #[test]
    fn multiplication_is_commutative() {
        let x = Eis::new(3, -5);
        let y = Eis::new(-2, 7);
        assert_eq!(x.checked_mul(y), y.checked_mul(x));
    }

    #[test]
    fn one_is_the_identity() {
        let x = Eis::new(-9, 4);
        assert_eq!(x.checked_mul(Eis::ONE), Some(x));
    }

    #[test]
    fn the_norm_is_multiplicative() {
        let x = Eis::new(3, -5);
        let y = Eis::new(-2, 7);
        let (nx, ny) = (x.norm(), y.norm());
        let nxy = x.checked_mul(y).and_then(Eis::norm);
        assert_eq!(nx.zip(ny).map(|(a, b)| a * b), nxy);
    }

    #[test]
    fn a_product_that_does_not_fit_is_none_and_not_a_wrapped_number() {
        let big = Eis::new(i64::MAX, i64::MAX);
        assert_eq!(big.checked_mul(big), None);
    }
}
