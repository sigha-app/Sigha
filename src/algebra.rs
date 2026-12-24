//! The algebra the model is built on: an Eisenstein integer with a value and an epsilon.
//!
//! ```text
//! Dual { v: Eis, e: Eis }        a + b * eps,   eps * eps = 0
//! ```
//!
//! Nothing is split: `v` keeps its whole width and `e` sits beside it as the increment, so no
//! coordinate is ever cut to make room for another. Every operation is whole-numbered - no
//! float, no division, no rounding - and every one answers `None` rather than wrap.
//!
//! The ring is [`crate::eis`]: `a + b*w` with `w*w = -1 - w`, and a point's third coordinate is
//! `-a - b`. A weight's coordinate is six bits, `-31 ..= 31`.
//!
//! The four laws this file proves are the four the model rests on.

use std::cmp::Ordering;

use crate::eis::Eis;

/// The largest coordinate a weight carries: six bits, signed.
pub const QMAX: i64 = 31;

/// A number and its epsilon: `v + e * eps`, with `eps * eps = 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Dual {
    /// The value.
    pub v: Eis,
    /// The epsilon's coefficient.
    pub e: Eis,
}

impl Dual {
    /// The zero.
    pub const ZERO: Dual = Dual { v: Eis::ZERO, e: Eis::ZERO };
    /// The one: `1 + 0 * eps`.
    pub const ONE: Dual = Dual { v: Eis::ONE, e: Eis::ZERO };
    /// The epsilon itself, whose square is zero.
    pub const EPS: Dual = Dual { v: Eis::ZERO, e: Eis::ONE };

    /// A number from its two parts.
    pub const fn new(v: Eis, e: Eis) -> Dual {
        Dual { v, e }
    }

    /// A number with no epsilon.
    pub const fn value(v: Eis) -> Dual {
        Dual { v, e: Eis::ZERO }
    }

    /// The sum.
    pub fn plus(self, other: Dual) -> Option<Dual> {
        Some(Dual { v: self.v.checked_add(other.v)?, e: self.e.checked_add(other.e)? })
    }

    /// The difference, which is the sum of the negation.
    pub fn minus(self, other: Dual) -> Option<Dual> {
        Some(Dual { v: self.v.checked_sub(other.v)?, e: self.e.checked_sub(other.e)? })
    }

    /// The negation: every coordinate changes sign, the third `-a - b` included.
    pub fn negated(self) -> Option<Dual> {
        Some(Dual { v: self.v.checked_neg()?, e: self.e.checked_neg()? })
    }

    /// The product: `(a + b eps)(c + d eps) = a c + (a d + b c) eps`.
    pub fn times(self, other: Dual) -> Option<Dual> {
        let ac = self.v.checked_mul(other.v)?;
        let ad = self.v.checked_mul(other.e)?;
        let bc = self.e.checked_mul(other.v)?;
        Some(Dual { v: ac, e: ad.checked_add(bc)? })
    }

    /// The norm and its derivative in the pair:
    ///
    /// ```text
    /// N = (a0^2 - a0 b0 + b0^2) + (2 a0 a1 - a0 b1 - a1 b0 + 2 b0 b1) eps
    /// ```
    ///
    /// The answer is a size, so it sits on the real axis: the first coordinate carries it and
    /// the second is zero.
    pub fn norm(self) -> Option<Dual> {
        let (a0, b0) = (self.v.a, self.v.b);
        let (a1, b1) = (self.e.a, self.e.b);
        let value = a0
            .checked_mul(a0)?
            .checked_sub(a0.checked_mul(b0)?)?
            .checked_add(b0.checked_mul(b0)?)?;
        let eps = a0
            .checked_mul(a1)?
            .checked_mul(2)?
            .checked_sub(a0.checked_mul(b1)?)?
            .checked_sub(a1.checked_mul(b0)?)?
            .checked_add(b0.checked_mul(b1)?.checked_mul(2)?)?;
        Some(Dual { v: Eis::new(value, 0), e: Eis::new(eps, 0) })
    }

    /// The order the readout reads: the value first, the epsilon where the value ties.
    pub fn order(self, other: Dual) -> Ordering {
        match self.v.a.cmp(&other.v.a) {
            Ordering::Equal => self.e.a.cmp(&other.e.a),
            order => order,
        }
    }

    /// Whether both parts are zero.
    pub fn is_zero(self) -> bool {
        self.v == Eis::ZERO && self.e == Eis::ZERO
    }
}

/// The wedge of two points: the determinant of their two coordinates, twice the area of the
/// triangle they span. The third coordinate is `-a - b` and carries nothing new, so the wedge
/// is the two-coordinate determinant.
pub fn wedge(a: Eis, b: Eis) -> Option<i64> {
    a.a.checked_mul(b.b)?.checked_sub(a.b.checked_mul(b.a)?)
}

/// The determinant of the lattice the two span: the wedge squared, which is the Gram
/// determinant and therefore the area, not its square root.
pub fn det(a: Eis, b: Eis) -> Option<i64> {
    let w = wedge(a, b)?;
    w.checked_mul(w)
}

/// Twice the inner product the norm comes from: `N(a + b) - N(a) - N(b)`. It is kept doubled
/// because in this ring the inner product itself is a half-integer whenever the two points
/// differ by an odd amount, and a truncating division there is a wrong number that looks right.
pub fn twice_inner(a: Eis, b: Eis) -> Option<i64> {
    let sum = a.checked_add(b)?.norm()?;
    sum.checked_sub(a.norm()?)?.checked_sub(b.norm()?)
}

/// How many points of the lattice a box holds, and which box is the caller's choice.
///
/// The ring is a ring: `Z[w]` is the same algebra in any dimension, and the hexagonal shape is
/// a picture of the plane and not a constraint on the coordinates. So the storage box is the
/// square `|a|, |b| <= qmax` - 3969 points at six bits, `(2 qmax + 1)^2` - and the hexagonal
/// region `|a|, |b|, |a + b| <= qmax`, 2977 at six bits, `3 qmax (qmax + 1) + 1`, belongs to
/// the covering argument: it is the cell whose `rho^2` is `1/3` and whose ratio is 3.
pub fn capacity(qmax: i64, hexagon: bool) -> usize {
    let mut n = 0usize;
    for a in -qmax..=qmax {
        for b in -qmax..=qmax {
            if !hexagon || (a + b).abs() <= qmax {
                n += 1;
            }
        }
    }
    n
}

/// `lambda1^2` and `rho^2` for a lattice, both scaled by `steps^2` so the ratio is read in
/// whole numbers: `lambda1^2` is the shortest non-zero vector and `rho^2` is the farthest point
/// of the fundamental cell from the lattice, found by walking the cell in `1/steps` steps.
///
/// The Eisenstein lattice answers `3` and the square lattice `2`.
pub fn covering(steps: i64, eisenstein: bool) -> (i64, i64) {
    let scale = steps * steps;
    let mut rho = 0i64;
    for i in 0..=steps {
        for j in 0..=steps {
            let mut best = i64::MAX;
            for a in -2..=2 {
                for b in -2..=2 {
                    let (u, v) = (i - a * steps, j - b * steps);
                    let n = if eisenstein { u * u - u * v + v * v } else { u * u + v * v };
                    best = best.min(n);
                }
            }
            rho = rho.max(best);
        }
    }
    (scale, rho)
}

#[cfg(test)]
mod tests {
    use super::{Dual, QMAX};
    use crate::eis::Eis;

    /// Six-bit coordinates from a fixed seed, so every run proves the same laws on the same
    /// numbers.
    fn sample(count: usize) -> Vec<Dual> {
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % (2 * QMAX as u64 + 1)) as i64 - QMAX
        };
        (0..count)
            .map(|_| Dual::new(Eis::new(next(), next()), Eis::new(next(), next())))
            .collect()
    }

    /// `N(x y) = N(x) N(y)`: the norm is multiplicative on the ring, epsilon and all.
    #[test]
    fn norm_is_multiplicative() {
        let ys = sample(4);
        for x in sample(400) {
            for &y in &ys {
                let left = x.times(y).expect("six bits fit").norm().expect("six bits fit");
                let right = x.norm().expect("fits").times(y.norm().expect("fits")).expect("fits");
                assert_eq!(left, right, "{x:?} {y:?}");
            }
        }
    }

    /// `eps * eps = 0`, and multiplying by the epsilon keeps only the value.
    #[test]
    fn epsilon_squares_to_zero() {
        assert_eq!(Dual::EPS.times(Dual::EPS), Some(Dual::ZERO));
        for x in sample(200) {
            assert_eq!(x.times(Dual::EPS).expect("fits"), Dual::new(Eis::ZERO, x.v), "{x:?}");
        }
    }

    /// `x^3 + y^3 = 0` exactly when `y = -x`: the identity is a sign flip, not a cancelling of
    /// magnitude, so no non-zero pair has cubes that cancel.
    #[test]
    fn cubes_cancel_only_on_a_sign_flip() {
        let cube = |x: Dual| x.times(x).expect("fits").times(x).expect("fits");
        for x in sample(200) {
            let negated = x.negated().expect("fits");
            assert_eq!(cube(x).plus(cube(negated)).expect("fits"), Dual::ZERO, "{x:?}");
        }
        let ys = sample(3);
        for x in sample(120) {
            for &y in &ys {
                let sum = cube(x).plus(cube(y)).expect("fits");
                assert_eq!(sum.is_zero(), y == x.negated().expect("fits"), "{x:?} {y:?}");
            }
        }
    }

    /// `a (b + c) = a b + a c`.
    #[test]
    fn multiplication_distributes() {
        let bs = sample(3);
        let cs = sample(2);
        for a in sample(60) {
            for &b in &bs {
                for &c in &cs {
                    let left = a.times(b.plus(c).expect("fits")).expect("fits");
                    let right = a.times(b).expect("fits").plus(a.times(c).expect("fits")).expect("fits");
                    assert_eq!(left, right, "{a:?} {b:?} {c:?}");
                }
            }
        }
    }

    /// The Gram determinant of two points and the wedge squared: they agree up to the basis's
    /// covolume, which is `3/4` for the basis `(1, w)`. Exactly: `4 det G = 3 wedge^2`, with
    /// the inner product kept doubled so no half-integer is ever truncated.
    #[test]
    fn gram_determinant_is_the_wedge_squared() {
        let bs = sample(4);
        for a in sample(200) {
            for &b in &bs {
                let (x, y) = (a.v, b.v);
                let na = x.norm().expect("fits");
                let nb = y.norm().expect("fits");
                let twice = super::twice_inner(x, y).expect("fits");
                let four_gram = 4i64
                    .checked_mul(na.checked_mul(nb).expect("fits"))
                    .expect("fits")
                    .checked_sub(twice.checked_mul(twice).expect("fits"))
                    .expect("fits");
                let d = super::det(x, y).expect("fits");
                assert_eq!(four_gram, 3 * d, "{x:?} {y:?}");
            }
        }
    }

    /// The covering ratio is three for the Eisenstein lattice and two for the square one.
    #[test]
    fn covering_ratio_is_three_and_two() {
        let (lambda, rho) = super::covering(12, true);
        assert_eq!(3 * rho, lambda, "eisenstein: lambda1^2 {lambda}, rho^2 {rho}");
        let (lambda, rho) = super::covering(12, false);
        assert_eq!(2 * rho, lambda, "square: lambda1^2 {lambda}, rho^2 {rho}");
    }

    /// Both boxes: the square the model stores in, 3969, and the hexagon of the covering
    /// argument, 2977, each agreeing with its closed form.
    #[test]
    fn capacity_is_the_hexagon() {
        let qmax = super::QMAX;
        assert_eq!(super::capacity(qmax, false), 3969);
        assert_eq!(2 * qmax + 1, 63);
        assert_eq!((2 * qmax + 1) * (2 * qmax + 1), 3969);
        assert_eq!(super::capacity(qmax, true), 2977);
        assert_eq!(3 * qmax * (qmax + 1) + 1, 2977);
    }
}
