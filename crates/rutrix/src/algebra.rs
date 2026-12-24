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

/// How many points of the lattice the box holds.
///
/// The box is the hexagonal region `|a|, |b|, |a + b| <= qmax`, which is the cell the lattice
/// is covered by: every state that can be stored has a covering, and no corner is outside the
/// shape. At six bits it is 2977 points, `3 qmax (qmax + 1) + 1`. A coordinate outside it is
/// not a state and is not stored.
pub fn capacity(qmax: i64) -> usize {
    let mut n = 0usize;
    for a in -qmax..=qmax {
        for b in -qmax..=qmax {
            if (a + b).abs() <= qmax {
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
pub fn covering(steps: i64, eisenstein: bool) -> Option<(i64, i64)> {
    let scale = steps.checked_mul(steps)?;
    let mut rho = 0i64;
    for i in 0..=steps {
        for j in 0..=steps {
            let mut best = i64::MAX;
            for a in -2i64..=2 {
                for b in -2i64..=2 {
                    let u = i.checked_sub(a.checked_mul(steps)?)?;
                    let v = j.checked_sub(b.checked_mul(steps)?)?;
                    let n = if eisenstein {
                        u.checked_mul(u)?.checked_sub(u.checked_mul(v)?)?.checked_add(v.checked_mul(v)?)?
                    } else {
                        u.checked_mul(u)?.checked_add(v.checked_mul(v)?)?
                    };
                    best = best.min(n);
                }
            }
            rho = rho.max(best);
        }
    }
    Some((scale, rho))
}

#[cfg(test)]
mod tests {
    use super::{Dual, QMAX};
    use crate::eis::Eis;

    /// Six-bit coordinates from a fixed seed, drawn from the box's edges and not from its
    /// middle: `-QMAX`, `-QMAX + 1`, `-1`, `0`, `1`, `QMAX - 1`, `QMAX`.
    ///
    /// A law measured on values spread over the whole range passes on luck: the nilpotent
    /// `v = 0` is one draw in 3969 there, and the cube identity is false at it. On the edges
    /// every coordinate is a place a law breaks or does not.
    fn sample(count: usize) -> Vec<Dual> {
        const EDGES: [i64; 7] = [-QMAX, -QMAX + 1, -1, 0, 1, QMAX - 1, QMAX];
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            EDGES[((seed >> 33) % EDGES.len() as u64) as usize]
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

    /// `x^3 + y^3 = 0` exactly when `y = -u x` for a cube root of unity `u`, or when both
    /// have no value at all.
    ///
    /// `x^3 + y^3 = (x + y)(x + w y)(x + w^2 y)`: three factors, so three branches and not
    /// one. The ring has three cube roots of unity - `1`, `w` and `w^2 = -1 - w` - which is
    /// why the cube is three to one, and `y = -x` alone misses two thirds of the pairs whose
    /// cubes cancel. `(-31,-31)` against `(-31,0)` is one of them.
    ///
    /// `x^3 = v^3 + 3 v^2 e eps`, and `v^3 = 0` in `Z[w]` only at `v = 0`, so a nilpotent's
    /// cube is zero whatever its epsilon is: two nilpotents cancel without being related by
    /// any root of unity at all.
    #[test]
    fn cubes_cancel_on_a_cube_root_of_unity_or_between_two_nilpotents() {
        let cube = |x: Dual| x.times(x).expect("fits").times(x).expect("fits");
        const UNITS: [Eis; 3] = [Eis::ONE, Eis::W, Eis::new(-1, -1)];
        let law = |x: Dual, y: Dual| {
            if x.v == Eis::ZERO && y.v == Eis::ZERO {
                return true;
            }
            UNITS.iter().any(|u| {
                let (uv, ue) = (u.checked_mul(x.v), u.checked_mul(x.e));
                matches!((uv, ue), (Some(uv), Some(ue))
                    if uv.checked_neg() == Some(y.v) && ue.checked_neg() == Some(y.e))
            })
        };

        // The pair a sign flip misses: `y = -w x`, and the cubes cancel exactly. Both values
        // are non-zero, so this is not the nilpotent case either.
        let x = Dual::new(Eis::new(-QMAX, -QMAX), Eis::new(-QMAX, -QMAX));
        let y = Dual::new(Eis::new(-QMAX, 0), Eis::new(-QMAX, 0));
        assert_ne!(y, x.negated().expect("fits"), "not the sign flip");
        assert_eq!(cube(x), Dual::new(Eis::new(29791, 0), Eis::new(89373, 0)), "x^3");
        assert_eq!(cube(y), Dual::new(Eis::new(-29791, 0), Eis::new(-89373, 0)), "y^3");
        assert_eq!(cube(x).plus(cube(y)).expect("fits"), Dual::ZERO, "and they cancel");
        assert!(law(x, y), "which the law allows");

        // The nilpotent case, stated instead of hoped for.
        let nilpotent = Dual::new(Eis::ZERO, Eis::new(QMAX, QMAX));
        assert_eq!(cube(nilpotent), Dual::ZERO, "a nilpotent's cube is zero");
        assert_ne!(nilpotent, nilpotent.negated().expect("fits"), "and it is not its own negation");
        assert_eq!(cube(nilpotent).plus(cube(nilpotent)).expect("fits"), Dual::ZERO, "two cancel");
        assert!(law(nilpotent, nilpotent), "and the law says so");

        for x in sample(200) {
            let negated = x.negated().expect("fits");
            assert_eq!(cube(x).plus(cube(negated)).expect("fits"), Dual::ZERO, "{x:?}");
            assert!(law(x, negated), "{x:?}: a negation is a cancellation");
        }

        // The whole boundary grid: every value coordinate on an edge, the epsilon on `QMAX`,
        // `-QMAX` and zero. A law that holds on every edge of the box is a law about the box.
        const EDGES: [i64; 7] = [-QMAX, -QMAX + 1, -1, 0, 1, QMAX - 1, QMAX];
        let mut pairs = 0usize;
        for &a in &EDGES {
            for &b in &EDGES {
                for &ea in &EDGES {
                    for &eb in &EDGES {
                        let x = Dual::new(Eis::new(a, b), Eis::new(ea, eb));
                        for &c in &EDGES {
                            for &e in &EDGES {
                                for &ec in &[QMAX, -QMAX, 0] {
                                    for &ee in &[QMAX, -QMAX, 0] {
                                        let y = Dual::new(Eis::new(c, e), Eis::new(ec, ee));
                                        let sum = cube(x).plus(cube(y)).expect("fits");
                                        assert_eq!(sum.is_zero(), law(x, y), "{x:?} {y:?}");
                                        pairs += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(pairs, 1_058_841, "seven edges, four value coordinates, three epsilon");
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
        let (lambda, rho) = super::covering(12, true).expect("twelve steps fit");
        assert_eq!(3 * rho, lambda, "eisenstein: lambda1^2 {lambda}, rho^2 {rho}");
        let (lambda, rho) = super::covering(12, false).expect("twelve steps fit");
        assert_eq!(2 * rho, lambda, "square: lambda1^2 {lambda}, rho^2 {rho}");
        // A walk wide enough to leave `i64` is refused, not wrapped: `steps^2` at three
        // billion is 9e18, past `i64::MAX`.
        assert_eq!(super::covering(3_000_000_000, true), None, "a walk that wide is refused");
    }

    /// The box is the hexagon: 2977 points, and the closed form agrees with the count.
    #[test]
    fn capacity_is_the_hexagon() {
        let qmax = super::QMAX;
        assert_eq!(super::capacity(qmax), 2977);
        assert_eq!(3 * qmax * (qmax + 1) + 1, 2977);
    }
}
