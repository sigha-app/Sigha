//! The Eisenstein integers: `a + b*w` with `w*w = -1 - w`, and `a`, `b` whole numbers.
//!
//! Why this ring: it is the smallest one that closes under the multiplication the model
//! needs without a division, so a product of two elements is an element and no rounding
//! enters anywhere. `w` is a primitive cube root of unity, `w^3 = 1`, and the two
//! relations this file uses are `w*w = -1 - w` and `conj(w) = -1 - w`.
//!
//! Overflow is decided here and not left to the compiler: every operation answers
//! `Option`, a product is computed in `i128` and converted back with `i64::try_from`,
//! and a result that does not fit is `None` and never a wrapped number. In release the
//! compiler does not check overflow, and a wrapped coefficient in this ring is a wrong
//! answer that looks like a right one.
//!
//! The turn and the division: `1 + w` is a unit of order six - its square is `w` - so
//! multiplying by `(1 + w)^k` is a rotation by `k*60` degrees that lands on another
//! lattice point, and the norm `a^2 - a*b + b^2` is a positive definite size that the
//! division with remainder is measured by. Those are [`Eis::unit_pow`], [`Eis::divmod`]
//! and [`Eis::gcd`] below; the arithmetic before them does not need them.

/// An element `a + b*w` of the Eisenstein integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Eis {
    pub a: i64,
    pub b: i64,
}

/// How many distinct turns the rotor has: `(1 + w)^6 = 1`.
pub const OMEGA_ORDER: u32 = 6;

impl Eis {
    pub const ZERO: Eis = Eis { a: 0, b: 0 };
    pub const ONE: Eis = Eis { a: 1, b: 0 };
    /// `w` itself.
    pub const W: Eis = Eis { a: 0, b: 1 };
    /// `1 + w`, the turn: a unit of order six, whose powers are the six rotations.
    pub const ROTOR: Eis = Eis { a: 1, b: 1 };
    /// The largest magnitude [`Eis::mul_small`] and [`Eis::norm_small`] are exact at, and
    /// the bound a caller checks before taking that path.
    ///
    /// Two coefficients of `SMALL` multiply to at most `2^24`, a product's coefficients are
    /// at most `3 * 2^24`, four of those add to at most `2^26`, and the norm of that is at
    /// most `3 * 2^52` - five hundred times under `i64::MAX`.
    pub const SMALL: i64 = 1 << 12;

    pub const fn new(a: i64, b: i64) -> Self {
        Eis { a, b }
    }

    /// `self + other`, or `None` when a coefficient does not fit.
    ///
    /// The same rule and the same name as [`Eis::checked_mul`]: plain `+` in a `const
    /// fn` would panic in a debug build and wrap in a release one, and a wrapped
    /// coefficient is a wrong element that looks like a right one.
    pub fn checked_add(self, other: Eis) -> Option<Eis> {
        Some(Eis { a: self.a.checked_add(other.a)?, b: self.b.checked_add(other.b)? })
    }

    /// `self - other`, or `None` when a coefficient does not fit.
    pub fn checked_sub(self, other: Eis) -> Option<Eis> {
        Some(Eis { a: self.a.checked_sub(other.a)?, b: self.b.checked_sub(other.b)? })
    }

    /// `(a1 + a2 w)(b1 + b2 w) = (a1 b1 - a2 b2) + (a1 b2 + a2 b1 - a2 b2) w`.
    ///
    /// `None` when a coefficient does not fit in `i64`, checked in `i128`.
    pub fn checked_mul(self, other: Eis) -> Option<Eis> {
        let (a1, a2) = (i128::from(self.a), i128::from(self.b));
        let (b1, b2) = (i128::from(other.a), i128::from(other.b));
        // Every step checked, and not only the conversion: two coefficients at the edge of
        // `i64` make `a1 b1 - a2 b2` overflow `i128` when the two products have opposite
        // signs, and a wrapped intermediate is the wrong answer this type exists to
        // refuse. The edge test below walks `i64::MAX`, `i64::MIN` and their halves.
        let p = a1.checked_mul(b1)?;
        let q = a2.checked_mul(b2)?;
        let real = p.checked_sub(q)?;
        let imag = a1.checked_mul(b2)?.checked_add(a2.checked_mul(b1)?)?.checked_sub(q)?;
        Some(Eis { a: i64::try_from(real).ok()?, b: i64::try_from(imag).ok()? })
    }

    /// The product without the widening to `i128`, exact when every coefficient of both
    /// factors is at most [`Eis::SMALL`] in magnitude.
    ///
    /// [`Eis::checked_mul`] is the general answer: it answers for a coefficient at the edge
    /// of `i64`, and it pays for that answer with four `i128` multiplies and two conversions
    /// back. A pass's projections are nowhere near that edge - the widest one this tree
    /// measures is under two hundred - and the mixer runs four of these at every pair of
    /// every head, so the widening is the whole cost of its inner loop.
    ///
    /// The caller checks the bound with [`Eis::SMALL`] over the stream it is about to read,
    /// and takes this path only when the check passed. It is a check and not a
    /// `debug_assert`, because a `debug_assert` is gone in the build where a wrap would
    /// happen.
    #[inline]
    pub fn mul_small(self, other: Eis) -> Eis {
        let (a1, a2) = (self.a, self.b);
        let (b1, b2) = (other.a, other.b);
        let q = a2 * b2;
        Eis { a: a1 * b1 - q, b: a1 * b2 + a2 * b1 - q }
    }

    /// The norm `a^2 - a b + b^2` in `i64`, exact when every coefficient is at most `2^26`.
    ///
    /// That is the size a score reaches when its factors were at most [`Eis::SMALL`]: four
    /// products of at most `3 * 2^24` are at most `2^26`, and a norm of that is at most
    /// `3 * 2^52`, five hundred times under `i64::MAX`.
    #[inline]
    pub fn norm_small(self) -> i64 {
        self.a * self.a - self.a * self.b + self.b * self.b
    }

    /// The conjugate `a + b w -> a + b w^2`, which is `(a - b) - b w`.
    ///
    /// `None` when a coefficient does not fit: `-i64::MIN` and `a - b` at the ends of
    /// the type are both past it.
    pub fn conj(self) -> Option<Eis> {
        Some(Eis { a: self.a.checked_sub(self.b)?, b: self.b.checked_neg()? })
    }

    /// The norm `a^2 - a b + b^2`, the product with the conjugate.
    ///
    /// A norm is a whole number and it is multiplicative, which is what the determinant
    /// test in `matmul` leans on. The arithmetic is the wide form's: at
    /// `(i64::MAX, i64::MIN)` the three terms are past `i128`, and a norm that does not
    /// fit is `None` rather than a wrapped number - the same rule the product follows.
    pub fn norm(self) -> Option<i64> {
        i64::try_from(self.norm_wide()?).ok()
    }

    /// `-self`, or `None` when a coefficient does not fit.
    pub fn checked_neg(self) -> Option<Eis> {
        Some(Eis { a: self.a.checked_neg()?, b: self.b.checked_neg()? })
    }

    /// Whether this element is one of the six units: `norm == 1`.
    ///
    /// A unit is an element with an inverse in the ring, and there are exactly six -
    /// `1`, `1 + w`, `w`, `-1`, `-1 - w`, `-w`. A norm that does not fit is not a unit:
    /// every unit is one of those six and their coefficients are small.
    pub fn is_unit(self) -> bool {
        self.norm() == Some(1)
    }

    /// `(1 + w)^k`: the rotation by `k*60` degrees.
    ///
    /// `(1 + w)^2` is `w`, so the powers run `1`, `1 + w`, `w`, `-1`, `-1 - w`, `-w`
    /// and then repeat: `k = 6` is `1`. The exponent is taken modulo six because the
    /// group has six elements, and every answer is exact, so this returns an element
    /// and not an `Option`.
    pub fn unit_pow(k: u32) -> Eis {
        match k % 6 {
            0 => Eis::ONE,
            1 => Eis::ROTOR,
            2 => Eis::W,
            3 => Eis::new(-1, 0),
            4 => Eis::new(-1, -1),
            _ => Eis::new(0, -1),
        }
    }

    /// `self * (1 + w)^k`: this element turned by `k*60` degrees about the origin.
    pub fn mul_by_unit(self, k: u32) -> Option<Eis> {
        self.checked_mul(Eis::unit_pow(k))
    }

    /// Turn every point of a stream in place, one coordinate pair at a time.
    ///
    /// The stream is read two coordinates to a point and each point is multiplied by
    /// `1 + w`, so every point keeps its norm: that is why the map is applied to pairs and
    /// not to each coordinate on its own, because a coordinate turned by itself is not a
    /// point of the ring and its size can grow without a bound.
    ///
    /// `None` at the first point whose product leaves `i64`. A stream of odd length leaves
    /// its last coordinate alone: a coordinate with no partner is not a point.
    pub fn turn_pairs(v: &mut [i64]) -> Option<()> {
        let mut c = 0;
        while c + 1 < v.len() {
            let z = Eis::new(v[c], v[c + 1]).mul_by_unit(1)?;
            v[c] = z.a;
            v[c + 1] = z.b;
            c += 2;
        }
        Some(())
    }

    /// Division with remainder: `self = q*d + r` with `norm(r) < norm(d)`.
    ///
    /// `None` when `d` is zero - there is no quotient - and when a quotient, a
    /// remainder or a norm does not fit the types, which is this file's rule for every
    /// operation rather than a wrap.
    ///
    /// The quotient is the nearest lattice point to `self/d`, rounded coefficient by
    /// coefficient. In the basis `1, w` that leaves the remainder inside the
    /// parallelogram spanned by half of each basis vector, whose farthest point is
    /// `sqrt(3)/2` away; less than one, so the remainder is strictly smaller than the
    /// divisor under the norm and the Euclidean step terminates.
    pub fn divmod(self, d: Eis) -> Option<(Eis, Eis)> {
        if d.a == 0 && d.b == 0 {
            return None;
        }
        // A divisor on the real axis, which is what the mixer always divides by: the sum of
        // weights is a norm and a norm is real. The general path then does work that
        // collapses - `self * conj(d)` is `(a c, b c)`, `norm(d)` is `c c`, and the two
        // quotients `u/n` are `a/c` and `b/c` - so it widens seven products to `i128` and
        // divides twice in that width for an answer two whole divisions give. The rounding
        // rule is the general one's and not an approximation of it: `round_div` asks
        // `2r >= d` of the remainder, and scaling both sides by `c` leaves that unchanged.
        if d.b == 0 && d.a > 0 {
            let c = d.a;
            let q = Eis { a: round_whole(self.a, c)?, b: round_whole(self.b, c)? };
            let product = Eis { a: q.a.checked_mul(c)?, b: q.b.checked_mul(c)? };
            let r = Eis {
                a: self.a.checked_sub(product.a)?,
                b: self.b.checked_sub(product.b)?,
            };
            return Some((q, r));
        }
        let n = d.norm_wide()?;
        let (a, b) = (i128::from(self.a), i128::from(self.b));
        let (c, e) = (i128::from(d.a), i128::from(d.b));
        // `self * conj(d)` is `u + v*w` and `norm(d)` is real, so the coefficients of
        // `self/d` in the basis `1, w` are `u/n` and `v/n`.
        let u = a
            .checked_mul(c)?
            .checked_sub(a.checked_mul(e)?)?
            .checked_add(b.checked_mul(e)?)?;
        let v = b.checked_mul(c)?.checked_sub(a.checked_mul(e)?)?;
        let q = Eis {
            a: i64::try_from(round_div(u, n)?).ok()?,
            b: i64::try_from(round_div(v, n)?).ok()?,
        };
        let product = q.checked_mul(d)?;
        let r = Eis {
            a: self.a.checked_sub(product.a)?,
            b: self.b.checked_sub(product.b)?,
        };
        Some((q, r))
    }

    /// The greatest common divisor, by the Euclidean step above.
    ///
    /// The result divides both arguments and every common divisor divides it, up to the
    /// six units: `d`, `d*w` and `d*(1 + w)` all divide the same elements and are all as
    /// great, so no equation picks one of them and this does not try. `gcd(0, 0)` is
    /// zero, which divides only itself and is what the loop returns without a step.
    pub fn gcd(self, other: Eis) -> Option<Eis> {
        let (mut a, mut b) = (self, other);
        while b.a != 0 || b.b != 0 {
            let (_, r) = a.divmod(b)?;
            a = b;
            b = r;
        }
        Some(a)
    }

    /// `a^2 - a b + b^2` in the wide type, which is where the norm is compared.
    ///
    /// [`Eis::norm`] narrows this to `i64`; the division needs the comparison and not
    /// the narrowed number, because a norm past `i64` is still a size and a divisor
    /// whose norm does not fit is still a divisor.
    fn norm_wide(self) -> Option<i128> {
        let (a, b) = (i128::from(self.a), i128::from(self.b));
        a.checked_mul(a)?
            .checked_sub(a.checked_mul(b)?)?
            .checked_add(b.checked_mul(b)?)
    }
    /// `(1 + w)^p`: the turn `p` sixtieths of a circle makes.
    ///
    /// `1 + w` is a sixth root of unity, `(1 + w)^6 = 1`, so `p` and `p + 6` are one turn
    /// and the answer is [`Eis::unit_pow`]'s table with the exponent taken modulo six.
    ///
    /// The turn was also written out here a second time, as square and multiply over that
    /// same six-element group: it read the exponent's bits to arrive at one of six answers
    /// the table already holds.
    ///
    /// It answers `Option` for the callers that read a turn as something that can fail, and
    /// it never is one: six elements, every one of them inside `i64`.
    pub fn pow_omega(p: u32) -> Option<Eis> {
        Some(Eis::unit_pow(p))
    }

}

/// `n / d` rounded to the nearest whole number, with `d` positive.
///
/// `div_euclid`/`rem_euclid` give a quotient and a remainder in `[0, d)` whatever the
/// sign of `n`, so the rounding is one comparison and no sign case: half or more rounds
/// up. The comparison is `r >= d - r` and not `2*r >= d` because `2*r` can leave the
/// type while `d - r` cannot.
/// The nearest whole number to `n/d` for a positive `d`, a remainder of exactly half
/// rounding up: [`round_div`]'s rule, in the width a real divisor needs.
fn round_whole(n: i64, d: i64) -> Option<i64> {
    let q = n.div_euclid(d);
    let r = n.checked_sub(q.checked_mul(d)?)?;
    if r >= d - r {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

fn round_div(n: i128, d: i128) -> Option<i128> {
    let q = n.div_euclid(d);
    let r = n.rem_euclid(d);
    if r >= d - r {
        q.checked_add(1)
    } else {
        Some(q)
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
    fn the_edges_of_i64_are_checked_and_not_wrapped() {
        // Before the fix this test panicked in debug with "attempt to subtract with
        // overflow": `a1 b1 - a2 b2` overflowed `i128` when the two products had opposite
        // signs, and in release it wrapped. What the ring promises is that a product
        // either fits or is `None`, so the edge pairs must return and must not panic.
        let edge = [0i64, 1, -1, 7, -13, i64::MAX, i64::MIN, i64::MAX / 2, i64::MIN / 2];
        let mut refused = 0usize;
        let mut accepted = 0usize;
        for &a in &edge {
            for &b in &edge {
                for &c in &edge {
                    for &d in &edge {
                        let x = Eis::new(a, b);
                        let y = Eis::new(c, d);
                        match x.checked_mul(y) {
                            Some(p) => {
                                // A product that is accepted is commutative, which is the
                                // one identity every element of the ring satisfies.
                                assert_eq!(Some(p), y.checked_mul(x));
                                accepted += 1;
                            }
                            None => refused += 1,
                        }
                    }
                }
            }
        }
        assert!(accepted > 0 && refused > 0, "accepted {accepted}, refused {refused}");
    }

    #[test]
    fn a_product_that_does_not_fit_is_none_and_not_a_wrapped_number() {
        let big = Eis::new(i64::MAX, i64::MAX);
        assert_eq!(big.checked_mul(big), None);
    }

    /// The rule the rest of the turn and the division rest on: `w^3 = 1` and
    /// `(1 + w)^2 = w`, so `1 + w` has order six.
    /// A stream turned pair by pair is the stream with every point multiplied by `1 + w`,
    /// and no point's norm moves.
    #[test]
    fn turning_a_stream_turns_every_point() {
        let mut stream = [3i64, -2, 0, 0, 7, 5, -9, 4];
        let want: Vec<Eis> = stream
            .chunks(2)
            .map(|p| Eis::new(p[0], p[1]).mul_by_unit(1).expect("a small point turns"))
            .collect();
        let norms: Vec<Option<i64>> =
            stream.chunks(2).map(|p| Eis::new(p[0], p[1]).norm()).collect();
        assert_eq!(Eis::turn_pairs(&mut stream), Some(()));
        for (k, p) in stream.chunks(2).enumerate() {
            assert_eq!(Eis::new(p[0], p[1]), want[k], "point {k}");
            assert_eq!(Eis::new(p[0], p[1]).norm(), norms[k], "the turn keeps the norm");
        }
    }

    #[test]
    fn the_turn_has_order_six() {
        assert_eq!(
            Eis::W.checked_mul(Eis::W).and_then(|w2| w2.checked_mul(Eis::W)),
            Some(Eis::ONE),
            "w^3 is 1: the root itself has order three"
        );
        assert_eq!(Eis::ROTOR.checked_mul(Eis::ROTOR), Some(Eis::W), "(1 + w)^2 is w");
        let power = |k: u32| {
            let mut step = Some(Eis::ONE);
            for _ in 0..k {
                step = step.and_then(|t| t.checked_mul(Eis::ROTOR));
            }
            step
        };
        assert_eq!(power(3), Some(Eis::new(-1, 0)), "(1 + w)^3 is -1");
        assert_eq!(power(6), Some(Eis::ONE), "(1 + w)^6 is 1");
        assert_eq!(power(6), Some(Eis::unit_pow(6)));
    }

    #[test]
    fn the_six_rotations_are_the_six_units_and_the_sixth_is_one() {
        let six = [
            Eis::new(1, 0),
            Eis::new(1, 1),
            Eis::new(0, 1),
            Eis::new(-1, 0),
            Eis::new(-1, -1),
            Eis::new(0, -1),
        ];
        for (k, expected) in six.iter().enumerate() {
            let k = u32::try_from(k).unwrap_or(u32::MAX);
            assert_eq!(Eis::unit_pow(k), *expected, "(1 + w)^{k}");
            assert!(expected.is_unit(), "{expected:?} is a unit");
        }
        assert_eq!(Eis::unit_pow(6), Eis::ONE, "(1 + w)^6 is 1");
        assert_eq!(Eis::unit_pow(12), Eis::ONE);
        assert_eq!(Eis::unit_pow(7), Eis::unit_pow(1), "the exponent is taken modulo six");
    }

    #[test]
    fn the_units_are_the_six_and_nothing_else() {
        for a in -4i64..=4 {
            for b in -4i64..=4 {
                let z = Eis::new(a, b);
                let expected = matches!(
                    (a, b),
                    (1, 0) | (1, 1) | (0, 1) | (-1, 0) | (-1, -1) | (0, -1)
                );
                assert_eq!(z.is_unit(), expected, "{z:?}");
            }
        }
        assert!(Eis::ROTOR.is_unit());
        assert!(Eis::W.is_unit());
        assert!(!Eis::ZERO.is_unit());
        assert!(!Eis::new(2, 0).is_unit());
    }

    #[test]
    fn a_turn_keeps_the_norm_and_six_turns_are_one_turn_of_360() {
        let z = Eis::new(5, -3);
        assert_eq!(z.mul_by_unit(0), Some(z), "the identity is no turn");
        assert_eq!(
            z.mul_by_unit(1),
            z.checked_mul(Eis::ROTOR),
            "a turn is a multiplication by the rotor"
        );
        let mut turned = Some(z);
        for _ in 0..6 {
            turned = turned.and_then(|t| t.mul_by_unit(1));
        }
        assert_eq!(turned, Some(z), "six turns of 60 degrees are one turn of 360");
        assert_eq!(
            z.mul_by_unit(2).and_then(|t| t.mul_by_unit(4)),
            Some(z),
            "four turns undo two"
        );
        for k in 0..6u32 {
            assert_eq!(z.mul_by_unit(k).and_then(Eis::norm), z.norm(), "a turn keeps the norm, at k = {k}");
        }
    }

    /// The definition of the division, checked at every small pair: the equation holds
    /// and the remainder is smaller than the divisor.
    #[test]
    fn division_returns_a_quotient_and_a_smaller_remainder() {
        for a in -8i64..=8 {
            for b in -8i64..=8 {
                for c in -6i64..=6 {
                    for d in -6i64..=6 {
                        let (z, divisor) = (Eis::new(a, b), Eis::new(c, d));
                        if divisor.a == 0 && divisor.b == 0 {
                            assert_eq!(z.divmod(divisor), None, "no quotient by zero");
                            continue;
                        }
                        if let Some((q, r)) = z.divmod(divisor) {
                            assert_eq!(
                                q.checked_mul(divisor).and_then(|m| m.checked_add(r)),
                                Some(z),
                                "{z:?} = {q:?} * {divisor:?} + {r:?}"
                            );
                            assert!(
                                r.norm_wide().zip(divisor.norm_wide()).is_some_and(|(nr, nd)| nr < nd),
                                "the remainder {r:?} is smaller than {divisor:?}"
                            );
                        } else {
                            assert!(
                                divisor.a == 0 && divisor.b == 0,
                                "a division by {divisor:?} was refused"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_gcd_divides_both_arguments() {
        for a in -6i64..=6 {
            for b in -6i64..=6 {
                for c in -6i64..=6 {
                    for d in -6i64..=6 {
                        let (z, w) = (Eis::new(a, b), Eis::new(c, d));
                        let found = z.gcd(w);
                        assert!(found.is_some(), "gcd({z:?}, {w:?}) was refused");
                        let g = found.unwrap_or(Eis::ZERO);
                        if g.a == 0 && g.b == 0 {
                            assert!(
                                z.a == 0 && z.b == 0 && w.a == 0 && w.b == 0,
                                "only gcd(0, 0) is zero"
                            );
                            continue;
                        }
                        for argument in [z, w] {
                            let quotient = argument.divmod(g);
                            assert!(quotient.is_some(), "{g:?} divides {argument:?}");
                            assert!(
                                quotient.is_some_and(|(_, r)| r.a == 0 && r.b == 0),
                                "{g:?} divides {argument:?}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn addition_subtraction_and_conjugation_refuse_what_does_not_fit() {
        assert_eq!(Eis::new(3, -4).checked_add(Eis::new(-1, 4)), Some(Eis::new(2, 0)));
        assert_eq!(Eis::new(3, -4).checked_sub(Eis::new(3, -4)), Some(Eis::ZERO));
        assert_eq!(Eis::new(3, -4).conj(), Some(Eis::new(7, 4)));
        assert_eq!(
            Eis::new(3, -4).conj().and_then(|c| c.conj()),
            Some(Eis::new(3, -4)),
            "conj twice is the element"
        );
        assert_eq!(Eis::new(i64::MAX, 0).checked_add(Eis::ONE), None, "a sum that does not fit");
        assert_eq!(Eis::new(i64::MIN, 0).checked_sub(Eis::ONE), None, "a difference that does not fit");
        assert_eq!(Eis::new(0, i64::MIN).conj(), None, "negating i64::MIN does not fit");
        assert_eq!(Eis::new(i64::MIN, 0).conj(), Some(Eis::new(i64::MIN, 0)), "b = 0 negates to itself");
        assert_eq!(Eis::new(i64::MAX, i64::MIN).conj(), None, "a - b does not fit");
    }

    /// The norm's own overflow: three squares of `i64::MAX` are past `i128`, so the
    /// wide form refuses and the narrowed one follows it instead of wrapping.
    #[test]
    fn a_norm_that_does_not_fit_is_none() {
        assert_eq!(Eis::new(i64::MAX, i64::MIN).norm(), None);
        assert_eq!(Eis::new(i64::MAX, i64::MIN).norm_wide(), None);
        assert_eq!(
            Eis::new(i64::MAX, 0).norm(),
            None,
            "one square of i64::MAX is past i64, so the narrowed norm is None"
        );
        assert_eq!(
            Eis::new(i64::MAX, 0).norm_wide(),
            Some(85070591730234615847396907784232501249),
            "and it does fit the wide type, which is why the division compares there"
        );
        assert!(!Eis::new(i64::MAX, i64::MIN).is_unit());
        assert_eq!(Eis::new(i64::MAX, 0).divmod(Eis::new(2, 0)), None);
        assert_eq!(Eis::new(i64::MIN, 0).checked_neg(), None);
    }

    /// The points the properties are held at: the origin, the units, and points in every
    /// quadrant with a negative coordinate.
    const POINTS: [Eis; 7] = [
        Eis::new(0, 0),
        Eis::new(1, 0),
        Eis::new(1, 1),
        Eis::new(2, -3),
        Eis::new(-4, 5),
        Eis::new(-7, -7),
        Eis::new(13, 2),
    ];

    /// One turn, or a failure that names the point and the turn it could not take.
    fn turned(v: Eis, p: u32) -> Eis {
        match v.checked_mul(Eis::pow_omega(p).expect("a turn")) {
            Some(t) => t,
            None => panic!("{v:?} turned {p} sixtieths left i64"),
        }
    }

#[test]
    fn six_turns_give_the_point_back() {
        for v in POINTS {
            let mut at = v;
            for _ in 0..OMEGA_ORDER {
                at = turned(at, 1);
            }
            assert_eq!(at, v, "{v:?} turned six times is itself");
        }
    }

#[test]
    fn a_turn_keeps_the_length() {
        for v in POINTS {
            for p in 0..OMEGA_ORDER {
                assert_eq!(
                    turned(v, p).norm(),
                    v.norm(),
                    "{v:?} turned {p} sixtieths has the length it had"
                );
            }
        }
    }

#[test]
    fn turns_add() {
        for v in POINTS {
            assert_eq!(turned(turned(v, 2), 3), turned(v, 5), "{v:?}: 2 then 3 is 5");
            assert_eq!(turned(turned(v, 1), 5), turned(v, 0), "{v:?}: 1 then 5 is none");
            assert_eq!(turned(turned(v, 4), 4), turned(v, 2), "{v:?}: 4 then 4 is 2");
        }
    }

#[test]
    fn a_position_and_its_sixth_copy_turn_alike() {
        for v in POINTS {
            for p in 0..OMEGA_ORDER {
                assert_eq!(
                    v.checked_mul(Eis::pow_omega(p).expect("a turn")),
                    v.checked_mul(Eis::pow_omega(p + OMEGA_ORDER).expect("a turn")),
                    "{v:?}: {p} and {} are one turn",
                    p + OMEGA_ORDER
                );
            }
        }
    }

#[test]
    fn the_origin_stays_at_the_origin() {
        for p in 0..OMEGA_ORDER {
            assert_eq!(turned(Eis::ZERO, p), Eis::ZERO, "no turn moves the origin");
        }
    }


}
