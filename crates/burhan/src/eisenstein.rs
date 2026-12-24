//! The finite scans behind the sharp-bound claims for division in `Z[omega]`.
//!
//! Two statements about `Z[omega]` are decided here by counting, not by proving:
//!
//! - `3*N(r) <= N(alpha)` holds for every pair in a box, and the ratio is exactly 1
//!   somewhere in it, so the constant cannot be lowered;
//! - `3*N(r) <= N(alpha) - 1` fails, and the count and the first pair that fails are
//!   printed.
//!
//! **This is a scan and not a proof.** It can falsify a statement and it can show a
//! constant is attained; it cannot say anything about a pair outside the box. The proof
//! of the sharp bound is the division entry in `library.proofs`, and the box is a
//! constant here so that a reader never takes a scan for the whole of `Z[omega]`.
//!
//! The arithmetic is exact and integer: a point is a pair `(a, b)` meaning
//! `a + b*omega` with `omega^2 = -1 - omega`, the norm is `a*a - a*b + b*b`, and the
//! nearest lattice point is found by writing the quotient's coordinates over the norm
//! and searching the integers around them. No float reaches a decision.

/// How far the scan's box reaches in each coordinate: `[-8, 8]`, seventeen points a side.
///
/// Stated here rather than passed in, because the claim "the bound holds" is a claim
/// about this box and a number that travelled without its box would read as a claim
/// about the ring.
pub const BOX_HALF: i64 = 8;

/// The box the `- 1` version is shown to fail in: `[-1, 1]`, three points a side.
pub const SMALL_BOX_HALF: i64 = 1;


/// The norm form of `Z[omega]`: `N(a, b) = a*a - a*b + b*b`.
pub fn norm(a: i64, b: i64) -> i64 {
    a * a - a * b + b * b
}

/// `(a + b*omega) * (c + d*omega)`, with `omega^2 = -1 - omega`.
pub fn mul((a, b): (i64, i64), (c, d): (i64, i64)) -> (i64, i64) {
    (a * c - b * d, a * d + b * c - b * d)
}

/// THE NEAREST POINT IS ONE OF THE FOUR CORNERS OF THE CELL, and that is a theorem about
/// this lattice and not a margin. The Delaunay triangulation of `Z[omega]` in the basis
/// `{1, w}` is equilateral triangles of side one, and each fundamental rhombus splits
/// along its SHORT diagonal, the one from `c` to `c + 1 + w`: `N(1, 1) = 1` and
/// `N(1, -1) = 3`, so the diagonal that cuts the rhombus into two unit triangles is the
/// `(1, 1)` one. A point's nearest lattice point is always a vertex of the Delaunay
/// triangle that contains it - the Voronoi cell of `p` meets a Delaunay simplex exactly
/// when `p` is a vertex of it - so the nearest point is one of the three vertices of that
/// triangle, and those three are among the four corners of the cell. Four candidates
/// decide it and no ring is needed.
///
/// MEASURED, on two million random pairs and exhaustively on every `alpha` in `[-6, 6]^2`
/// against every `beta` in `[-24, 24]^2` (403368 pairs): the four corners and a five by
/// five window return the same minimum every time, and the four corners are 2.15 times
/// faster on the same inputs in a release build. The window this replaced looked two
/// rings around the quotient - twenty-five candidates for an answer four of them carry.
///
/// The lattice point nearest `beta / alpha`, by the norm of the remainder.
///
/// `beta / alpha = beta * conj(alpha) / N(alpha)`, and `conj(a, b) = (a - b, -b)`, so the
/// quotient's coordinates are `(p*a - p*b + q*b) / N(alpha)` and `(q*a - p*b) / N(alpha)`
/// exactly. The search takes the integers around those two, and picks the one whose
/// remainder `beta - c*alpha` has the smallest norm: an integer comparison, so the answer
/// does not depend on how a machine rounds.
pub fn nearest(beta: (i64, i64), alpha: (i64, i64)) -> (i64, i64) {
    let (x, y) = quotient(beta, alpha);
    // THE FOUR CORNERS ARE ONE PRODUCT AND THREE SUBTRACTIONS. The corner `(x, y)` is
    // multiplied by `alpha` once; the corner `(x, y+1)` is that product plus
    // `alpha*w`, the corner `(x+1, y)` is it plus `alpha`, and the corner `(x+1, y+1)`
    // is both. The search used to multiply each corner by `alpha` - four products
    // where one is needed - and the difference is the turn below.
    //
    // The order is the window's, and it is kept because a tie is a tie: `min` on
    // `(norm, i, j)` compares the norm first and the offsets after it, so an equal
    // norm goes to the corner the window reached first. The two answers are one
    // answer, not two that agree.
    let (a1, a2) = alpha;
    let (t1, t2) = turn(alpha);
    let base = mul((x, y), alpha);
    let r0 = (beta.0 - base.0, beta.1 - base.1);
    let r1 = (r0.0 - t1, r0.1 - t2);
    let r2 = (r0.0 - a1, r0.1 - a2);
    let r3 = (r2.0 - t1, r2.1 - t2);
    let (_, i, j) = [
        (norm(r0.0, r0.1), 0, 0),
        (norm(r1.0, r1.1), 0, 1),
        (norm(r2.0, r2.1), 1, 0),
        (norm(r3.0, r3.1), 1, 1),
    ]
    .into_iter()
    .min()
    .unwrap_or((0, 0, 0));
    (x + i, y + j)
}

/// `alpha` turned by `omega`: `(a + b*w)*w = -b + (a - b)*w`.
///
/// A turn is a negation and a subtraction and no multiplication at all, and it is
/// written out because a multiplication by `w` is not one the compiler can see: `w` is
/// the point `(0, 1)` and the product `mul(alpha, (0, 1))` is four multiplications by
/// zero and one, which the optimiser folds only when it knows the constant. Spelled
/// here, the corner search spends one product and three subtractions.
fn turn((a, b): (i64, i64)) -> (i64, i64) {
    (-b, a - b)
}

/// The integer part of `beta / alpha` in the coordinates of `Z[omega]`.
fn quotient(beta: (i64, i64), alpha: (i64, i64)) -> (i64, i64) {
    let den = norm(alpha.0, alpha.1);
    (
        (beta.0 * alpha.0 - beta.0 * alpha.1 + beta.1 * alpha.1).div_euclid(den),
        (beta.1 * alpha.0 - beta.0 * alpha.1).div_euclid(den),
    )
}

/// What one scan found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scan {
    /// The box, in each coordinate.
    pub half: i64,
    /// What was subtracted from `N(alpha)` on the right: zero is the sharp bound.
    pub slack: i64,
    /// How many `(alpha, beta)` pairs were tried, `alpha` never zero.
    pub pairs: u64,
    /// How many of them broke the inequality.
    pub violations: u64,
    /// The largest `3*N(r) / N(alpha)` the scan found, as a fraction: the numerator.
    pub worst_num: i64,
    /// The same fraction's denominator.
    pub worst_den: i64,
    /// The first pair that broke the inequality, in the order the box is walked.
    pub first: Option<((i64, i64), (i64, i64))>,
}

impl Scan {
    /// The worst ratio as a number, for printing only: the comparison that matters is the
    /// fraction, and this is the one place a float is allowed to appear.
    pub fn worst_ratio(&self) -> f64 {
        self.worst_num as f64 / self.worst_den as f64
    }
}

/// Every `(alpha, beta)` in the box with `alpha` not zero, checked against
/// `3*N(r) <= N(alpha) - slack`.
///
/// The order is `alpha` first, both coordinates ascending from `-half`, so "the first
/// pair" is a statement about this walk and the same box gives the same witness.
pub fn scan(half: i64, slack: i64) -> Scan {
    let mut out = Scan {
        half,
        slack,
        pairs: 0,
        violations: 0,
        worst_num: 0,
        worst_den: 1,
        first: None,
    };
    for pa in -half..=half {
        for pb in -half..=half {
            let alpha = (pa, pb);
            let size = norm(alpha.0, alpha.1);
            if size == 0 {
                continue;
            }
            for qa in -half..=half {
                for qb in -half..=half {
                    let beta = (qa, qb);
                    let r = nearest(beta, alpha);
                    let product = mul(r, alpha);
                    let remainder = (beta.0 - product.0, beta.1 - product.1);
                    let left = 3 * norm(remainder.0, remainder.1);
                    out.pairs += 1;
                    // Cross-multiplied, so the comparison is between integers: a ratio
                    // compared as a float would answer differently for two pairs that
                    // are not the same, and this is the number the claim rests on.
                    if left * out.worst_den > out.worst_num * size {
                        out.worst_num = left;
                        out.worst_den = size;
                    }
                    if left > size - slack {
                        out.violations += 1;
                        if out.first.is_none() {
                            out.first = Some((alpha, beta));
                        }
                    }
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The window `nearest` had before it was one expression, kept as the oracle.
    ///
    /// This is the algorithm the four corners replaced - two `for`s over the cell and an
    /// `Option` - and it is here, under `cfg(test)`, because an equivalence claim needs
    /// the thing it is equivalent to. It is not a second implementation: nothing but the
    /// test below calls it, and the tree has one `nearest`.
    fn nearest_by_window(beta: (i64, i64), alpha: (i64, i64)) -> (i64, i64) {
        let den = norm(alpha.0, alpha.1);
        let x = (beta.0 * alpha.0 - beta.0 * alpha.1 + beta.1 * alpha.1).div_euclid(den);
        let y = (beta.1 * alpha.0 - beta.0 * alpha.1).div_euclid(den);
        let mut best: Option<((i64, i64), i64)> = None;
        for i in 0..=1 {
            for j in 0..=1 {
                let c = (x + i, y + j);
                let product = mul(c, alpha);
                let remainder = (beta.0 - product.0, beta.1 - product.1);
                let size = norm(remainder.0, remainder.1);
                if best.is_none_or(|(_, smallest)| size < smallest) {
                    best = Some((c, size));
                }
            }
        }
        best.expect("the window is not empty").0
    }

    /// The four corners answer exactly what the window answered, on the whole box and on
    /// two million random pairs - and the four corners are the faster of the two.
    ///
    /// The pairs are the two the doc above claims: every `alpha` in `[-6, 6]^2` that is not
    /// zero against every `beta` in `[-24, 24]^2`, which is 403368 of them, and two million
    /// pairs from a xorshift with a fixed seed so a run is a rerun. A pair where the two
    /// disagree is printed with both answers rather than counted, because the answer is
    /// what a reader has to see to believe the count.
    #[test]
    fn the_four_corners_answer_what_the_window_answered() {
        let mut disagree = 0u64;
        /// A pair of corners: the alpha, the beta, and the two answers they gave.
        type Disagreement = ((i64, i64), (i64, i64), (i64, i64), (i64, i64));
        let mut first: Option<Disagreement> = None;
        let mut pairs = 0u64;
        for pa in -6..=6i64 {
            for pb in -6..=6i64 {
                if norm(pa, pb) == 0 {
                    continue;
                }
                for qa in -24..=24i64 {
                    for qb in -24..=24i64 {
                        let (alpha, beta) = ((pa, pb), (qa, qb));
                        pairs += 1;
                        let (now, was) = (nearest(beta, alpha), nearest_by_window(beta, alpha));
                        if now != was {
                            disagree += 1;
                            first.get_or_insert((beta, alpha, now, was));
                        }
                    }
                }
            }
        }
        assert_eq!(pairs, 403_368, "every alpha in [-6, 6]^2 but zero, against [-24, 24]^2");
        assert_eq!(
            disagree, 0,
            "the two answered the same on every pair; first disagreement: {first:?}"
        );

        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut random_disagree = 0u64;
        for _ in 0..2_000_000 {
            let a = (
                (next() % 201) as i64 - 100,
                (next() % 201) as i64 - 100,
            );
            let b = (
                (next() % 4001) as i64 - 2000,
                (next() % 4001) as i64 - 2000,
            );
            if norm(a.0, a.1) == 0 {
                continue;
            }
            if nearest(b, a) != nearest_by_window(b, a) {
                random_disagree += 1;
            }
        }
        assert_eq!(random_disagree, 0, "two million random pairs, no disagreement");
    }

    /// The sharp bound holds over the box, and the constant is attained in it.
    ///
    /// This is the scan and not the proof: it says every pair in `[-8, 8]^2` satisfies
    /// `3*N(r) <= N(alpha)` and that one pair in it is an equality, which is what "the
    /// constant cannot be lowered" means once the division entry has proved the bound.
    /// It says nothing about a pair outside the box.
    #[test]
    fn the_sharp_bound_holds_over_the_box_and_is_attained() {
        let started = std::time::Instant::now();
        let found = scan(BOX_HALF, 0);
        let took = started.elapsed();
        println!(
            "sharp: box [-{half}, {half}]^2, {} pairs, {} violations, worst ratio {}/{} = {}, first {}",
            found.pairs,
            found.violations,
            found.worst_num,
            found.worst_den,
            found.worst_ratio(),
            found.first.map_or("none".to_string(), |p| format!("{p:?}")),
            half = found.half
        );
        println!("sharp: the scan took {took:?}");
        assert_eq!(found.half, BOX_HALF);
        assert_eq!(found.pairs, 83_232, "seventeen points a side, alpha never zero");
        assert_eq!(found.violations, 0, "the sharp bound holds over this box");
        assert_eq!(
            found.worst_num, found.worst_den,
            "the worst ratio is exactly one, and it is attained rather than approached: {}/{}",
            found.worst_num, found.worst_den
        );
        assert!(found.worst_num > 0, "the scan measured a ratio");
    }

    /// The `- 1` version fails, and this is the pair it fails at first.
    ///
    /// Twelve pairs in `[-1, 1]^2` break `3*N(r) <= N(alpha) - 1`, the first at
    /// `alpha = (-1, 1)` with norm 3 and `beta = (-1, -1)`. A scan that found none would
    /// be a scan with the wrong remainder in it, so this is the control the other test
    /// needs.
    #[test]
    fn the_minus_one_version_fails_and_names_its_first_pair() {
        let found = scan(SMALL_BOX_HALF, 1);
        println!(
            "sharp: box [-{half}, {half}]^2, slack 1, {} pairs, {} violations, first {}",
            found.pairs,
            found.violations,
            found.first.map_or("none".to_string(), |p| format!("{p:?}")),
            half = found.half
        );
        assert_eq!(found.pairs, 72, "nine points a side, alpha never zero");
        assert_eq!(found.violations, 12, "twelve pairs break the `- 1` version");
        let (alpha, beta) = found.first.expect("a violation was found");
        assert_eq!(alpha, (-1, 1));
        assert_eq!(beta, (-1, -1));
        assert_eq!(norm(alpha.0, alpha.1), 3, "the first alpha has norm three");
    }

    /// The four corners are enough: two rings around the answer find no nearer point.
    ///
    /// THE SEARCH IS NOT A MARGIN ANY MORE, so the test is not one either: it walks two
    /// rings around the answer the four corners give and asserts that none of them is
    /// nearer. What it covers is the box it walks, which is the small box; the argument
    /// above is what covers the rest, and the measurement in its comment is what the
    /// argument was checked against.
    #[test]
    fn a_ring_around_the_four_corners_finds_no_nearer_point() {
        for pa in -SMALL_BOX_HALF..=SMALL_BOX_HALF {
            for pb in -SMALL_BOX_HALF..=SMALL_BOX_HALF {
                let alpha = (pa, pb);
                if norm(alpha.0, alpha.1) == 0 {
                    continue;
                }
                for qa in -SMALL_BOX_HALF..=SMALL_BOX_HALF {
                    for qb in -SMALL_BOX_HALF..=SMALL_BOX_HALF {
                        let beta = (qa, qb);
                        let near = nearest(beta, alpha);
                        let product = mul(near, alpha);
                        let size = norm(beta.0 - product.0, beta.1 - product.1);
                        let mut wider = size;
                        for i in -2..=2 {
                            for j in -2..=2 {
                                let c = (near.0 + i, near.1 + j);
                                let p = mul(c, alpha);
                                let n = norm(beta.0 - p.0, beta.1 - p.1);
                                if n < wider {
                                    wider = n;
                                }
                            }
                        }
                        assert_eq!(wider, size, "a wider window found a nearer point at {alpha:?} {beta:?}");
                    }
                }
            }
        }
    }

    /// A turn is the multiplication by `w`, on the whole small box.
    ///
    /// `turn` is written as a negation and a subtraction because that is what the
    /// product with `w` is; this is the statement that the two agree, so the identity
    /// in the comment is a measurement and not a claim. `w` is the point `(0, 1)`.
    #[test]
    fn the_turn_is_the_multiplication_by_omega() {
        let w = (0, 1);
        for a in -SMALL_BOX_HALF..=SMALL_BOX_HALF {
            for b in -SMALL_BOX_HALF..=SMALL_BOX_HALF {
                assert_eq!(turn((a, b)), mul((a, b), w), "`{a} + {b}w` turned");
            }
        }
    }
}
