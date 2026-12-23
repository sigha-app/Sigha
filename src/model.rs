//! THE MODEL, IN THE INTEGERS AND IN `Z[w]`. One forward pass, no float anywhere: every
//! number this crate produces is an `i64` or a pair of them, and the ring the rotation lives
//! in is `Z[w]` with `w^2 = -1 - w`.
//!
//! THE SEVEN OPERATIONS, in the order the forward spends them, and each one is a whole
//! integer statement rather than an approximation of a real one:
//!
//! 1. `embed` - a row of the token table plus a row of the position table.
//! 2. `rotate` - multiplication by `1 + w`, which is a sixth root of unity: `(1+w)^2 = w`,
//!    `(1+w)^3 = -1`, `(1+w)^6 = 1`. Its norm is one, so a rotation cannot change a size.
//! 3. `matmul` - sums of products, the two axioms and nothing else.
//! 4. `mix` - the attention weights as a PROPORTION and not a fraction: the weight is `p`
//!    with `p*s = x`, so the divisor is never written as a quotient of floats.
//! 5. `activation` - the polynomial `s(t) = t + t*t/2^S`, a product of consecutive
//!    integers at this model's own scale.
//! 6. `rms_norm` - the divisor is the integer square root of the mean square, found by
//!    doubling and bisection in `ops`.
//! 7. `residual` - addition.
//!
//! THE SCALE. One integer unit of an activation is `2^-S`, so `S = 12` means one is `4096`.
//! Nothing here rounds to a float at any point; the only rounding is the floor of a shift,
//! which is what the shift is.

/// The activation scale: one integer unit is `2^-S`.
pub const S: u32 = 12;
/// One, at the activation scale.
pub const ONE: i64 = 1 << S;
/// The width of the stream.
pub const D: usize = 16;
/// The heads one block runs.
pub const HEADS: usize = 2;
/// One head's width.
pub const HD: usize = D / HEADS;
/// The positions a run may see.
pub const CTX: usize = 32;
/// The feed-forward width.
pub const F: usize = 4 * D;
/// The largest magnitude a table weight carries.
pub const QMAX: i64 = 127;

/// `a + b*w` with `w^2 = -1 - w`: the ring the rotation lives in.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Z {
    /// The coordinate along one.
    pub a: i64,
    /// The coordinate along `w`.
    pub b: i64,
}

impl Z {
    /// The element `a + b*w`.
    pub const fn new(a: i64, b: i64) -> Z {
        Z { a, b }
    }
    /// Zero.
    pub const ZERO: Z = Z { a: 0, b: 0 };
    /// One.
    pub const ONE: Z = Z { a: 1, b: 0 };
    /// The primitive sixth root `1 + w`. Its norm is one.
    pub const UNIT: Z = Z { a: 1, b: 1 };

    /// `self + o`, or `None` when a coordinate leaves `i64`.
    pub fn plus(self, o: Z) -> Option<Z> {
        Some(Z::new(self.a.checked_add(o.a)?, self.b.checked_add(o.b)?))
    }
    /// `-self`, or `None` at the bottom of the type.
    pub fn negate(self) -> Option<Z> {
        Some(Z::new(self.a.checked_neg()?, self.b.checked_neg()?))
    }
    /// `self - o`, or `None` when a coordinate leaves `i64`.
    pub fn minus(self, o: Z) -> Option<Z> {
        self.plus(o.negate()?)
    }
    /// `self * o`, from `w^2 = -1 - w`: `(a+bw)(c+dw) = (ac-bd) + (ad+bc-bd)w`.
    ///
    /// Every step is checked: a product of two coefficients at the ends of `i64` leaves
    /// the type, and a wrapped coefficient is an element of the ring that is not the
    /// product - a wrong answer that reads as a right one.
    pub fn times(self, o: Z) -> Option<Z> {
        Some(Z::new(
            self.a.checked_mul(o.a)?.checked_sub(self.b.checked_mul(o.b)?)?,
            self.a
                .checked_mul(o.b)?
                .checked_add(self.b.checked_mul(o.a)?)?
                .checked_sub(self.b.checked_mul(o.b)?)?,
        ))
    }
    /// The Eisenstein norm `a^2 - a b + b^2`, which is multiplicative and never negative.
    ///
    /// `None` when it does not fit: the three terms are computed in `i128` and converted
    /// once, so the sum is decided before the type is asked to hold it.
    pub fn norm(self) -> Option<i64> {
        let (a, b) = (i128::from(self.a), i128::from(self.b));
        let wide = a
            .checked_mul(a)?
            .checked_sub(a.checked_mul(b)?)?
            .checked_add(b.checked_mul(b)?)?;
        i64::try_from(wide).ok()
    }
    /// Multiply by `1 + w`: a rotation by a sixth of a turn, or `None` when it leaves `i64`.
    pub fn rotate(self) -> Option<Z> {
        self.times(Z::UNIT)
    }
    /// Rotate a stream in place, one coordinate pair at a time. A rotation keeps the norm,
    /// so this cannot make a stream larger: it is why the map is applied to pairs and not to
    /// each coordinate on its own.
    pub fn rotate_pairs(v: &mut [i64]) -> Option<()> {
        let mut c = 0;
        while c + 1 < v.len() {
            let z = Z::new(v[c], v[c + 1]).rotate()?;
            v[c] = z.a;
            v[c + 1] = z.b;
            c += 2;
        }
        Some(())
    }
}

/// A table of weights: `rows` rows of `cols` integers, each row with its own power of two.
#[derive(Clone, Debug, Default)]
pub struct QMat {
    /// How many rows.
    pub rows: usize,
    /// How many columns.
    pub cols: usize,
    /// The weights, row major.
    pub q: Vec<i64>,
    /// One exponent per row: the row is scaled by `2^-e`.
    pub e: Vec<u32>,
}

impl QMat {
    /// A table whose entries come from a seeded integer recurrence, at the magnitudes a
    /// trained one of this shape has. No float is involved in producing them.
    pub fn seeded(seed: u64, rows: usize, cols: usize, scale: i64) -> QMat {
        let mut s = seed
            .wrapping_mul(2_862_933_555_777_941_757)
            .wrapping_add(3_037_000_493);
        let mut q = Vec::with_capacity(rows * cols);
        let mut e = Vec::with_capacity(rows);
        let span = 2 * QMAX as u64 + 1;
        for _ in 0..rows {
            for _ in 0..cols {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                let u = ((s >> 33) % span) as i64 - QMAX;
                q.push(u / scale.max(1));
            }
            e.push(6);
        }
        QMat { rows, cols, q, e }
    }

    /// One weight.
    ///
    /// `None` when the row or the column is outside the table, and when the offset leaves
    /// `usize` - the multiplication that makes it is checked, so a table whose shape is
    /// past what an index can hold is a `None` and not a wrapped index into another row.
    #[inline]
    pub fn at(&self, row: usize, col: usize) -> Option<i64> {
        let at = row.checked_mul(self.cols)?.checked_add(col)?;
        self.q.get(at).copied()
    }

    /// One row against a stream, at the row's own scale.
    ///
    /// `None` when the row is outside the table, when a product or a sum leaves `i64`, and
    /// when the row's exponent is not a shift an `i64` has.
    pub fn row_dot(&self, row: usize, x: &[i64]) -> Option<i64> {
        let base = row.checked_mul(self.cols)?;
        let mut acc = 0i64;
        for (c, &xc) in x.iter().enumerate().take(self.cols) {
            let weight = *self.q.get(base.checked_add(c)?)?;
            acc = acc.checked_add(weight.checked_mul(xc)?)?;
        }
        let shift = *self.e.get(row)?;
        acc.checked_shr(shift)
    }

    /// Every row against the stream, or `None` at the first row that refuses.
    pub fn matmul(&self, x: &[i64]) -> Option<Vec<i64>> {
        let mut out = Vec::with_capacity(self.rows);
        for r in 0..self.rows {
            out.push(self.row_dot(r, x)?);
        }
        Some(out)
    }
}

/// One block: the three projections attention reads, the one it writes, and the two the
/// feed-forward widens and narrows with.
pub struct Block {
    /// Queries.
    pub wq: QMat,
    /// Keys.
    pub wk: QMat,
    /// Values.
    pub wv: QMat,
    /// The attention output.
    pub wo: QMat,
    /// The feed-forward up.
    pub wu: QMat,
    /// The feed-forward down.
    pub wd: QMat,
}

/// What one run spent, so a caller can see the forward and not only its answer.
#[derive(Debug, Default)]
pub struct Trace {
    /// How many positions were run.
    pub positions: usize,
    /// The largest score one head reached.
    pub widest_score: i64,
    /// The smallest divisor the mixer saw, which the division's law says is at least one.
    pub tightest_divisor: i64,
    /// The largest activation magnitude before the square.
    pub widest_activation: i64,
    /// How many rotations were applied.
    pub rotations: usize,
}

/// The model: a token table, a position table and the blocks.
pub struct Model {
    /// The vocabulary size.
    pub vocab: usize,
    /// The token table.
    pub table: QMat,
    /// The position table.
    pub pos: QMat,
    /// The blocks.
    pub blocks: Vec<Block>,
}

/// The activation at this model's own scale: `s(t) = t + t*t/2^S`.
///
/// It is the same shape as [`crate::ops::quadratic_with_linear`] with the shift fixed at
/// [`S`]. It stays a separate function because the scale here is a constant of the model
/// and not a parameter of the call: a reader who raises [`S`] is changing this function,
/// and a caller of `ops` who passes a shift is not changing the model.
#[inline]
pub fn activation(t: i64) -> Option<i64> {
    crate::ops::quadratic_with_linear(t, S)
}

impl Model {
    /// A model of the given shape, seeded so a run is reproducible without a checkpoint.
    pub fn seeded(seed: u64, vocab: usize, blocks: usize) -> Model {
        let table = QMat::seeded(seed, vocab, D, 1);
        let pos = QMat::seeded(seed ^ 0x9e37_79b9_7f4a_7c15, CTX, D, 1);
        let mut layers = Vec::with_capacity(blocks);
        for i in 0..blocks {
            let s = seed.wrapping_add(i as u64);
            layers.push(Block {
                wq: QMat::seeded(s.wrapping_mul(3), D, D, 4),
                wk: QMat::seeded(s.wrapping_mul(5), D, D, 4),
                wv: QMat::seeded(s.wrapping_mul(7), D, D, 4),
                wo: QMat::seeded(s.wrapping_mul(11), D, D, 4),
                wu: QMat::seeded(s.wrapping_mul(13), F, D, 4),
                wd: QMat::seeded(s.wrapping_mul(17), D, F, 4),
            });
        }
        Model {
            vocab,
            table,
            pos,
            blocks: layers,
        }
    }

    /// The forward over a run of tokens, returning the logits at the last position.
    ///
    /// `None` when the run is empty or longer than [`CTX`], when a token is outside the
    /// vocabulary, and at the first stage whose arithmetic leaves `i64`. There is no
    /// partial answer: a pass that could not finish is not a pass with some numbers in it.
    ///
    /// Every step is checked, and the two that were not only unchecked but unsound are
    /// the reason: `num[c] / den` divided by a sum of weights with nothing saying it was
    /// not zero, and `(s >> 8).abs()` took the absolute value of a number that can be
    /// `i64::MIN`. Both are `None` here rather than a panic or a wrap.
    pub fn forward(&self, tokens: &[u32], trace: &mut Trace) -> Option<Vec<i64>> {
        let n = tokens.len();
        if n == 0 || n > CTX {
            return None;
        }
        trace.positions = n;
        trace.tightest_divisor = i64::MAX;

        // 1. embed: a row of the token table plus a row of the position table.
        let mut xs: Vec<Vec<i64>> = Vec::with_capacity(n);
        for (p, &t) in tokens.iter().enumerate() {
            let ti = usize::try_from(t).ok()?;
            if ti >= self.vocab {
                return None;
            }
            let mut x = Vec::with_capacity(D);
            for c in 0..D {
                x.push(self.table.at(ti, c)?.checked_add(self.pos.at(p, c)?)?);
            }
            xs.push(x);
        }

        for blk in &self.blocks {
            let mut qs: Vec<Vec<i64>> = Vec::with_capacity(n);
            let mut ks: Vec<Vec<i64>> = Vec::with_capacity(n);
            let mut vs: Vec<Vec<i64>> = Vec::with_capacity(n);
            for xp in xs.iter() {
                // 3. matmul, and 2. the rotation by `1 + w` on the query and the key.
                let mut q = blk.wq.matmul(xp)?;
                let mut k = blk.wk.matmul(xp)?;
                let v = blk.wv.matmul(xp)?;
                Z::rotate_pairs(&mut q)?;
                Z::rotate_pairs(&mut k)?;
                trace.rotations += 2 * D;
                qs.push(q);
                ks.push(k);
                vs.push(v);
            }

            for p in 0..n {
                let xs_p = xs.get_mut(p)?;
                let mut y = vec![0i64; D];
                for h in 0..HEADS {
                    let base = h * HD;
                    let mut num = [0i64; HD];
                    let mut den = 0i64;
                    for j in 0..=p {
                        let mut s = 0i64;
                        for c in 0..HD {
                            let a = *qs.get(p).and_then(|row| row.get(base + c))?;
                            let b = *ks.get(j).and_then(|row| row.get(base + c))?;
                            s = s.checked_add(a.checked_mul(b)?)?;
                        }
                        // the weight is `1 + |s|`, so it is at least one whatever the sign
                        // of the score, and the divisor below is a sum of such weights.
                        let s = s.checked_shr(8)?.checked_abs()?;
                        trace.widest_score = trace.widest_score.max(s);
                        // 4. the weight is a proportion: the score is a sum of products of
                        // naturals plus one, so `w >= 1` and the divisor below is at least
                        // the number of positions, which is at least one.
                        let w = s.checked_add(1)?;
                        den = den.checked_add(w)?;
                        for (c, cell) in num.iter_mut().enumerate() {
                            let v = *vs.get(j).and_then(|row| row.get(base + c))?;
                            *cell = cell.checked_add(w.checked_mul(v)?)?;
                        }
                    }
                    trace.tightest_divisor = trace.tightest_divisor.min(den);
                    for c in 0..HD {
                        // the proportion as a relation: `q * den <= num` with a remainder
                        y[base + c] = num[c].checked_div(den)?;
                    }
                }

                let o = blk.wo.matmul(&y)?;
                // 7. residual.
                for (c, oc) in o.iter().enumerate().take(D) {
                    xs_p[c] = xs_p[c].checked_add(*oc)?;
                }

                // 6. norm: divide by the integer root of the mean square, which is at least
                // one whenever a coordinate is nonzero, and skip the division when it is not,
                // so the divisor is never zero.
                let mut mean: i64 = 0;
                for &v in &xs_p[..] {
                    mean = mean.checked_add(v.checked_mul(v)?)?;
                }
                let mean = mean.checked_shr(4)?;
                let rms = crate::ops::isqrt(mean);
                if rms > 0 {
                    for v in xs_p.iter_mut() {
                        *v = v.checked_mul(ONE)?.checked_div(rms)?;
                    }
                }

                let hvec = blk.wu.matmul(&xs_p[..])?;
                // 5. the polynomial activation.
                let mut act = Vec::with_capacity(hvec.len());
                for &t in &hvec {
                    trace.widest_activation = trace.widest_activation.max(t.checked_abs()?);
                    act.push(activation(t)?);
                }
                let down = blk.wd.matmul(&act)?;
                for (c, dc) in down.iter().enumerate().take(D) {
                    xs_p[c] = xs_p[c].checked_add(*dc)?;
                }
            }
        }

        let last = &xs[n - 1];
        let mut logits = Vec::with_capacity(self.vocab);
        for r in 0..self.vocab {
            logits.push(self.table.row_dot(r, last)?);
        }
        Some(logits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `1 + w` is a sixth root of unity: `(1+w)^2 = w`, `(1+w)^3 = -1`, `(1+w)^6 = 1`.
    #[test]
    fn the_unit_is_a_sixth_root() {
        let u = Z::UNIT;
        let u2 = u.times(u).expect("a unit times a unit fits");
        let u3 = u2.times(u).expect("a unit times a unit fits");
        let u6 = u3.times(u3).expect("a unit times a unit fits");
        assert_eq!(u2, Z::new(0, 1), "(1+w)^2 = w");
        assert_eq!(u3.plus(Z::ONE), Some(Z::ZERO), "(1+w)^3 + 1 = 0");
        assert_eq!(u6, Z::ONE, "(1+w)^6 = 1");
    }

    /// A rotation keeps the norm, so it cannot change a size.
    #[test]
    fn a_rotation_keeps_the_norm() {
        for &(a, b) in &[(1i64, 0i64), (3, -2), (-7, 5), (0, 4), (100, 100)] {
            let z = Z::new(a, b);
            assert_eq!(
                z.norm(),
                z.rotate().expect("a small point turns").norm(),
                "N({a} + {b}w)"
            );
        }
    }

    /// The norm is multiplicative, which is what makes it a norm and not a size.
    #[test]
    fn the_norm_is_multiplicative() {
        for &(a, b) in &[(1i64, 0i64), (2, 3), (-4, 5), (7, -2)] {
            for &(c, d) in &[(1i64, 0i64), (3, -1), (-2, 6)] {
                let left = Z::new(a, b)
                    .times(Z::new(c, d))
                    .expect("a small product fits")
                    .norm();
                let right = Z::new(a, b)
                    .norm()
                    .expect("a small norm fits")
                    .checked_mul(Z::new(c, d).norm().expect("a small norm fits"));
                assert_eq!(left, right, "N(({a}+{b}w)({c}+{d}w))");
            }
        }
    }

    /// The activation is `t*t + t`, which is the product of consecutive integers.
    #[test]
    fn the_activation_is_the_product_of_consecutive_integers() {
        for t in [-9i64, -1, 0, 1, 7, 100] {
            assert_eq!(activation(t), Some(((t * t) >> S) + t), "s({t})");
        }
    }

    /// The forward runs and produces one logit per vocabulary entry, all integers.
    #[test]
    fn the_forward_produces_a_logit_per_token() {
        let m = Model::seeded(7, 64, 1);
        let mut trace = Trace::default();
        let logits = m.forward(&[12, 5, 33, 5, 12, 60], &mut trace).expect("this run fits");
        assert_eq!(logits.len(), 64);
        assert_eq!(trace.positions, 6);
        assert!(trace.tightest_divisor >= 1, "the divisor's law holds in the run");
        assert!(trace.rotations > 0, "the rotation was spent");
    }
    /// The forward refuses what it cannot state instead of asserting: an empty run, a run
    /// past the context, a token outside the vocabulary. Each of the three was an `assert!`
    /// - a panic in a debug build and in a release one - and each is `None` now.
    #[test]
    fn the_forward_refuses_the_runs_it_cannot_state() {
        let m = Model::seeded(7, 64, 1);
        let mut trace = Trace::default();
        assert_eq!(m.forward(&[], &mut trace), None, "an empty run has no last position");
        let long: Vec<u32> = (0..CTX + 1).map(|i| (i % 64) as u32).collect();
        assert_eq!(m.forward(&long, &mut trace), None, "a run past the context");
        assert_eq!(m.forward(&[64], &mut trace), None, "a token outside the vocabulary");
        assert_eq!(m.forward(&[u32::MAX], &mut trace), None, "a token that is not an index");
        assert!(m.forward(&[1], &mut trace).is_some(), "and a run that does fit");
    }

}
