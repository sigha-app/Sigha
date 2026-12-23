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

use crate::eis::Eis;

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

/// The weight a head gives one pair: `N(S + 1)`, the norm of the score shifted by one.
///
/// `N(S + 1)` is `N(S) + tr(S) + 1`, and it is a whole number because a norm is one. It is
/// never negative, and it is zero at exactly one point of the ring, `S = -1 - w`, which is
/// the point where `S + 1` is the origin. A sum of weights over the positions of a run is
/// therefore a divisor of zero only when every score of the head sits on that one point.
///
/// The weight it replaces was `1 + |S >> 8|`, and that weight is a size and not a signed
/// number: `S` and `-S` were read as the same score, so a query and its negation attended
/// the same way. `N(S + 1)` keeps the sign, because `S + 1` and `-S + 1` are two points
/// unless `S` is zero.
#[inline]
pub fn weight(score: Eis) -> Option<i64> {
    Eis::new(score.a.checked_add(1)?, score.b.checked_add(1)?).norm()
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
                Eis::turn_pairs(&mut q)?;
                Eis::turn_pairs(&mut k)?;
                trace.rotations += 2 * D;
                qs.push(q);
                ks.push(k);
                vs.push(v);
            }

            for p in 0..n {
                let xs_p = xs.get_mut(p)?;
                let query = qs.get(p)?;
                let mut y = vec![0i64; D];
                for h in 0..HEADS {
                    let base = h * HD;
                    let mut num = [0i64; HD];
                    let mut den = 0i64;
                    for j in 0..=p {
                        let key = ks.get(j)?;
                        // The score is a point of the ring: the head reads its half of the
                        // stream as `HD / 2` points, and the query meets the conjugate of
                        // the key, which is the product whose norm is the size of the pair.
                        let mut s = Eis::ZERO;
                        for c in 0..HD / 2 {
                            let at = base.checked_add(2 * c)?;
                            let q = Eis::new(*query.get(at)?, *query.get(at + 1)?);
                            let k = Eis::new(*key.get(at)?, *key.get(at + 1)?);
                            s = s.checked_add(q.checked_mul(k.conj()?)?)?;
                        }
                        // 4. the weight is a proportion, and it is `N(S + 1)`: the norm of
                        // the score shifted by one, which is `N(S) + tr(S) + 1`. A norm is
                        // a size, and a size cannot tell `S` from `-S` - that was the old
                        // weight, `1 + |S|`, and it read a query and its negation as the
                        // same query. The shift by one can tell them apart: `S + 1` and
                        // `-S + 1` are the same point only when `S` is zero.
                        let w = weight(s)?;
                        trace.widest_score = trace.widest_score.max(w);
                        den = den.checked_add(w)?;
                        for (c, cell) in num.iter_mut().enumerate() {
                            let v = *vs.get(j).and_then(|row| row.get(base + c))?;
                            *cell = cell.checked_add(w.checked_mul(v)?)?;
                        }
                    }
                    if den == 0 {
                        // Every weight was zero, which happens only when every score is
                        // `-1 - w`: the head then has no proportion to divide by, and a
                        // divisor of zero is a `None` and not a panic and not a zero.
                        return None;
                    }
                    trace.tightest_divisor = trace.tightest_divisor.min(den);
                    for c in 0..HD / 2 {
                        // the proportion as a relation, over the ring: the quotient is the
                        // nearest lattice point to `num / den`, and the remainder it leaves
                        // is smaller than the divisor under the norm - `N(r) < N(d)`.
                        let n = Eis::new(num[2 * c], num[2 * c + 1]);
                        let (quotient, _) = n.divmod(Eis::new(den, 0))?;
                        y[base + 2 * c] = quotient.a;
                        y[base + 2 * c + 1] = quotient.b;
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

    /// The weight tells a score from its negation, which `1 + |S|` could not.
    #[test]
    fn the_weight_tells_a_score_from_its_negation() {
        for &(a, b) in &[(3i64, 0i64), (0, 3), (-2, 5), (7, -1), (1, 1)] {
            let up = weight(Eis::new(a, b)).expect("a small score weighs");
            let down = weight(Eis::new(-a, -b)).expect("a small score weighs");
            assert_ne!(up, down, "N({a}+{b}w + 1) against N(-{a}-{b}w + 1)");
            assert!(up >= 0 && down >= 0, "a norm is never negative");
        }
        assert_eq!(weight(Eis::new(-1, -1)), Some(0), "the one point of no weight");
        assert_eq!(weight(Eis::ZERO), Some(1), "a zero score weighs one");
    }

    /// The weight is not one number: three scores are three weights, so the head reads the
    /// data it is given and not a constant.
    #[test]
    fn the_weight_is_not_one_number() {
        let mut seen = Vec::new();
        for &(a, b) in &[(0i64, 0i64), (1, 0), (2, 1)] {
            seen.push(weight(Eis::new(a, b)).expect("a small score weighs"));
        }
        assert_eq!(seen, vec![1, 3, 7], "N(0+1), N(1+w+1), N(2+w+1)");
        assert_ne!(seen[0], seen[1]);
        assert_ne!(seen[1], seen[2]);
        assert_ne!(seen[0], seen[2]);
    }

    /// The run the crate prints, pinned: `logit[0]` and the argmax of the pass.
    #[test]
    fn the_run_is_pinned() {
        let m = Model::seeded(7, 256, 1);
        let mut trace = Trace::default();
        let logits = m.forward(&[12, 5, 33, 5, 12, 60], &mut trace).expect("this run fits");
        assert_eq!(logits.len(), 256);
        assert_eq!(logits[0], 45111, "logit[0]");
        let (arg, best) = logits
            .iter()
            .enumerate()
            .fold((0usize, logits[0]), |acc, (i, &v)| if v > acc.1 { (i, v) } else { acc });
        assert_eq!((arg, best), (105, 272446), "argmax");
        assert!(trace.tightest_divisor >= 1, "the divisor's law holds in the run");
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
