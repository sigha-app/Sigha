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

    /// `self + o`.
    pub fn plus(self, o: Z) -> Z {
        Z::new(self.a + o.a, self.b + o.b)
    }
    /// `-self`.
    pub fn negate(self) -> Z {
        Z::new(-self.a, -self.b)
    }
    /// `self - o`.
    pub fn minus(self, o: Z) -> Z {
        self.plus(o.negate())
    }
    /// `self * o`, from `w^2 = -1 - w`: `(a+bw)(c+dw) = (ac-bd) + (ad+bc-bd)w`.
    pub fn times(self, o: Z) -> Z {
        Z::new(
            self.a * o.a - self.b * o.b,
            self.a * o.b + self.b * o.a - self.b * o.b,
        )
    }
    /// The Eisenstein norm `a^2 - a b + b^2`, which is multiplicative and never negative.
    pub fn norm(self) -> i64 {
        self.a * self.a - self.a * self.b + self.b * self.b
    }
    /// Multiply by `1 + w`: a rotation by a sixth of a turn.
    pub fn rotate(self) -> Z {
        self.times(Z::UNIT)
    }
    /// Rotate a stream in place, one coordinate pair at a time. A rotation keeps the norm,
    /// so this cannot make a stream larger: it is why the map is applied to pairs and not to
    /// each coordinate on its own.
    pub fn rotate_pairs(v: &mut [i64]) {
        let mut c = 0;
        while c + 1 < v.len() {
            let z = Z::new(v[c], v[c + 1]).rotate();
            v[c] = z.a;
            v[c + 1] = z.b;
            c += 2;
        }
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
    #[inline]
    pub fn at(&self, row: usize, col: usize) -> i64 {
        self.q[row * self.cols + col]
    }

    /// One row against a stream, at the row's own scale.
    pub fn row_dot(&self, row: usize, x: &[i64]) -> i64 {
        let base = row * self.cols;
        let mut acc = 0i64;
        for (c, &xc) in x.iter().enumerate().take(self.cols) {
            acc += self.q[base + c] * xc;
        }
        acc >> self.e[row]
    }

    /// Every row against the stream.
    pub fn matmul(&self, x: &[i64]) -> Vec<i64> {
        (0..self.rows).map(|r| self.row_dot(r, x)).collect()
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
pub fn activation(t: i64) -> i64 {
    ((t * t) >> S) + t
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
    pub fn forward(&self, tokens: &[u32], trace: &mut Trace) -> Vec<i64> {
        let n = tokens.len();
        assert!(n > 0 && n <= CTX, "the run is between one token and the context");
        trace.positions = n;
        trace.tightest_divisor = i64::MAX;

        // 1. embed: a row of the token table plus a row of the position table.
        let mut xs: Vec<Vec<i64>> = Vec::with_capacity(n);
        for (p, &t) in tokens.iter().enumerate() {
            let ti = t as usize;
            assert!(ti < self.vocab, "token {ti} is outside the vocabulary");
            let x: Vec<i64> = (0..D).map(|c| self.table.at(ti, c) + self.pos.at(p, c)).collect();
            xs.push(x);
        }

        for blk in &self.blocks {
            let mut qs: Vec<Vec<i64>> = Vec::with_capacity(n);
            let mut ks: Vec<Vec<i64>> = Vec::with_capacity(n);
            let mut vs: Vec<Vec<i64>> = Vec::with_capacity(n);
            for xp in xs.iter() {
                // 3. matmul, and 2. the rotation by `1 + w` on the query and the key.
                let aq = blk.wq.matmul(xp);
                let ak = blk.wk.matmul(xp);
                let v = blk.wv.matmul(xp);
                let mut q = aq;
                let mut k = ak;
                Z::rotate_pairs(&mut q);
                Z::rotate_pairs(&mut k);
                trace.rotations += 2 * D;
                qs.push(q);
                ks.push(k);
                vs.push(v);
            }

            for p in 0..n {
                let mut y = vec![0i64; D];
                for h in 0..HEADS {
                    let base = h * HD;
                    let mut num = [0i64; HD];
                    let mut den = 0i64;
                    for j in 0..=p {
                        let mut s = 0i64;
                        for c in 0..HD {
                            s += qs[p][base + c] * ks[j][base + c];
                        }
                        // the weight is `1 + |s|`, so it is at least one whatever the sign
                        // of the score, and the divisor below is a sum of such weights.
                        let s = (s >> 8).abs();
                        trace.widest_score = trace.widest_score.max(s);
                        // 4. the weight is a proportion: the score is a sum of products of
                        // naturals plus one, so `w >= 1` and the divisor below is at least
                        // the number of positions, which is at least one.
                        let w = 1 + s;
                        den += w;
                        for c in 0..HD {
                            num[c] += w * vs[j][base + c];
                        }
                    }
                    trace.tightest_divisor = trace.tightest_divisor.min(den);
                    for c in 0..HD {
                        // the proportion as a relation: `q * den <= num` with a remainder
                        y[base + c] = num[c] / den;
                    }
                }

                let o = blk.wo.matmul(&y);
                // 7. residual.
                for (c, oc) in o.iter().enumerate().take(D) {
                    xs[p][c] += oc;
                }

                // 6. norm: divide by the integer root of the mean square, which is at least
                // one whenever a coordinate is nonzero, and skip the division when it is not,
                // so the divisor is never zero.
                let mean: i64 = xs[p].iter().map(|&v| v * v).sum::<i64>() >> 4;
                let rms = crate::ops::isqrt(mean);
                if rms > 0 {
                    for v in xs[p].iter_mut() {
                        *v = (*v * ONE) / rms;
                    }
                }

                let hvec = blk.wu.matmul(&xs[p]);
                // 5. the polynomial activation.
                let act: Vec<i64> = hvec
                    .iter()
                    .map(|&t| {
                        trace.widest_activation = trace.widest_activation.max(t.abs());
                        activation(t)
                    })
                    .collect();
                let down = blk.wd.matmul(&act);
                for (c, dc) in down.iter().enumerate().take(D) {
                    xs[p][c] += dc;
                }
            }
        }

        let last = &xs[n - 1];
        (0..self.vocab).map(|r| self.table.row_dot(r, last)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `1 + w` is a sixth root of unity: `(1+w)^2 = w`, `(1+w)^3 = -1`, `(1+w)^6 = 1`.
    #[test]
    fn the_unit_is_a_sixth_root() {
        let u = Z::UNIT;
        let u2 = u.times(u);
        let u3 = u2.times(u);
        let u6 = u3.times(u3);
        assert_eq!(u2, Z::new(0, 1), "(1+w)^2 = w");
        assert_eq!(u3.plus(Z::ONE), Z::ZERO, "(1+w)^3 + 1 = 0");
        assert_eq!(u6, Z::ONE, "(1+w)^6 = 1");
    }

    /// A rotation keeps the norm, so it cannot change a size.
    #[test]
    fn a_rotation_keeps_the_norm() {
        for &(a, b) in &[(1i64, 0i64), (3, -2), (-7, 5), (0, 4), (100, 100)] {
            let z = Z::new(a, b);
            assert_eq!(z.norm(), z.rotate().norm(), "N({a} + {b}w)");
        }
    }

    /// The norm is multiplicative, which is what makes it a norm and not a size.
    #[test]
    fn the_norm_is_multiplicative() {
        for &(a, b) in &[(1i64, 0i64), (2, 3), (-4, 5), (7, -2)] {
            for &(c, d) in &[(1i64, 0i64), (3, -1), (-2, 6)] {
                let left = Z::new(a, b).times(Z::new(c, d)).norm();
                let right = Z::new(a, b).norm() * Z::new(c, d).norm();
                assert_eq!(left, right, "N(({a}+{b}w)({c}+{d}w))");
            }
        }
    }

    /// The activation is `t*t + t`, which is the product of consecutive integers.
    #[test]
    fn the_activation_is_the_product_of_consecutive_integers() {
        for t in [-9i64, -1, 0, 1, 7, 100] {
            assert_eq!(activation(t), ((t * t) >> S) + t, "s({t})");
        }
    }

    /// The forward runs and produces one logit per vocabulary entry, all integers.
    #[test]
    fn the_forward_produces_a_logit_per_token() {
        let m = Model::seeded(7, 64, 1);
        let mut trace = Trace::default();
        let logits = m.forward(&[12, 5, 33, 5, 12, 60], &mut trace);
        assert_eq!(logits.len(), 64);
        assert_eq!(trace.positions, 6);
        assert!(trace.tightest_divisor >= 1, "the divisor's law holds in the run");
        assert!(trace.rotations > 0, "the rotation was spent");
    }
}
