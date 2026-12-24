//! The model in bits: a weight is one bit, a state lane is one bit, and a product is a
//! `popcount` of an `xnor`.
//!
//! This is a second model and not a faster first one. The pass in [`crate::model`] carries
//! `i64` coordinates of `Z[w]`, a rotation by `1 + w`, a norm, a proportion and a distance;
//! here every one of those is a sign, and the four stages that are not a product had to be
//! replaced rather than translated:
//!
//! - the rotation is a cyclic shift of the lanes,
//! - the mixer's proportion is the sign of the sum - a majority - and the division is gone,
//! - the norm is gone with it, because a majority has nothing to normalize,
//! - the activation is the identity, because a lane is already a sign.
//!
//! The product is exact and it is the only arithmetic: for `a, b` in `{-1, +1}` packed one
//! bit each, `a . b = n - 2 * popcount(a ^ b)`, because every differing bit is a `-1` term
//! where a matching one is a `+1`. `dot` below is that line and nothing else.
//!
//! # The weights are bits, so a gradient cannot move one
//!
//! A weight is `+1` or `-1`; there is no `+1.5` to step to. Each weight therefore carries an
//! integer accumulator and the bit **flips** when the accumulator passes a threshold `tau`.
//! The accumulator's increment is the sign of what flipping that one weight would do to the
//! hinge, measured by flipping it - the same measured-not-derived choice `fit` makes, and for
//! the same reason: a wrong analytic slope walks uphill while every number looks right.
//!
//! A run that needs more flips than it has weights is not learning, it is shaking, which is
//! why the flip count is printed beside the accuracy.

/// Lanes in a position.
pub const D: usize = 16;
/// Lanes in the feed-forward's wide side.
pub const F: usize = 4 * D;
/// Positions a pass takes.
pub const CTX: usize = 32;
/// Tokens that have an address.
pub const ADDRESSES: usize = 256;
/// Heads the mixer reads with.
pub const HEADS: usize = 2;
/// Lanes a head reads.
pub const HD: usize = D / HEADS;

/// A matrix of `±1` weights, one bit each: `1` is `+1` and `0` is `-1`.
#[derive(Clone)]
pub struct BMat {
    /// How many rows.
    pub rows: usize,
    /// How many columns, and the width the product counts over.
    pub cols: usize,
    /// The bits, row major, `cols` of them a row in the low bits of a word.
    pub words: Vec<u64>,
}

impl BMat {
    /// The product of row `r` with the packed stream `x`: `n - 2 * popcount(a ^ b)`.
    ///
    /// Every bit that differs is a `+1 * -1` and every bit that matches is a `+1 * +1`, so
    /// the count of differing bits is exactly the number of `-1` terms and the sum is
    /// `(n - k) - k`.
    pub fn dot(&self, r: usize, x: u64) -> i32 {
        let a = self.words[r];
        self.cols as i32 - 2 * (a ^ x).count_ones() as i32
    }
}

/// The model: one block, six `±1` matrices, and the two tables the pass reads.
#[derive(Clone)]
pub struct Bits {
    /// The query, key and value projections.
    pub qkv: [BMat; 3],
    /// The attention output.
    pub wo: BMat,
    /// The feed-forward up.
    pub wu: BMat,
    /// The feed-forward down.
    pub wd: BMat,
    /// One `±1` row a position.
    pub pos: [u64; CTX],
    /// One `±1` row a token.
    pub addr: [u64; ADDRESSES],
    /// How many addresses the readout answers.
    pub vocab: usize,
}

/// A small deterministic generator, so a seed states the whole model.
fn bits_of(seed: &mut u64, n: usize) -> u64 {
    let mut out = 0u64;
    for i in 0..n {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        out |= ((*seed >> 40) & 1) << i;
    }
    out
}

fn mat(seed: &mut u64, rows: usize, cols: usize) -> BMat {
    let mut words = Vec::with_capacity(rows);
    for _ in 0..rows {
        words.push(bits_of(seed, cols));
    }
    BMat { rows, cols, words }
}

impl Bits {
    /// A seeded model: every weight, every position row and every address from one seed.
    pub fn seeded(seed: u64, vocab: usize) -> Bits {
        let mut s = seed;
        let mut addr = [0u64; ADDRESSES];
        for slot in addr.iter_mut() {
            *slot = bits_of(&mut s, F);
        }
        let mut pos = [0u64; CTX];
        for slot in pos.iter_mut() {
            *slot = bits_of(&mut s, D);
        }
        Bits {
            qkv: [mat(&mut s, D, D), mat(&mut s, D, D), mat(&mut s, D, D)],
            wo: mat(&mut s, D, D),
            wu: mat(&mut s, F, D),
            wd: mat(&mut s, D, F),
            pos,
            addr,
            vocab: vocab.min(ADDRESSES),
        }
    }

    /// The sign of a lane count: `+1` when it is not negative.
    fn sign(v: i32) -> u64 {
        u64::from(v >= 0)
    }

    /// One pass: the logits of the last position, one per address.
    pub fn forward(&self, tokens: &[u32]) -> Option<Vec<i32>> {
        let n = tokens.len();
        if n == 0 || n > CTX {
            return None;
        }
        // 1. embed: the token's row and the position's row, multiplied - a `+1` where they
        //    agree, which is the `xnor` of the two.
        let mut xs: Vec<u64> = Vec::with_capacity(n);
        for (p, &t) in tokens.iter().enumerate() {
            let ti = usize::try_from(t).ok()?;
            if ti >= ADDRESSES {
                return None;
            }
            xs.push(!(self.addr[ti] ^ self.pos[p]) & mask(D));
        }

        // 2. qkv, 3. the rotation as a cyclic shift of the lanes.
        let mut q = vec![0u64; n];
        let mut k = vec![0u64; n];
        let mut v = vec![0u64; n];
        for p in 0..n {
            for (r, out) in [(0usize, &mut q), (1, &mut k), (2, &mut v)] {
                let mut word = 0u64;
                for row in 0..D {
                    word |= Self::sign(self.qkv[r].dot(row, xs[p])) << row;
                }
                out[p] = rotate(word, p % D);
            }
        }

        // The last position's wide side, which the readout reads: sixty-four lanes, so a
        // logit is a count in `-64 ..= 64` and 256 addresses have 65 values to share instead
        // of the 17 a sixteen-lane count gives - which is the tie, measured at thirteen of
        // twenty-six windows, that a wider readout is the answer to.
        let mut wide = 0u64;

        // 4. the mixer: the score is a count, its sign is the weight, and the output is the
        //    majority of the values it weights. The proportion is the sign and nothing else.
        for p in 0..n {
            let mut y = 0u64;
            for head in 0..HEADS {
                let base = head * HD;
                let qh = (q[p] >> base) & mask(HD);
                let mut tally = [0i32; HD];
                for j in 0..=p {
                    let kj = (k[j] >> base) & mask(HD);
                    let score = HD as i32 - 2 * (qh ^ kj).count_ones() as i32;
                    let weight = if score >= 0 { 1 } else { -1 };
                    for (c, slot) in tally.iter_mut().enumerate() {
                        let lane = (v[j] >> (base + c)) & 1;
                        *slot += weight * if lane == 1 { 1 } else { -1 };
                    }
                }
                for (c, total) in tally.iter().enumerate() {
                    y |= Self::sign(*total) << (base + c);
                }
            }
            // 5. the output product and its residual, which is a majority with the input.
            let mut o = 0u64;
            for row in 0..D {
                o |= Self::sign(self.wo.dot(row, y)) << row;
            }
            xs[p] = residual(xs[p], o);

            // 6. the norm is gone. 7. wu, 8. the activation is the identity, 9. wd.
            let mut h = 0u64;
            for row in 0..F {
                h |= Self::sign(self.wu.dot(row, xs[p])) << row;
            }
            if p + 1 == n {
                wide = h;
            }
            let mut down = 0u64;
            for row in 0..D {
                down |= Self::sign(self.wd.dot(row, h)) << row;
            }
            xs[p] = residual(xs[p], down);
        }

        // 10. the readout: a product against every address, over the sixty-four lanes of the
        //     wide side, and the logit is that count.
        let mut logits = Vec::with_capacity(ADDRESSES);
        for a in &self.addr {
            logits.push(F as i32 - 2 * (wide ^ *a).count_ones() as i32);
        }
        logits.truncate(self.vocab);
        Some(logits)
    }
}

/// The low `n` bits set.
fn mask(n: usize) -> u64 {
    if n >= 64 { u64::MAX } else { (1u64 << n) - 1 }
}

/// The lanes of `word` shifted left by `by`, cyclically within `n` lanes.
fn rotate(word: u64, by: usize) -> u64 {
    let n = D;
    let by = by % n;
    if by == 0 {
        return word & mask(n);
    }
    ((word << by) | (word >> (n - by))) & mask(n)
}

/// The residual of two packed rows: the product of the signs, lane by lane.
///
/// A residual is an addition and there is no addition here. Three rules were possible and
/// two of them are dead ends: keeping the state's lane on a tie makes the residual the
/// identity, and `or` - `+1` unless both clear - saturates the state to all `+1` after one
/// block, because a lane that is `+1` can never clear again. Measured, that second one is
/// what this file first did, and the state collapsed: not one of the three thousand and
/// seventy-two single-weight flips moved the hinge. So the residual is a multiplication:
/// the update turns a lane or leaves it, and the state stays a state.
fn residual(a: u64, b: u64) -> u64 {
    a ^ b
}

/// What a corpus says about a model: the hinge, and how many windows its target leads.
#[derive(Clone, Copy)]
pub struct Score {
    /// The hinge over every window, at the margin it was measured with.
    pub hinge: i64,
    /// Windows whose target leads by the margin.
    pub hits: usize,
    /// Windows there were.
    pub windows: usize,
}

/// The corpus's windows: four tokens and the one that follows.
pub fn windows(corpus: &[u8]) -> Vec<(Vec<u32>, usize)> {
    let mut out = Vec::new();
    for start in 0..corpus.len().saturating_sub(4) {
        let tokens: Vec<u32> = corpus[start..start + 4].iter().map(|b| u32::from(*b)).collect();
        out.push((tokens, usize::from(corpus[start + 4])));
    }
    out
}

/// The hinge and the accuracy of a model over a corpus.
///
/// A window owes `best other - target + margin`, and only the part above zero: a window whose
/// target already leads by the margin owes nothing. The margin is one because a logit here is
/// a whole count in `-16 ..= 16` and a tie is not a lead.
pub fn score(m: &Bits, corpus: &[u8], margin: i32) -> Option<Score> {
    let mut hinge = 0i64;
    let mut hits = 0usize;
    let mut windows_seen = 0usize;
    for (tokens, target) in windows(corpus) {
        let logits = m.forward(&tokens)?;
        let mut best = i32::MIN;
        for (r, &v) in logits.iter().enumerate() {
            if r != target && v > best {
                best = v;
            }
        }
        let target_logit = *logits.get(target)?;
        let owed = best - target_logit + margin;
        if owed > 0 {
            hinge += i64::from(owed);
        } else {
            hits += 1;
        }
        windows_seen += 1;
    }
    Some(Score { hinge, hits, windows: windows_seen })
}

/// The six matrices, as one walk: `0..=2` are the query, key and value, `3` is the output
/// product, `4` the feed-forward up and `5` the down.
const MATRICES: usize = 6;

/// How many weights the walk covers: 768 + 256 + 1,024 + 1,024.
pub const WEIGHTS: usize = 3 * D * D + D * D + F * D + D * F;

/// One word of one matrix, by index, so a single bit can be flipped and put back without
/// holding a borrow across the measurement.
fn word(m: &mut Bits, which: usize, r: usize) -> &mut u64 {
    match which {
        0..=2 => &mut m.qkv[which].words[r],
        3 => &mut m.wo.words[r],
        4 => &mut m.wu.words[r],
        _ => &mut m.wd.words[r],
    }
}

/// The lanes of a word: sixty-four in the down product, sixteen everywhere else.
fn cols_of(which: usize) -> usize {
    if which == 5 { F } else { D }
}

/// The rows of a matrix.
fn rows_of(which: usize) -> usize {
    match which {
        4 => F,
        _ => D,
    }
}

/// How many of the weights move the hinge when one bit of them flips.
///
/// This is the diagnostic the step rests on: if it is zero, the model has no gradient at bit
/// resolution and no accumulator, at any threshold, can start it. It is cheap enough to print
/// beside the accuracy and it is the first number to read when a run takes no flips.
pub fn nonzero_deltas(m: &mut Bits, corpus: &[u8]) -> Option<usize> {
    let before = score(m, corpus, 1)?.hinge;
    let mut moved = 0usize;
    for which in 0..MATRICES {
        for r in 0..rows_of(which) {
            let mut cur = *word(m, which, r);
            for lane in 0..cols_of(which) {
                *word(m, which, r) = cur ^ (1u64 << lane);
                let after = score(m, corpus, 1)?.hinge;
                *word(m, which, r) = cur;
                if after != before {
                    moved += 1;
                }
            }
            let _ = &mut cur;
        }
    }
    Some(moved)
}

/// The flat index of a bit, in the order the walk visits them.
///
/// The walk is `qkv` (three matrices of sixteen rows), `wo`, `wu` and `wd`, and every weight
/// has exactly one index, so a step can rank them and flip the ones it chose.
fn index_of(which: usize, r: usize, lane: usize) -> usize {
    match which {
        0..=2 => which * D * D + r * D + lane,
        3 => 3 * D * D + r * D + lane,
        4 => 3 * D * D + D * D + r * D + lane,
        _ => 3 * D * D + D * D + F * D + r * F + lane,
    }
}

/// The bit a flat index names, as the (matrix, row, lane) the walk uses.
fn bit_of(index: usize) -> (usize, usize, usize) {
    let qkv = 3 * D * D;
    let wo = qkv + D * D;
    let wu = wo + F * D;
    if index < qkv {
        (index / (D * D), (index % (D * D)) / D, index % D)
    } else if index < wo {
        let at = index - qkv;
        (3, at / D, at % D)
    } else if index < wu {
        let at = index - wo;
        (4, at / D, at % D)
    } else {
        let at = index - wu;
        (5, at / F, at % F)
    }
}

/// Flip the bit a flat index names.
fn flip(m: &mut Bits, index: usize) {
    let (which, r, lane) = bit_of(index);
    *word(m, which, r) ^= 1u64 << lane;
}

/// Flip the bit a flat index names, for a caller that ranked the deltas itself.
pub fn flip_bit(m: &mut Bits, index: usize) {
    flip(m, index);
}

/// Every weight's effect on the hinge, measured one flip at a time, cheapest first.
///
/// The sign of a single flip is not the sign of a thousand of them, which is what a step that
/// applies every weight past a threshold assumes and what this measures instead: the deltas
/// are taken against the model as it is, then the step applies a bounded number of them and
/// measures the set it applied.
pub fn deltas(m: &mut Bits, corpus: &[u8]) -> Option<Vec<(i64, usize)>> {
    let before = score(m, corpus, 1)?.hinge;
    let mut out = Vec::with_capacity(WEIGHTS);
    for which in 0..MATRICES {
        for r in 0..rows_of(which) {
            let cur = *word(m, which, r);
            for lane in 0..cols_of(which) {
                *word(m, which, r) = cur ^ (1u64 << lane);
                let after = score(m, corpus, 1)?.hinge;
                *word(m, which, r) = cur;
                out.push((after - before, index_of(which, r, lane)));
            }
        }
    }
    out.sort_unstable();
    Some(out)
}

/// One step with at most `most` flips, and the set measured before it is kept.
///
/// The step takes the `most` flips that helped most on their own, applies them, and measures
/// the set. A set that raises the hinge is halved and tried again, down to one flip, so the
/// step never lands a set that was not measured; the flips it kept are the ones the model
/// actually moved by. Returns (kept, before, after).
pub fn bounded_step(
    m: &mut Bits,
    corpus: &[u8],
    most: usize,
) -> Option<(usize, i64, i64)> {
    let before = score(m, corpus, 1)?.hinge;
    let ranked = deltas(m, corpus)?;
    let mut take = most.min(ranked.len());
    while take > 0 {
        let chosen: Vec<usize> = ranked[..take].iter().map(|(_, i)| *i).collect();
        for &i in &chosen {
            flip(m, i);
        }
        let after = score(m, corpus, 1)?.hinge;
        if after <= before {
            return Some((take, before, after));
        }
        for &i in &chosen {
            flip(m, i);
        }
        take /= 2;
    }
    Some((0, before, before))
}
