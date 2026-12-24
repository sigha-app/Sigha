//! The model on the lattice: a lane is a point of `Z[w]` in six-bit coordinates, a weight is
//! the same, and a product is the ring's product and not an `xnor`.
//!
//! A bit threw the algebra away. `±1` is two points of a lattice that has three coordinates a
//! lane and six bits of precision, and the product of two of its points is bilinear in those
//! coordinates:
//!
//! ```text
//! (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w,   w^2 = -1 - w
//! ```
//!
//! so a lane is two coordinates and the third is the one they imply, `c = -a - b`. The norm is
//! `a^2 - a b + b^2`, and that is the readout: a logit is minus the norm of the difference
//! between the state and an address, which is a distance and not a count, and a distance over
//! these coordinates separates the addresses a count cannot.
//!
//! # What is six bits and what is not
//!
//! A **weight** is six bits a coordinate, `-32 ..= 31`. The **state** is not: it is carried in
//! `i64` through the pass and rounded once, where the pass divides - the mixer's weighted
//! average - and at the readout, where the norm is taken. Rounding the state at every stage is
//! how a lattice model loses the thing this file exists to keep.


/// Lanes in a position.
pub const D: usize = 16;
/// Lanes in the feed-forward's wide side, and the width the readout reads.
pub const F: usize = 64;
/// Positions a pass takes.
pub const CTX: usize = 32;
/// Tokens that have an address.
pub const ADDRESSES: usize = 256;
/// Heads the mixer reads with.
pub const HEADS: usize = 2;
/// Lanes a head reads.
pub const HD: usize = D / HEADS;
/// The largest coordinate a weight carries: six bits, signed.
pub const QMAX: i64 = 31;

/// A point of `Z[w]`: two coordinates, and the third is their negative sum.
pub type Point = [i64; 2];

/// The ring's product.
pub fn mul(a: Point, b: Point) -> Point {
    [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1]]
}

/// The conjugate: `conj(a + b w) = (a - b) - b w`.
pub fn conj(a: Point) -> Point {
    [a[0] - a[1], -a[1]]
}

/// The norm, `a^2 - a b + b^2`.
pub fn norm(a: Point) -> i64 {
    a[0] * a[0] - a[0] * a[1] + a[1] * a[1]
}

/// A matrix of six-bit points.
#[derive(Clone)]
pub struct LMat {
    /// Rows.
    pub rows: usize,
    /// Columns.
    pub cols: usize,
    /// The weights, row major.
    pub q: Vec<Point>,
}

/// The model: one block, six matrices, and the two tables the pass reads.
#[derive(Clone)]
pub struct Lattice {
    /// The query, key and value projections.
    pub qkv: [LMat; 3],
    /// The attention output.
    pub wo: LMat,
    /// The feed-forward up.
    pub wu: LMat,
    /// The feed-forward down.
    pub wd: LMat,
    /// One point a position.
    pub pos: Vec<Point>,
    /// One point a token.
    pub addr: Vec<Point>,
}

fn next(seed: &mut u64) -> i64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*seed >> 33) % 64) as i64 - 32
}

/// A coordinate of a weight: the six-bit range, or the eight-bit one the comparison is read
/// against. Six bits a coordinate is the representation; eight is what it costs in precision.
fn coord(seed: &mut u64, range: i64) -> i64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*seed >> 33) as i64 % (2 * range + 1)) - range
}

fn mat(seed: &mut u64, rows: usize, cols: usize, range: i64) -> LMat {
    let mut q = Vec::with_capacity(rows * cols);
    for _ in 0..rows * cols {
        q.push([coord(seed, range), coord(seed, range)]);
    }
    LMat { rows, cols, q }
}

impl Lattice {
    /// A seeded model.
    pub fn seeded(seed: u64) -> Lattice {
        Lattice::seeded_with(seed, QMAX)
    }

    /// A seeded model whose weights are `-range ..= range` a coordinate.
    pub fn seeded_with(seed: u64, range: i64) -> Lattice {
        let mut s = seed;
        let mut addr = Vec::with_capacity(ADDRESSES);
        for _ in 0..ADDRESSES {
            addr.push([next(&mut s), next(&mut s)]);
        }
        let mut pos = Vec::with_capacity(CTX);
        for _ in 0..CTX {
            pos.push([next(&mut s), next(&mut s)]);
        }
        Lattice {
            qkv: [
                mat(&mut s, D, D, range),
                mat(&mut s, D, D, range),
                mat(&mut s, D, D, range),
            ],
            wo: mat(&mut s, D, D, range),
            wu: mat(&mut s, F, D, range),
            wd: mat(&mut s, D, F, range),
            pos,
            addr,
        }
    }

    /// One row of a matrix against a stream: the sum of the ring's products.
    fn dot(&self, which: usize, row: usize, x: &[Point]) -> Point {
        let m = match which {
            0..=2 => &self.qkv[which],
            3 => &self.wo,
            4 => &self.wu,
            _ => &self.wd,
        };
        let base = row * m.cols;
        let mut out = [0i64, 0];
        for c in 0..m.cols {
            let p = mul(m.q[base + c], x[c]);
            out[0] += p[0];
            out[1] += p[1];
        }
        out
    }

    /// One pass: the logits of the last position, one per address.
    pub fn forward(&self, tokens: &[u32]) -> Option<Vec<i64>> {
        self.forward_readout(tokens, &self.addr)
    }

    /// The same pass against a readout table of the caller's choosing, so a window can read
    /// from its own slice of the addresses and not from the shared one.
    pub fn forward_readout(&self, tokens: &[u32], table: &[Point]) -> Option<Vec<i64>> {
        let n = tokens.len();
        if n == 0 || n > CTX {
            return None;
        }
        let mut xs: Vec<Vec<Point>> = Vec::with_capacity(n);
        for (p, &t) in tokens.iter().enumerate() {
            let ti = usize::try_from(t).ok()?;
            let a = *self.addr.get(ti)?;
            let pos = *self.pos.get(p)?;
            let mut lanes = Vec::with_capacity(D);
            for lane in 0..D {
                lanes.push([a[0] + pos[0] + lane as i64, a[1] + pos[1]]);
            }
            xs.push(lanes);
        }
        // the query, key and value, and the rotation by 1 + w
        let mut q = vec![Vec::new(); n];
        let mut k = vec![Vec::new(); n];
        let mut v = vec![Vec::new(); n];
        for p in 0..n {
            for (which, out) in [(0usize, &mut q), (1, &mut k), (2, &mut v)] {
                let mut lanes = Vec::with_capacity(D);
                for row in 0..D {
                    let turned = mul([1, 1], self.dot(which, row, &xs[p]));
                    lanes.push(turned);
                }
                out[p] = lanes;
            }
        }
        let mut wide: Vec<Point> = Vec::new();
        for p in 0..n {
            let mut y = vec![[0i64, 0]; D];
            for head in 0..HEADS {
                let base = head * HD;
                let mut tally = [[0i64, 0]; HD];
                let mut weights = 0i64;
                for j in 0..=p {
                    let mut score = [0i64, 0];
                    for c in 0..HD {
                        let s = mul(q[p][base + c], conj(k[j][base + c]));
                        score[0] += s[0];
                        score[1] += s[1];
                    }
                    // the weight is the norm of the score moved by one, which is the lattice's
                    // own measure of how much this key matters, and it is never negative
                    let w = norm([score[0] + 1, score[1]]);
                    weights += w;
                    for c in 0..HD {
                        tally[c][0] += w * v[j][base + c][0];
                        tally[c][1] += w * v[j][base + c][1];
                    }
                }
                // one rounding, here: the weighted average, divided by the total weight
                if weights > 0 {
                    for c in 0..HD {
                        y[base + c] = [tally[c][0] / weights, tally[c][1] / weights];
                    }
                }
            }
            let mut o = vec![[0i64, 0]; D];
            for (row, slot) in o.iter_mut().enumerate() {
                *slot = self.dot(3, row, &y);
            }
            for lane in 0..D {
                xs[p][lane] = [xs[p][lane][0] + o[lane][0], xs[p][lane][1] + o[lane][1]];
            }
            let mut h = vec![[0i64, 0]; F];
            for (row, slot) in h.iter_mut().enumerate() {
                *slot = self.dot(4, row, &xs[p]);
            }
            if p + 1 == n {
                wide = h.clone();
            }
            let mut down = vec![[0i64, 0]; D];
            for (row, slot) in down.iter_mut().enumerate() {
                *slot = self.dot(5, row, &h);
            }
            for lane in 0..D {
                xs[p][lane] = [xs[p][lane][0] + down[lane][0], xs[p][lane][1] + down[lane][1]];
            }
        }
        // the readout: minus the norm of the difference, one per address
        let mut logits = Vec::with_capacity(table.len());
        for a in table {
            let mut sum = 0i64;
            for w in &wide {
                sum += norm([w[0] - a[0], w[1] - a[1]]);
            }
            logits.push(-sum);
        }
        Some(logits)
    }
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

/// The distribution the readout implies: `softmax` over the logits, at the temperature the
/// caller sets.
///
/// A logit here is a norm and its range is thousands, so an unnormalised `exp` is one-hot for
/// every window and `sharp` is what puts the ranking in it: at the logits' own spread the
/// distribution is a flat line, at sixty-four times it two or three addresses hold it, and the
/// entropy says which.
pub fn softmax(logits: &[i64], sharp: f64) -> Vec<f64> {
    let max = logits.iter().copied().max().unwrap_or(0);
    let min = logits.iter().copied().min().unwrap_or(0);
    let spread = (max - min).max(1) as f64;
    let mut p: Vec<f64> = logits
        .iter()
        .map(|&v| ((((v - max) as f64) / spread) * sharp).exp())
        .collect();
    let sum: f64 = p.iter().sum();
    if sum > 0.0 {
        for x in &mut p {
            *x /= sum;
        }
    }
    p
}

/// The readout as a probability per address: the interface a step is read from.
pub fn readout_prob(m: &Lattice, tokens: &[u32], sharp: f64) -> Option<Vec<f64>> {
    let logits = m.forward(tokens)?;
    Some(softmax(&logits, sharp))
}

/// Where the target sits among the addresses, counting from one.
pub fn rank_of(m: &Lattice, tokens: &[u32], target: usize) -> Option<usize> {
    let logits = m.forward(tokens)?;
    let mine = *logits.get(target)?;
    Some(1 + logits.iter().filter(|&&v| v > mine).count())
}

/// The probability the model gives a corpus's targets, and the distribution's entropy.
#[derive(Clone, Copy)]
pub struct Prob {
    /// The mean of `-ln p(target)` over the windows.
    pub ce: f64,
    /// The mean entropy of the addresses, in nats.
    pub entropy: f64,
    /// Windows whose target is the most likely address.
    pub hits: usize,
    /// Windows there were.
    pub windows: usize,
}

/// The probability's own numbers: what a step follows, and what a person reads.
pub fn prob(m: &Lattice, corpus: &[u8], sharp: f64) -> Option<Prob> {
    let mut ce = 0.0;
    let mut entropy = 0.0;
    let mut hits = 0usize;
    let mut seen = 0usize;
    for (tokens, target) in windows(corpus) {
        let logits = m.forward(&tokens)?;
        let p = softmax(&logits, sharp);
        let pt = *p.get(target)?;
        ce += -(pt.max(1e-300)).ln();
        entropy += -p.iter().filter(|x| **x > 0.0).map(|x| x * x.ln()).sum::<f64>();
        let best = p
            .iter()
            .enumerate()
            .fold((0usize, f64::MIN), |acc, (i, &v)| if v > acc.1 { (i, v) } else { acc })
            .0;
        if best == target {
            hits += 1;
        }
        seen += 1;
    }
    Some(Prob { ce: ce / seen as f64, entropy: entropy / seen as f64, hits, windows: seen })
}
