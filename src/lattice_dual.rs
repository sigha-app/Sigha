//! The lattice model with three dual coordinates a lane: a value and its epsilon, each full
//! width, and nothing split.
//!
//! A coordinate is a [`crate::algebra::Dual`]: `v + e * eps`. The ring's product and the ring's norm are
//! defined on the pair by the ordinary rules of differentiation, and the readout compares the
//! value first and the epsilon where the value ties. The point is not extra precision carved
//! out of the value: `v` keeps its whole width and `e` is the increment beside it, so no
//! coordinate is ever cut to make room for another.

/// Lanes in a position.
pub const D: usize = 16;
/// Lanes in the feed-forward's wide side.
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

/// A coordinate: the value and the increment beside it, each full width.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Dual {
    /// The value.
    pub v: i64,
    /// The increment.
    pub e: i64,
}

impl Dual {
    /// A dual from its two parts.
    pub const fn new(v: i64, e: i64) -> Dual {
        Dual { v, e }
    }

    /// The sum.
    pub fn plus(self, other: Dual) -> Dual {
        Dual::new(self.v + other.v, self.e + other.e)
    }

    /// The difference.
    pub fn minus(self, other: Dual) -> Dual {
        Dual::new(self.v - other.v, self.e - other.e)
    }

    /// The product: `(v + e eps)(v' + e' eps) = v v' + (v e' + e v') eps`.
    pub fn times(self, other: Dual) -> Dual {
        Dual::new(self.v * other.v, self.v * other.e + self.e * other.v)
    }

    /// The product by a plain integer.
    pub fn scale(self, k: i64) -> Dual {
        Dual::new(self.v * k, self.e * k)
    }

    /// Which of two duals leads: the value first, and the epsilon where the value ties.
    pub fn leads(self, other: Dual) -> bool {
        self.v > other.v || (self.v == other.v && self.e > other.e)
    }
}

/// A point of the ring: two dual coordinates.
pub type Point = [Dual; 2];

/// The ring's product on duals: `(a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w`.
pub fn mul(a: Point, b: Point) -> Point {
    let ac = a[0].times(b[0]);
    let bd = a[1].times(b[1]);
    let ad = a[0].times(b[1]);
    let bc = a[1].times(b[0]);
    [ac.minus(bd), ad.plus(bc).minus(bd)]
}

/// The conjugate: `conj(a + b w) = (a - b) - b w`.
pub fn conj(a: Point) -> Point {
    [a[0].minus(a[1]), a[1].scale(-1)]
}

/// The norm, `a^2 - a b + b^2`, and its epsilon by the derivative of that in the pair.
///
/// With `a = a0 + a1 eps` and `b = b0 + b1 eps`:
///
/// ```text
/// N = a0^2 - a0 b0 + b0^2  +  (2 a0 a1 - a0 b1 - a1 b0 + 2 b0 b1) eps
/// ```
pub fn norm(a: Point) -> Dual {
    let (x, y) = (a[0], a[1]);
    Dual::new(
        x.v * x.v - x.v * y.v + y.v * y.v,
        2 * x.v * x.e - x.v * y.e - x.e * y.v + 2 * y.v * y.e,
    )
}

/// A matrix of dual points.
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
pub struct DualLattice {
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

fn mat(seed: &mut u64, rows: usize, cols: usize) -> LMat {
    let mut q = Vec::with_capacity(rows * cols);
    for _ in 0..rows * cols {
        q.push([Dual::new(next(seed), next(seed)), Dual::new(next(seed), next(seed))]);
    }
    LMat { rows, cols, q }
}

impl DualLattice {
    /// A seeded model: every coordinate six bits of value and six bits of epsilon.
    pub fn seeded(seed: u64) -> DualLattice {
        let mut s = seed;
        let mut addr = Vec::with_capacity(ADDRESSES);
        for _ in 0..ADDRESSES {
            addr.push([Dual::new(next(&mut s), next(&mut s)), Dual::new(next(&mut s), next(&mut s))]);
        }
        let mut pos = Vec::with_capacity(CTX);
        for _ in 0..CTX {
            pos.push([Dual::new(next(&mut s), next(&mut s)), Dual::new(next(&mut s), next(&mut s))]);
        }
        DualLattice {
            qkv: [mat(&mut s, D, D), mat(&mut s, D, D), mat(&mut s, D, D)],
            wo: mat(&mut s, D, D),
            wu: mat(&mut s, F, D),
            wd: mat(&mut s, D, F),
            pos,
            addr,
        }
    }

    fn dot(&self, which: usize, row: usize, x: &[Point]) -> Point {
        let m = match which {
            0..=2 => &self.qkv[which],
            3 => &self.wo,
            4 => &self.wu,
            _ => &self.wd,
        };
        let base = row * m.cols;
        let mut out = [Dual::default(); 2];
        for c in 0..m.cols {
            let p = mul(m.q[base + c], x[c]);
            out[0] = out[0].plus(p[0]);
            out[1] = out[1].plus(p[1]);
        }
        out
    }

    /// One pass: the logits of the last position, one per address.
    pub fn forward(&self, tokens: &[u32]) -> Option<Vec<Dual>> {
        let n = tokens.len();
        if n == 0 || n > CTX {
            return None;
        }
        let mut xs: Vec<Vec<Point>> = Vec::with_capacity(n);
        for (p, &t) in tokens.iter().enumerate() {
            let a = *self.addr.get(usize::try_from(t).ok()?)?;
            let pos = *self.pos.get(p)?;
            let mut lanes = Vec::with_capacity(D);
            for lane in 0..D {
                lanes.push([a[0].plus(pos[0]).plus(Dual::new(lane as i64, 0)), a[1].plus(pos[1])]);
            }
            xs.push(lanes);
        }
        let one = Dual::new(1, 0);
        let mut q = vec![Vec::new(); n];
        let mut k = vec![Vec::new(); n];
        let mut v = vec![Vec::new(); n];
        for p in 0..n {
            for (which, out) in [(0usize, &mut q), (1, &mut k), (2, &mut v)] {
                let mut lanes = Vec::with_capacity(D);
                for row in 0..D {
                    let turned = mul([one, one], self.dot(which, row, &xs[p]));
                    lanes.push(turned);
                }
                out[p] = lanes;
            }
        }
        let mut wide: Vec<Point> = Vec::new();
        for p in 0..n {
            let mut y = vec![[Dual::default(); 2]; D];
            for head in 0..HEADS {
                let base = head * HD;
                let mut tally = [[Dual::default(); 2]; HD];
                let mut weights = Dual::default();
                for j in 0..=p {
                    let mut score = [Dual::default(); 2];
                    for c in 0..HD {
                        let s = mul(q[p][base + c], conj(k[j][base + c]));
                        score[0] = score[0].plus(s[0]);
                        score[1] = score[1].plus(s[1]);
                    }
                    let w = norm([score[0].plus(one), score[1]]);
                    weights = weights.plus(w);
                    for c in 0..HD {
                        tally[c][0] = tally[c][0].plus(w.times(v[j][base + c][0]));
                        tally[c][1] = tally[c][1].plus(w.times(v[j][base + c][1]));
                    }
                }
                // the average: divided by the value of the total weight, and the epsilon
                // carried beside it by the same divisor, so the two parts stay one number
                if weights.v > 0 {
                    for c in 0..HD {
                        y[base + c] = [
                            Dual::new(tally[c][0].v / weights.v, tally[c][0].e / weights.v),
                            Dual::new(tally[c][1].v / weights.v, tally[c][1].e / weights.v),
                        ];
                    }
                }
            }
            let mut o = vec![[Dual::default(); 2]; D];
            for (row, slot) in o.iter_mut().enumerate() {
                *slot = self.dot(3, row, &y);
            }
            for lane in 0..D {
                xs[p][lane] = [xs[p][lane][0].plus(o[lane][0]), xs[p][lane][1].plus(o[lane][1])];
            }
            let mut h = vec![[Dual::default(); 2]; F];
            for (row, slot) in h.iter_mut().enumerate() {
                *slot = self.dot(4, row, &xs[p]);
            }
            if p + 1 == n {
                wide = h.clone();
            }
            let mut down = vec![[Dual::default(); 2]; D];
            for (row, slot) in down.iter_mut().enumerate() {
                *slot = self.dot(5, row, &h);
            }
            for lane in 0..D {
                xs[p][lane] = [xs[p][lane][0].plus(down[lane][0]), xs[p][lane][1].plus(down[lane][1])];
            }
        }
        let mut logits = Vec::with_capacity(self.addr.len());
        for a in &self.addr {
            let mut sum = Dual::default();
            for w in &wide {
                sum = sum.plus(norm([w[0].minus(a[0]), w[1].minus(a[1])]));
            }
            logits.push(Dual::new(-sum.v, -sum.e));
        }
        Some(logits)
    }
}

/// The corpus every number is stated on.
pub fn corpus() -> Vec<u8> {
    crate::train::scattered()
}

/// The corpus's windows.
pub fn windows(corpus: &[u8]) -> Vec<(Vec<u32>, usize)> {
    let mut out = Vec::new();
    for start in 0..corpus.len().saturating_sub(4) {
        let tokens: Vec<u32> = corpus[start..start + 4].iter().map(|b| u32::from(*b)).collect();
        out.push((tokens, usize::from(corpus[start + 4])));
    }
    out
}
