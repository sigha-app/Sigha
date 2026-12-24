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

use crate::train::scattered;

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

    /// The wide side of the last position: the sixty-four lanes the readout reads.
    pub fn wide(&self, tokens: &[u32]) -> Option<Vec<Point>> {
        self.forward_with_wide(tokens, &self.addr).map(|(_, wide)| wide)
    }

    /// The same pass against a readout table of the caller's choosing, so a window can read
    /// from its own slice of the addresses and not from the shared one.
    pub fn forward_readout(&self, tokens: &[u32], table: &[Point]) -> Option<Vec<i64>> {
        self.forward_with_wide(tokens, table).map(|(logits, _)| logits)
    }

    /// The pass, with the wide side it read the addresses against.
    fn forward_with_wide(
        &self,
        tokens: &[u32],
        table: &[Point],
    ) -> Option<(Vec<i64>, Vec<Point>)> {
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
        Some((logits, wide))
    }
}

/// What a corpus says about a model.
#[derive(Clone, Copy)]
pub struct Score {
    /// The hinge over every window, at margin one.
    pub hinge: i64,
    /// Windows whose target leads.
    pub hits: usize,
    /// Windows there were.
    pub windows: usize,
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

/// The hinge and the accuracy.
pub fn score(m: &Lattice, corpus: &[u8]) -> Option<Score> {
    let mut hinge = 0i64;
    let mut hits = 0usize;
    let mut seen = 0usize;
    for (tokens, target) in windows(corpus) {
        let logits = m.forward(&tokens)?;
        let mut best = i64::MIN;
        for (r, &v) in logits.iter().enumerate() {
            if r != target && v > best {
                best = v;
            }
        }
        let owed = best - *logits.get(target)? + 1;
        if owed > 0 {
            hinge += owed;
        } else {
            hits += 1;
        }
        seen += 1;
    }
    Some(Score { hinge, hits, windows: seen })
}

/// The address table as a trainable weight: one coordinate of it, and the six-bit range kept.
pub fn table_weights(m: &Lattice) -> usize {
    m.addr.len() * 2
}

/// One greedy step over the matrices **and** the address table.
///
/// The readout is a fixed inner product with the table, so a step that can only move the
/// matrices can never move the thing the readout is decided by: the table's own points. This
/// samples the coordinates of the six matrices and of the table alike, and a table coordinate
/// stays inside the six bits, because the table is weights and not a state.
pub fn greedy_step_table(
    m: &mut Lattice,
    corpus: &[u8],
    stride: usize,
    table_stride: usize,
    start: usize,
    step: i64,
) -> Option<(i64, i64, usize, usize)> {
    let before = score(m, corpus)?.hinge;
    let mats = weights(m);
    let total = mats + table_weights(m);
    let table_stride = table_stride.max(1);
    let mut best: Option<(i64, usize, i64)> = None;
    let mut index = start % total.max(1);
    while index < total {
        let Some((which, at, coordinate)) = point_of_all(m, index) else { break };
        for delta in [step, -step] {
            {
                let slot = slot_of(m, which, at, coordinate);
                if which == 6 && (*slot + delta).abs() > QMAX {
                    continue;
                }
                *slot += delta;
            }
            let after = score(m, corpus)?.hinge;
            {
                let slot = slot_of(m, which, at, coordinate);
                *slot -= delta;
            }
            if best.map(|(h, _, _)| after < h).unwrap_or(true) {
                best = Some((after, index, delta));
            }
        }
        index += if index < mats { stride } else { table_stride };
    }
    let (after, index, delta) = best?;
    if after >= before {
        return Some((before, before, 0, 0));
    }
    let (which, at, coordinate) = point_of_all(m, index)?;
    *slot_of(m, which, at, coordinate) += delta;
    Some((before, after, 1, which))
}

/// A coordinate of the six matrices, or of the table, which is the seventh.
fn point_of_all(m: &Lattice, index: usize) -> Option<(usize, usize, usize)> {
    let mats = weights(m);
    if index < mats {
        return point_of(m, index);
    }
    let rest = index - mats;
    let at = rest / 2;
    if at >= m.addr.len() {
        return None;
    }
    Some((6, at, rest % 2))
}

fn slot_of(m: &mut Lattice, which: usize, at: usize, coordinate: usize) -> &mut i64 {
    if which == 6 {
        return &mut m.addr[at][coordinate];
    }
    &mut mat_mut(m, which).q[at][coordinate]
}

/// Every weight coordinate, as (matrix, row, column, coordinate).
pub fn weights(m: &Lattice) -> usize {
    let mut n = 0;
    for mat in &m.qkv {
        n += mat.q.len();
    }
    n += m.wo.q.len() + m.wu.q.len() + m.wd.q.len();
    n * 2
}

/// The point a flat coordinate index names.
fn point_of(m: &Lattice, index: usize) -> Option<(usize, usize, usize)> {
    let mut at = index / 2;
    let coordinate = index % 2;
    let sizes = [m.qkv[0].q.len(), m.qkv[1].q.len(), m.qkv[2].q.len(), m.wo.q.len(), m.wu.q.len(), m.wd.q.len()];
    for (which, size) in sizes.iter().enumerate() {
        if at < *size {
            return Some((which, at, coordinate));
        }
        at -= *size;
    }
    None
}

fn mat_mut(m: &mut Lattice, which: usize) -> &mut LMat {
    match which {
        0..=2 => &mut m.qkv[which],
        3 => &mut m.wo,
        4 => &mut m.wu,
        _ => &mut m.wd,
    }
}

/// One greedy step: the single coordinate move that lowers the hinge most, applied.
///
/// The candidates are a sample of the coordinates, because a full walk is ten thousand
/// evaluations of a pass and a step is a step; the sample is every `stride`-th coordinate and
/// the stride is what trades a step's reach for its cost.
pub fn greedy_step(
    m: &mut Lattice,
    corpus: &[u8],
    stride: usize,
    step: i64,
) -> Option<(i64, i64, usize)> {
    let before = score(m, corpus)?.hinge;
    let total = weights(m);
    let mut best: Option<(i64, usize, i64)> = None;
    let mut index = 0usize;
    while index < total {
        let Some((which, at, coordinate)) = point_of(m, index) else { break };
        for delta in [step, -step] {
            {
                let slot = &mut mat_mut(m, which).q[at][coordinate];
                *slot += delta;
            }
            let after = score(m, corpus)?.hinge;
            {
                let slot = &mut mat_mut(m, which).q[at][coordinate];
                *slot -= delta;
            }
            if best.map(|(h, _, _)| after < h).unwrap_or(true) {
                best = Some((after, index, delta));
            }
        }
        index += stride;
    }
    let (after, index, delta) = best?;
    if after >= before {
        return Some((before, before, 0));
    }
    let (which, at, coordinate) = point_of(m, index)?;
    {
        let slot = &mut mat_mut(m, which).q[at][coordinate];
        *slot += delta;
    }
    Some((before, after, 1))
}

/// The distribution the readout implies: `softmax` over the logits, at the temperature the
/// logits' own spread sets.
///
/// A logit here is a norm and its range is thousands, so an unnormalised `exp` is one-hot for
/// every window. The temperature is the window's own spread, which puts every address in
/// `[e^-1, 1]` before the sum: the distribution is the ranking, and its entropy says how much
/// of a ranking it is.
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

/// The readout as a probability per address: the interface a flip's choice is read from.
///
/// `sharp` is the temperature: `1` is the logits' own spread and a nearly flat line, `64` is a
/// ranking of two or three addresses, `512` is one address. The probabilities are the model's
/// answer and the number a step should follow, whatever a step turns out to be.
pub fn readout_prob(m: &Lattice, tokens: &[u32], sharp: f64) -> Option<Vec<f64>> {
    let logits = m.forward(tokens)?;
    Some(softmax(&logits, sharp))
}

/// The coordinate move that serves one window best, and what it costs the others.
///
/// The walk has stopped and the ranks say why: a corpus's `-ln p` is a sum over twenty-six
/// windows and one coordinate move cannot serve them all. This measures that directly - for
/// each window, the single move that improves it most, and how many of the others it makes
/// worse - so the answer is a count and not an opinion.
pub fn conflict(m: &mut Lattice, corpus: &[u8], stride: usize, step: i64) -> Option<(f64, usize, usize)> {
    let windows = windows(corpus);
    let before: Vec<usize> = windows
        .iter()
        .map(|(tokens, target)| rank_of(m, tokens, *target))
        .collect::<Option<Vec<_>>>()?;
    let total = weights(m);
    let mut broken = Vec::new();
    for (w, (tokens, target)) in windows.iter().enumerate() {
        let mut best: Option<(usize, usize, i64)> = None;
        let mut index = 0usize;
        while index < total {
            let (which, at, coordinate) = point_of(m, index)?;
            for delta in [step, -step] {
                {
                    let slot = &mut mat_mut(m, which).q[at][coordinate];
                    *slot += delta;
                }
                let rank = rank_of(m, tokens, *target)?;
                {
                    let slot = &mut mat_mut(m, which).q[at][coordinate];
                    *slot -= delta;
                }
                if best.map(|(r, _, _)| rank < r).unwrap_or(true) {
                    best = Some((rank, index, delta));
                }
            }
            index += stride;
        }
        let (rank, index, delta) = best?;
        let (which, at, coordinate) = point_of(m, index)?;
        {
            let slot = &mut mat_mut(m, which).q[at][coordinate];
            *slot += delta;
        }
        let after: Vec<usize> = windows
            .iter()
            .map(|(tokens, target)| rank_of(m, tokens, *target))
            .collect::<Option<Vec<_>>>()?;
        {
            let slot = &mut mat_mut(m, which).q[at][coordinate];
            *slot -= delta;
        }
        let hurt = after
            .iter()
            .enumerate()
            .filter(|(i, r)| *i != w && **r > before[*i])
            .count();
        broken.push((rank, hurt));
        let _ = w;
    }
    let mean = broken.iter().map(|(_, h)| *h as f64).sum::<f64>() / broken.len() as f64;
    let best = *broken.iter().map(|(_, h)| h).min().unwrap_or(&0);
    let worst = *broken.iter().map(|(_, h)| h).max().unwrap_or(&0);
    Some((mean, best, worst))
}

/// How far a window's target is from the top, in whole logits: `s_max - s_target`.
pub fn gap_of(m: &Lattice, tokens: &[u32], target: usize) -> Option<i64> {
    let logits = m.forward(tokens)?;
    let best = logits.iter().copied().max()?;
    Some(best - *logits.get(target)?)
}

/// Where the target sits among the 256 addresses, counting from one.
pub fn rank_of(m: &Lattice, tokens: &[u32], target: usize) -> Option<usize> {
    let logits = m.forward(tokens)?;
    let mine = *logits.get(target)?;
    Some(1 + logits.iter().filter(|&&v| v > mine).count())
}

/// The probability the model gives a window's target, and the distribution's entropy.
#[derive(Clone, Copy)]
pub struct Prob {
    /// The mean of `-ln p(target)` over the windows.
    pub ce: f64,
    /// The mean entropy of the 256 addresses, in nats.
    pub entropy: f64,
    /// Windows whose target is the most likely address.
    pub hits: usize,
    /// Windows there were.
    pub windows: usize,
}

/// The probability's own numbers, which the step follows instead of the hinge.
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

/// One greedy move on the probability: the coordinate move that lowers the target's
/// `-ln p` most, applied.
pub fn greedy_prob(
    m: &mut Lattice,
    corpus: &[u8],
    stride: usize,
    step: i64,
    sharp: f64,
) -> Option<(f64, f64, usize)> {
    let before = prob(m, corpus, sharp)?.ce;
    let total = weights(m);
    let mut best: Option<(f64, usize, i64)> = None;
    let mut index = 0usize;
    while index < total {
        let (which, at, coordinate) = point_of(m, index)?;
        for delta in [step, -step] {
            {
                let slot = &mut mat_mut(m, which).q[at][coordinate];
                *slot += delta;
            }
            let after = prob(m, corpus, sharp)?.ce;
            {
                let slot = &mut mat_mut(m, which).q[at][coordinate];
                *slot -= delta;
            }
            if best.map(|(c, _, _)| after < c).unwrap_or(true) {
                best = Some((after, index, delta));
            }
        }
        index += stride;
    }
    let (after, index, delta) = best?;
    if after >= before {
        return Some((before, before, 0));
    }
    let (which, at, coordinate) = point_of(m, index)?;
    {
        let slot = &mut mat_mut(m, which).q[at][coordinate];
        *slot += delta;
    }
    Some((before, after, 1))
}

/// How many weight coordinates move the hinge when one of them is moved by one.
///
/// This is the first number to read: a representation whose hinge does not answer a single
/// coordinate move has no signal for a step to follow, whatever the step is.
pub fn nonzero_moves(m: &mut Lattice, corpus: &[u8]) -> Option<usize> {
    let before = score(m, corpus)?.hinge;
    let total = weights(m);
    let mut moved = 0usize;
    for index in 0..total {
        let (which, at, coordinate) = point_of(m, index)?;
        let mut hit = false;
        for delta in [1i64, -1] {
            {
                let slot = &mut mat_mut(m, which).q[at][coordinate];
                *slot += delta;
            }
            let after = score(m, corpus)?.hinge;
            {
                let slot = &mut mat_mut(m, which).q[at][coordinate];
                *slot -= delta;
            }
            if after != before {
                hit = true;
            }
        }
        if hit {
            moved += 1;
        }
    }
    Some(moved)
}

/// The same walk, but a move is the whole coordinate through the origin - `x` to `-x`, the
/// largest move the representation has, and the one a bit flip is the analogue of.
pub fn greedy_flip(m: &mut Lattice, corpus: &[u8], stride: usize) -> Option<(i64, i64, usize)> {
    let before = score(m, corpus)?.hinge;
    let total = weights(m);
    let mut best: Option<(i64, usize)> = None;
    let mut index = 0usize;
    while index < total {
        let (which, at, coordinate) = point_of(m, index)?;
        let old = mat_mut(m, which).q[at][coordinate];
        {
            let slot = &mut mat_mut(m, which).q[at][coordinate];
            *slot = -old;
        }
        let after = score(m, corpus)?.hinge;
        {
            let slot = &mut mat_mut(m, which).q[at][coordinate];
            *slot = old;
        }
        if best.map(|(h, _)| after < h).unwrap_or(true) {
            best = Some((after, index));
        }
        index += stride;
    }
    let (after, index) = best?;
    if after >= before {
        return Some((before, before, 0));
    }
    let (which, at, coordinate) = point_of(m, index)?;
    {
        let slot = &mut mat_mut(m, which).q[at][coordinate];
        *slot = -(*slot);
    }
    Some((before, after, 1))
}

/// The corpus every number is stated on.
pub fn corpus() -> Vec<u8> {
    scattered()
}
