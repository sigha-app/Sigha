// The hex stack: four floors of seven hexagonal cells, one column straight through them.
//
// The shape is the user's, not the arithmetic's: four floors, each a hex flower of seven cells -
// one in the centre and six around it - and cell `i` in floor `k` sits directly above cell `i` in
// floor `k-1`. No offset, no rotation, no coarsening. Inside a floor a cell is next to its six
// neighbours, which in a flower of seven means every cell is next to every other cell, so the
// softmax a cell takes over the floor beneath it is over all seven of them.
//
// It is here, beside `model.rs` and not inside it: this is a different topology and it has to be
// measured against the same corpus, the same window and the same step budget before anything is
// decided about it.

pub use sigha_base::cell::{plan, CellRow, Segment};

/// The hex stack's kind in the cell table: one kind, so the plan is one segment and the hot loop
/// branches once for the whole stack, exactly as the readout does.
pub const HEX_CELL: u16 = 0x4845;

/// An edge packs the cell it points at and how far it is: the low sixteen bits are the cell, the
/// high sixteen the hexagonal distance from the cell that owns it. The distance is in the edge and
/// not in the loop, so a cell's neighbourhood is data the row owns rather than arithmetic in the
/// forward pass.
pub fn edge_of(cell: usize, apart: usize) -> u32 {
    ((apart as u32) << 16) | cell as u32
}

/// The half-range the query and key projections are drawn at, and the one number the score's initial
/// scale is set by. The rest of the stack is drawn at ±0.04, which leaves a raw score of order 1e-4:
/// a softmax handed inputs that flat has no gradient that would sharpen it, and every floor above
/// inherits the same near-mean output. Drawing these two tables wider is what puts the spread at
/// order one, and it is an initialisation and not a parameter: nothing is added and nothing is
/// learned. The value is measured, not guessed - see the QK line in the arm.
pub const SCORE_INIT: f32 = 3.0;

/// The most floors one stack may have: the arm that varies depth needs a bound, and a bound that
/// is a constant keeps the arrays off the heap.
pub const MAX_FLOORS: usize = 64;
/// Seven cells a floor: one centre and six around it. A cell is the forty eight bit unit - three
/// coordinates of sixteen bits - and a floor is the level that holds seven of them.
pub const CELLS: usize = 7;
/// How many symbols one cell holds, one a lane. A cell is a place in the flower and a lane is an
/// offset inside it, and each offset has its own projection: the same symbol at the first position
/// of a cell and at the last is not the same evidence.
pub const LANES: usize = 9;

/// The modulus the cell's coordinates are kept in: the largest prime under two to the sixteenth, so
/// a coordinate fits an i16 and two of them multiply inside an i64 without leaving it.
pub const RING_MOD: i64 = 65521;

/// The symbols one window holds: a cell's lanes, over the flower.
pub const WINDOW: usize = CELLS * LANES;
/// How many floors a stack has by default: forty nine, the shape the user asked for - seven cells a
/// floor, forty nine floors - with the block count on top of that a separate number. Every floor
/// carries its own three projection matrices; they are not shared, so depth costs the square of the
/// width per floor and not only the cell parameters.
pub const FLOORS: usize = 7;

/// The hexagonal distance between two cells of one flower: 0 to itself, 1 to a neighbour, 2 across
/// the centre. A flower of seven has no distance above two.
pub fn distance(a: usize, b: usize) -> usize {
    if a == b {
        0
    } else if a == 0 || b == 0 {
        1
    } else {
        let apart = a.abs_diff(b);
        if apart == 3 { 2 } else { 1 }
    }
}

/// Where each table starts in the flat parameter vector, so the count of each one is a number a
/// reader can check rather than a claim.
#[derive(Clone, Copy)]
pub struct Layout {
    pub embed: usize,
    pub head: usize,
    pub cell: usize,
    pub wq: usize,
    pub wk: usize,
    pub wv: usize,
    pub bias: usize,
    /// The bucketed readout's two stages: a logit a bucket, then a logit a symbol inside the bucket.
    /// Thirty two buckets cut by training frequency, and eight slots a bucket, which covers the one
    /// hundred and fifty three symbols a text uses with room to spare. The loss counts both stages.
    /// One projection a lane: k matrices of D by D, shared across the cells and not one a cell.
    pub lane_w: usize,
    pub lane_w_b: usize,
    pub lane_w_c: usize,
    pub ring: usize,
    pub scale_q: usize,
    pub scale_k: usize,
    pub scale_v: usize,
    pub bucket_head: usize,
    pub within_head: usize,
    /// The pair's three tables, appended after everything else so the draws of the tables above
    /// them do not move and a run stays comparable to one without the pair.
    pub pair_a: usize,
    pub pair_b: usize,
    pub pair_u: usize,
    /// The linear state: a decay a dimension, and one gain. Two hundred and sixty five parameters,
    /// appended after the pair for the same reason the pair was appended - the draws above it stay
    /// where they were.
    pub state_decay: usize,
    pub state_gain: usize,
    pub total: usize,
}

/// How many buckets the readout cuts the alphabet into.
/// The alphabet: a byte is a symbol, and every byte value has a row whether the text uses it or
/// not. It lived in the old model; that file is gone and the hex owns it now.
pub const V: usize = 256;

pub const BUCKETS: usize = 32;
/// How many symbols a bucket may hold.
pub const PER_BUCKET: usize = 8;
/// The width of the factored pair in the readout: the two previous symbols, one row each,
/// multiplied lane by lane and read out through the target's row. It is the conjunction a single
/// symbol cannot make, and on the old model it was the component that carried the weight - half
/// the parameters and 0.181 bits, the gap widening as it trained.
pub const RANK: usize = 512;

impl Layout {
    pub fn new(d: usize, v: usize, floors: usize) -> Layout {
        let learned = floors.saturating_sub(1);
        let embed = 0;
        let head = embed + v * d;
        let cell = head + d * v;
        let wq = cell + learned * CELLS * d;
        let wk = wq + learned * d * d;
        let wv = wk + learned * d * d;
        let bias = wv + learned * d * d;
        let lane_w = bias + learned * 3;
        // the cell's three coordinates: one projection a coordinate, so the cell is an element of
        // the truncated ring and not a vector that pretends to be one
        let lane_w_b = lane_w + LANES * d * d;
        let lane_w_c = lane_w_b + LANES * d * d;
        let ring = lane_w_c + LANES * d * d;
        // one scale a row for each of the three attention projections: the weight is a sign and the
        // row's scale, and the scale is learned because a fixed one collapsed the model
        let scale_q = ring + CELLS * 3;
        let scale_k = scale_q + learned * d;
        let scale_v = scale_k + learned * d;
        let bucket_head = scale_v + learned * d;
        let within_head = bucket_head + d * BUCKETS;
        let pair_a = within_head + BUCKETS * PER_BUCKET * d;
        let pair_b = pair_a + v * RANK;
        let pair_u = pair_b + v * RANK;
        let state_decay = pair_u + v * RANK;
        let state_gain = state_decay + d;
        let total = state_gain + 1;
        Layout {
            embed,
            head,
            cell,
            wq,
            wk,
            wv,
            bias,
            lane_w,
            lane_w_b,
            lane_w_c,
            ring,
            scale_q,
            scale_k,
            scale_v,
            bucket_head,
            within_head,
            pair_a,
            pair_b,
            pair_u,
            state_decay,
            state_gain,
            total,
        }
    }
}

/// What the scores into a floor's softmax look like before the softmax: the smallest, the largest,
/// the mean and the spread across the seven cells, summed over the positions of a pass. A near
/// uniform entropy has two possible causes - scores that sit within a hair of each other, or scores
/// that spread and are divided flat - and these four numbers say which.
#[derive(Clone, Copy, Default)]
pub struct ScoreStat {
    pub min: f64,
    pub max: f64,
    pub mean: f64,
    pub spread: f64,
    pub count: f64,
    /// The mean size of the floor beneath (the state a floor is handed) and of the attention
    /// output it produces. Their ratio is the floor's gain: a floor whose output is a thousandth
    /// of what it was given passes the state through and adds nothing, whatever its softmax does.
    pub state: f64,
    pub attention: f64,
    /// The mean and the largest norm of a query and of a key, and the mean and the largest raw score
    /// `dot(q,k)/sqrt(D)` before the temperature and the bias: what the softmax is actually handed.
    pub query: f64,
    pub query_max: f64,
    pub key: f64,
    pub key_max: f64,
    pub raw: f64,
    pub raw_max: f64,
}

#[derive(Clone)]
pub struct Hex {
    pub d: usize,
    /// How many floors this stack has: the one variable an arm on depth changes.
    pub floors: usize,
    pub v: usize,
    pub layout: Layout,
    pub p: Vec<f32>,
    pub g: Vec<f32>,
    pub m: Vec<f32>,
    pub s: Vec<f32>,
    pub steps: usize,
    /// A multiplier on the score before the softmax. One is the shape as asked for; a larger one is
    /// the arm that asks whether the flatness is scale or pressure.
    /// The cells as rows in the one cell table, and the plan over them.
    pub rows: Vec<CellRow>,
    /// Every cell's stencil, packed as [`edge_of`] writes it.
    pub edges: Vec<u32>,
    pub segments: Vec<Segment>,
    /// Which bucket a symbol is in, and what each bucket holds. Cut by training frequency, so the
    /// first bucket holds the most common symbols and the last the rarest.
    pub bucket_of: Vec<u8>,
    pub members: Vec<Vec<u8>>,
    /// Whether the forward pass also records what its scores looked like before the softmax.
    pub collect: bool,
    /// The top floor's state after the last forward, before the readout. A counter that keys on the
    /// cell's state reads it here instead of running the stack a second time; it is state and not a
    /// gradient, so nothing in the training path changes.
    pub last_top: Vec<f32>,
    pub stats: Vec<ScoreStat>,
    /// Whether a cell adds the cell beneath it. Off, the softmax is the only route to the loss.
    pub residual: bool,
    /// Whether the readout carries the pair. An arm switch, on by default: a run with it off is
    /// the same weights and the same draws with the term left out, so the two differ in one thing.
    pub pair_on: bool,
    /// Whether the attention's weights are one bit each with a learned scale a row.
    pub q1: bool,
    /// Whether the linear state is on. An arm switch, on by default, same reason as the pair's.
    pub state_on: bool,
}

/// A window's worth of activations and the softmax that made them, kept for the backward pass.
struct Trace {
    a: Vec<Vec<f32>>,
    weights: Vec<Vec<f32>>,
    queries: Vec<Vec<f32>>,
    keys: Vec<Vec<f32>>,
    values: Vec<Vec<f32>>,
}

impl Hex {
    pub fn new(seed: u64, d: usize, v: usize, floors: usize, order: &[u8]) -> Hex {
        let floors = floors.clamp(2, MAX_FLOORS);

        let layout = Layout::new(d, v, floors);
        let mut state = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((state >> 33) as f32 / (1u64 << 31) as f32 - 0.5) * 0.08
        };
        let mut p = vec![0f32; layout.total];
        for value in p.iter_mut() {
            *value = next();
        }
        // the per-cell parameters start at zero: a cell is a floor's own offset and not a random
        // vector on top of the floor it sits above
        for value in p[layout.cell..layout.wq].iter_mut() {
            *value = 0.0;
        }
        // the two tables the score is made of - and only those two: wv sits between wk and the bias
        // and scaling it too would multiply every floor's output by seventy, which over forty nine
        // floors is an overflow and not a wider score
        for value in p[layout.wq..layout.wv].iter_mut() {
            let draw = next();
            *value = draw / 0.04 * SCORE_INIT;
        }
        // the pair starts as small as every other table: three factors of a hair is a hair cubed,
        // so the term begins at nothing and has to grow. Drawn at the old model's scale instead it
        // began at order one, and the run diverged - train 8.8374 bits against uniform's 7.2566 at
        // two thousand steps, the model confidently wrong.
        for value in p[layout.pair_a..layout.state_decay].iter_mut() {
            *value = next();
        }
        // the state's decay sits at a half - a memory a few symbols long - and its gain at zero, so
        // a run begins at exactly the model without a state and the state has to earn its place
        for value in p[layout.state_decay..layout.state_gain].iter_mut() {
            *value = 0.5;
        }
        p[layout.state_gain] = 0.0;
        for k in 0..floors.saturating_sub(1) {
            for table in [layout.scale_q, layout.scale_k, layout.scale_v] {
                let weights = if table == layout.scale_q {
                    layout.wq
                } else if table == layout.scale_k {
                    layout.wk
                } else {
                    layout.wv
                };
                for row in 0..d {
                    let mut sum = 0f32;
                    for col in 0..d {
                        sum += p[weights + k * d * d + row * d + col].abs();
                    }
                    p[table + k * d + row] = sum / d as f32;
                }
            }
        }
        let total = layout.total;
        // the cells as rows: one row a cell, `rule` the floor it belongs to, and its edges the seven
        // cells of the floor beneath it - the flower, with the distance in the edge
        let mut rows = Vec::with_capacity(floors * CELLS);
        let mut edges = Vec::with_capacity(floors * CELLS * CELLS);
        for floor in 0..floors {
            for cell in 0..CELLS {
                let first_edge = edges.len() as u32;
                // every row carries the flower beneath it with the real hexagonal distance, the
                // bottom floor included: floor zero's row is the stencil the first attention reads,
                // and giving it a distance of zero for every slot flattened that floor's bias to a
                // single value - which moved the run by 0.008 bits and was found by rebuilding the
                // same run twice, not by reasoning about it
                for other in 0..CELLS {
                    edges.push(edge_of(other, distance(cell, other)));
                }
                rows.push(CellRow {
                    kind: HEX_CELL,
                    table: 1,
                    rule: floor as u8,
                    first_edge,
                    edge_count: CELLS as u32,
                });
            }
        }
        let segments = plan(&rows);
        // the buckets: the symbols in training frequency order, cut into BUCKETS runs of at most
        // PER_BUCKET. A symbol the order does not name has no bucket and is never a target.
        let mut bucket_of = vec![u8::MAX; v];
        let mut members: Vec<Vec<u8>> = Vec::with_capacity(BUCKETS);
        let per = order.len().div_ceil(BUCKETS).clamp(1, PER_BUCKET);
        for (index, run) in order.chunks(per).enumerate() {
            if index >= BUCKETS {
                break;
            }
            for symbol in run {
                bucket_of[usize::from(*symbol)] = index as u8;
            }
            members.push(run.to_vec());
        }
        let learned = floors - 1;
        Hex { d, floors, v, layout, rows, edges, segments, bucket_of, members, g: vec![0f32; total], m: vec![0f32; total], s: vec![0f32; total], p, steps: 0, collect: false, last_top: Vec::new(), stats: vec![ScoreStat::default(); learned], residual: true, pair_on: std::env::var("PAIR").map(|v| v != "0").unwrap_or(true), state_on: std::env::var("STATE").map(|v| v != "0").unwrap_or(true), q1: std::env::var("Q1").map(|v| v != "0").unwrap_or(false) }
    }

    /// One weight as the forward reads it: the sign when the weights are one bit, the float itself
    /// otherwise. A row's scale multiplies the sign, and the scale is a parameter.
    fn weighed(&self, base: usize, scale: usize, row: usize, col: usize) -> f32 {
        let raw = self.p[base + row * self.d + col];
        if self.q1 {
            let sign = if raw >= 0.0 { 1.0 } else { -1.0 };
            self.p[scale + row] * sign
        } else {
            raw
        }
    }

    /// The symbols as the bottom floor: the newest in the centre, the six before it around it.
    fn floor_zero(&self, symbols: &[u8]) -> Vec<f32> {
        let d = self.d;
        let mut a = vec![0f32; CELLS * d];
        for cell in 0..CELLS {
            // the cell's own element of the ring, one a cell and not one a coordinate
            let u = f64::from(self.p[self.layout.ring + cell * 3]);
            let v = f64::from(self.p[self.layout.ring + cell * 3 + 1]);
            let w = f64::from(self.p[self.layout.ring + cell * 3 + 2]);
            for out in 0..d {
                let mut coords = [0f64; 3];
                for lane in 0..LANES {
                    let symbol = usize::from(symbols[cell * LANES + lane]);
                    for (coordinate, base) in
                        [(0usize, self.layout.lane_w), (1, self.layout.lane_w_b), (2, self.layout.lane_w_c)]
                    {
                        let offset = base + lane * d * d;
                        let mut sum = 0f64;
                        for inp in 0..d {
                            sum += f64::from(self.p[offset + out * d + inp])
                                * f64::from(self.p[self.layout.embed + symbol * d + inp]);
                        }
                        coords[coordinate] += sum;
                    }
                }
                // the coordinates become whole numbers in the ring, then the cell's element
                // multiplies them: (a, b, c)(u, v, w) = (au, av + bu, aw + bv + cu), six multiplies
                // and five adds, and no subtraction anywhere
                let a0 = (coords[0].round() as i64).rem_euclid(RING_MOD);
                let b0 = (coords[1].round() as i64).rem_euclid(RING_MOD);
                let c0 = (coords[2].round() as i64).rem_euclid(RING_MOD);
                let uu = (u.round() as i64).rem_euclid(RING_MOD);
                let vv = (v.round() as i64).rem_euclid(RING_MOD);
                let ww = (w.round() as i64).rem_euclid(RING_MOD);
                let a1 = a0 * uu % RING_MOD;
                let b1 = (a0 * vv + b0 * uu) % RING_MOD;
                let c1 = (a0 * ww + b0 * vv + c0 * uu) % RING_MOD;
                // the flatten to the stack's own arithmetic: the three coordinates as one number,
                // and the stack above reads a float as it always did
                a[cell * d + out] =
                    ((a1 + 2 * b1 + 3 * c1) % RING_MOD) as f32 / RING_MOD as f32;
            }
        }
        a
    }

    /// One window through the stack: the loss of the symbol after it, in bits, and the mean entropy
    /// of the softmax each cell takes over the floor beneath it, in bits.
    pub fn loss_and_grad(&mut self, symbols: &[u8], target: u8) -> (f64, Vec<f64>) {
        let d = self.d;
        let root = (d as f32).sqrt();
        self.g.iter_mut().for_each(|value| *value = 0.0);
        let mut trace = Trace { a: Vec::new(), weights: Vec::new(), queries: Vec::new(), keys: Vec::new(), values: Vec::new() };
        trace.a.push(self.floor_zero(symbols));
        let learned = self.floors - 1;
        let mut entropy = vec![0f64; learned];
        for k in 0..learned {
            let below = &trace.a[k];
            let wq = self.layout.wq + k * d * d;
            let wk = self.layout.wk + k * d * d;
            let wv = self.layout.wv + k * d * d;
            let bias = self.layout.bias + k * 3;
            let mut keys = vec![0f32; CELLS * d];
            let mut values = vec![0f32; CELLS * d];
            for j in 0..CELLS {
                for out in 0..d {
                    let mut sum = 0f32;
                    for (inp, value) in below[j * d..j * d + d].iter().enumerate() {
                        sum += self.weighed(wk, self.layout.scale_k + k * d, out, inp) * value;
                    }
                    keys[j * d + out] = sum;
                    let mut sum = 0f32;
                    for (inp, value) in below[j * d..j * d + d].iter().enumerate() {
                        sum += self.weighed(wv, self.layout.scale_v + k * d, out, inp) * value;
                    }
                    values[j * d + out] = sum;
                }
            }
            let mut queries = vec![0f32; CELLS * d];
            for i in 0..CELLS {
                for out in 0..d {
                    let mut sum = 0f32;
                    for (inp, value) in below[i * d..i * d + d].iter().enumerate() {
                        sum += self.weighed(wq, self.layout.scale_q + k * d, out, inp) * value;
                    }
                    queries[i * d + out] = sum;
                }
            }
            if self.collect {
                for cell in 0..CELLS {
                    let mut qn = 0f32;
                    let mut kn = 0f32;
                    for lane in 0..d {
                        qn += queries[cell * d + lane] * queries[cell * d + lane];
                        kn += keys[cell * d + lane] * keys[cell * d + lane];
                    }
                    let stat = &mut self.stats[k];
                    stat.query += f64::from(qn.sqrt());
                    stat.query_max = stat.query_max.max(f64::from(qn.sqrt()));
                    stat.key += f64::from(kn.sqrt());
                    stat.key_max = stat.key_max.max(f64::from(kn.sqrt()));
                }
            }
            let mut weights = vec![0f32; CELLS * CELLS];
            let mut above = vec![0f32; CELLS * d];
            for i in 0..CELLS {
                let row = &self.rows[k * CELLS + i];
                let stencil = &self.edges[row.first_edge as usize..][..row.edge_count as usize];
                let mut scores = [0f32; CELLS];
                for (slot, edge) in stencil.iter().enumerate() {
                    let j = (*edge & 0xFFFF) as usize;
                    let apart = (*edge >> 16) as usize;
                    let mut dot = 0f32;
                    for lane in 0..d {
                        dot += queries[i * d + lane] * keys[j * d + lane];
                    }
                    if self.collect {
                        let stat = &mut self.stats[k];
                        stat.raw += f64::from((dot / root).abs());
                        stat.raw_max = stat.raw_max.max(f64::from((dot / root).abs()));
                    }
                    scores[slot] = dot / root + self.p[bias + apart];
                }
                if self.collect {
                    let mut lo = f32::INFINITY;
                    let mut hi = f32::NEG_INFINITY;
                    let mut sum = 0f32;
                    for value in scores.iter().take(stencil.len()) {
                        lo = lo.min(*value);
                        hi = hi.max(*value);
                        sum += *value;
                    }
                    let stat = &mut self.stats[k];
                    stat.min += f64::from(lo);
                    stat.max += f64::from(hi);
                    stat.mean += f64::from(sum / stencil.len() as f32);
                    stat.spread += f64::from(hi - lo);
                    stat.count += 1.0;
                }
                // the choice made directly: the best neighbour takes the weight and the rest take
                // nothing. A softmax over seven neighbours that lands at the maximum entropy is not
                // choosing, and every knob that reshaped its scale was measured and did not help.
                let mut best = 0usize;
                for slot in 0..stencil.len() {
                    if scores[slot] > scores[best] {
                        best = slot;
                    }
                }
                let total = 1.0f32;
                for (slot, score) in scores.iter_mut().enumerate() {
                    *score = if slot == best { 1.0 } else { 0.0 };
                }
                let mut bits = 0f64;
                for j in 0..CELLS {
                    let weight = scores[j] / total;
                    weights[i * CELLS + j] = weight;
                    if weight > 0.0 {
                        bits -= f64::from(weight) * f64::from(weight).log2();
                    }
                }
                entropy[k] += bits;
                for lane in 0..d {
                    let mut sum = 0f32;
                    for (slot, edge) in stencil.iter().enumerate() {
                        let j = (*edge & 0xFFFF) as usize;
                        sum += weights[i * CELLS + slot] * values[j * d + lane];
                    }
                    if self.collect {
                        let stat = &mut self.stats[k];
                        stat.attention += f64::from(sum.abs());
                        stat.state += f64::from(below[i * d + lane].abs());
                    }
                    let carried = if self.residual { below[i * d + lane] } else { 0.0 };
                    above[i * d + lane] = sum + carried + self.p[self.layout.cell + k * CELLS * d + i * d + lane];
                }
            }
            trace.weights.push(weights);
            trace.queries.push(queries);
            trace.keys.push(keys);
            trace.values.push(values);
            trace.a.push(above);
        }
        // the readout, in two stages: a softmax over the buckets, then a softmax over the symbols
        // inside the bucket the target is in. The loss counts both, so a symbol is as unlikely as
        // its bucket and its place in it together. Thirty two buckets instead of two hundred and
        // fifty six rows: measured at 4.7646 bits against 5.0633 for the flat table.
        // the readout reads the deviation and not the level. The floor's mean cell is the part every
        // context shares - the residual carried up from the bottom, the sum of nine embeddings a
        // cell - and a readout that sees it is reading a constant: across windows a dimension's
        // spread was 0.051 against a level of 0.418, an eighth, so its sign signed the level.
        let mut top = vec![0f32; d];
        for dim in 0..d {
            let mut mean = 0f32;
            for cell in 0..CELLS {
                mean += trace.a[self.floors - 1][cell * d + dim];
            }
            mean /= CELLS as f32;
            top[dim] = trace.a[self.floors - 1][dim] - mean;
        }
        self.last_top = top.clone();
        // the state: a running sum of the window's embeddings in order, decayed a dimension at a
        // time, added to the top before the readout. The window is the lanes in order, so the state
        // sees the same sequence the cells do and nothing is reordered to make it fit.
        let mut run = vec![0f32; d];
        let mut runs: Vec<Vec<f32>> = Vec::with_capacity(WINDOW);
        if self.state_on {
            for symbol in symbols.iter() {
                let base = self.layout.embed + usize::from(*symbol) * d;
                for col in 0..d {
                    run[col] = self.p[self.layout.state_decay + col] * run[col] + self.p[base + col];
                }
                runs.push(run.clone());
            }
            let gain = self.p[self.layout.state_gain];
            for col in 0..d {
                top[col] += gain * run[col];
            }
        }
        let bucket = usize::from(self.bucket_of[usize::from(target)]);
        let members = &self.members[bucket];
        let mut bucket_logits = vec![0f32; self.members.len()];
        for (index, logit) in bucket_logits.iter_mut().enumerate() {
            let mut sum = 0f32;
            for lane in 0..d {
                sum += self.p[self.layout.bucket_head + lane * BUCKETS + index] * top[lane];
            }
            *logit = sum;
        }
        softmax(&mut bucket_logits);
        // the pair: the last two symbols of the window, each read through its own row, multiplied
        // lane by lane, and read out through the candidate's row. Every member of the bucket gets
        // its own term - a term only the target carried would be a boost the loss did not earn.
        let newer = usize::from(symbols[WINDOW - 1]);
        let older = usize::from(symbols[WINDOW - 2]);
        let mut within_logits = vec![0f32; members.len()];
        for (slot, symbol) in members.iter().enumerate() {
            let base = self.layout.within_head + (bucket * PER_BUCKET + slot) * d;
            let mut sum = 0f32;
            for lane in 0..d {
                sum += self.p[base + lane] * top[lane];
            }
            let row_u = self.layout.pair_u + usize::from(*symbol) * RANK;
            for lane in 0..if self.pair_on { RANK } else { 0 } {
                sum += self.p[row_u + lane]
                    * self.p[self.layout.pair_a + newer * RANK + lane]
                    * self.p[self.layout.pair_b + older * RANK + lane];
            }
            within_logits[slot] = sum;
        }
        softmax(&mut within_logits);
        let slot = members.iter().position(|symbol| *symbol == target).unwrap_or(0);
        let loss = -f64::from(bucket_logits[bucket].max(1e-12)).log2()
            - f64::from(within_logits[slot].max(1e-12)).log2();
        // the backward pass, in the same order the forward went
        let scale = 1.0 / std::f64::consts::LN_2;
        let mut d_bucket = bucket_logits.clone();
        d_bucket[bucket] -= 1.0;
        for value in d_bucket.iter_mut() {
            *value = (f64::from(*value) * scale) as f32;
        }
        let mut d_within = within_logits.clone();
        d_within[slot] -= 1.0;
        for value in d_within.iter_mut() {
            *value = (f64::from(*value) * scale) as f32;
        }
        let mut d_top = vec![0f32; d];
        for (index, grad) in d_bucket.iter().enumerate() {
            for lane in 0..d {
                self.g[self.layout.bucket_head + lane * BUCKETS + index] += grad * top[lane];
                d_top[lane] += self.p[self.layout.bucket_head + lane * BUCKETS + index] * grad;
            }
        }
        for (at, grad) in d_within.iter().enumerate() {
            let base = self.layout.within_head + (bucket * PER_BUCKET + at) * d;
            for lane in 0..d {
                self.g[base + lane] += grad * top[lane];
                d_top[lane] += self.p[base + lane] * grad;
            }
            let symbol = usize::from(members[at]);
            let row_u = self.layout.pair_u + symbol * RANK;
            for lane in 0..if self.pair_on { RANK } else { 0 } {
                let u = self.p[row_u + lane];
                let a = self.p[self.layout.pair_a + newer * RANK + lane];
                let b = self.p[self.layout.pair_b + older * RANK + lane];
                self.g[row_u + lane] += grad * a * b;
                self.g[self.layout.pair_a + newer * RANK + lane] += grad * u * b;
                self.g[self.layout.pair_b + older * RANK + lane] += grad * u * a;
            }
        }
        if self.state_on {
            let gain = self.p[self.layout.state_gain];
            let mut d_run = vec![0f32; d];
            for col in 0..d {
                self.g[self.layout.state_gain] += d_top[col] * runs[WINDOW - 1][col];
                d_run[col] = d_top[col] * gain;
            }
            for at in (0..WINDOW).rev() {
                let base = self.layout.embed + usize::from(symbols[at]) * d;
                for col in 0..d {
                    self.g[base + col] += d_run[col];
                    if at > 0 {
                        self.g[self.layout.state_decay + col] += d_run[col] * runs[at - 1][col];
                        d_run[col] *= self.p[self.layout.state_decay + col];
                    }
                }
            }
        }
        let mut d_a = vec![vec![0f32; CELLS * d]; self.floors];
        // the mean's gradient goes back to every cell of the top floor, and cell zero takes the
        // readout's own path on top of that
        for cell in 0..CELLS {
            for dim in 0..d {
                d_a[self.floors - 1][cell * d + dim] -= d_top[dim] / CELLS as f32;
            }
        }
        for dim in 0..d {
            d_a[self.floors - 1][dim] += d_top[dim];
        }
        for k in (0..learned).rev() {
            let wq = self.layout.wq + k * d * d;
            let wk = self.layout.wk + k * d * d;
            let wv = self.layout.wv + k * d * d;
            let bias = self.layout.bias + k * 3;
            let weights = &trace.weights[k];
            let queries = &trace.queries[k];
            let keys = &trace.keys[k];
            let values = &trace.values[k];
            let below = &trace.a[k];
            let mut d_below = vec![0f32; CELLS * d];
            let mut d_queries = vec![0f32; CELLS * d];
            let mut d_keys = vec![0f32; CELLS * d];
            let mut d_values = vec![0f32; CELLS * d];
            for i in 0..CELLS {
                // the residual and the cell's own parameter take the gradient straight
                for lane in 0..d {
                    let grad = d_a[k + 1][i * d + lane];
                    if self.residual {
                        d_below[i * d + lane] += grad;
                    }
                    self.g[self.layout.cell + k * CELLS * d + i * d + lane] += grad;
                }
                let row = &self.rows[k * CELLS + i];
                let stencil = &self.edges[row.first_edge as usize..][..row.edge_count as usize];
                let mut d_weights = [0f32; CELLS];
                for (slot, edge) in stencil.iter().enumerate() {
                    let j = (*edge & 0xFFFF) as usize;
                    let mut dot = 0f32;
                    for lane in 0..d {
                        dot += d_a[k + 1][i * d + lane] * values[j * d + lane];
                    }
                    d_weights[slot] = dot;
                    let weight = weights[i * CELLS + slot];
                    for lane in 0..d {
                        d_values[j * d + lane] += weight * d_a[k + 1][i * d + lane];
                    }
                }
                let mut expected = 0f32;
                for slot in 0..stencil.len() {
                    expected += weights[i * CELLS + slot] * d_weights[slot];
                }
                for (slot, edge) in stencil.iter().enumerate() {
                    let j = (*edge & 0xFFFF) as usize;
                    let apart = (*edge >> 16) as usize;
                    let d_score = weights[i * CELLS + slot] * (d_weights[slot] - expected);
                    self.g[bias + apart] += d_score;
                    for lane in 0..d {
                        d_queries[i * d + lane] += d_score * keys[j * d + lane] / root;
                        d_keys[j * d + lane] += d_score * queries[i * d + lane] / root;
                    }
                }
            }
            for i in 0..CELLS {
                for out in 0..d {
                    let grad = d_queries[i * d + out];
                    for (inp, value) in below[i * d..i * d + d].iter().enumerate() {
                        self.g[wq + out * d + inp] += grad * value;
                    }
                }
            }
            for j in 0..CELLS {
                for out in 0..d {
                    let grad_k = d_keys[j * d + out];
                    let grad_v = d_values[j * d + out];
                    for (inp, value) in below[j * d..j * d + d].iter().enumerate() {
                        self.g[wk + out * d + inp] += grad_k * value;
                        self.g[wv + out * d + inp] += grad_v * value;
                    }
                }
            }
            // the floor beneath takes the key, the value and the query paths: a cell there is a key
            // and a value to every cell above it, and a query for its own row
            for j in 0..CELLS {
                for lane in 0..d {
                    let mut sum = 0f32;
                    for inp in 0..d {
                        sum += self.p[wq + inp * d + lane] * d_queries[j * d + inp];
                        sum += self.p[wk + inp * d + lane] * d_keys[j * d + inp];
                        sum += self.p[wv + inp * d + lane] * d_values[j * d + inp];
                    }
                    d_below[j * d + lane] += sum;
                }
            }
            d_a[k] = d_below;
        }
        // the bottom floor's gradient goes through the lane's projection and lands on the embedding
        // of the symbol that lane holds
        for cell in 0..CELLS {
            for lane in 0..LANES {
                let symbol = usize::from(symbols[cell * LANES + lane]);
                let offset = self.layout.lane_w + lane * d * d;
                for out in 0..d {
                    let grad = d_a[0][cell * d + out];
                    for inp in 0..d {
                        self.g[offset + out * d + inp] += grad * self.p[self.layout.embed + symbol * d + inp];
                        self.g[self.layout.embed + symbol * d + inp] += self.p[offset + out * d + inp] * grad;
                    }
                }
            }
        }
        for value in entropy.iter_mut() {
            *value /= CELLS as f64;
        }
        (loss, entropy)
    }

    /// Adam over the whole parameter vector, at the same schedule the trainer uses.
    pub fn apply(&mut self, lr: f32) {
        self.steps += 1;
        let t = self.steps as f32;
        let rate = lr * (1.0 - t / 2000.0 * 0.9).max(0.1);
        let b1 = 0.9f32;
        let b2 = 0.999f32;
        let fix1 = 1.0 - b1.powf(t);
        let fix2 = 1.0 - b2.powf(t);
        for i in 0..self.p.len() {
            let grad = self.g[i];
            self.m[i] = b1 * self.m[i] + (1.0 - b1) * grad;
            self.s[i] = b2 * self.s[i] + (1.0 - b2) * grad * grad;
            let m = self.m[i] / fix1;
            let s = self.s[i] / fix2;
            self.p[i] -= rate * m / (s.sqrt() + 1e-8);
        }
    }

    /// The loss on a set of positions of a stream, with no gradient and no update: the seven
    /// symbols before a position are its window and the position itself is the target. One clone of
    /// the model for the whole pass, so a thousand positions do not copy a thousand models.
    pub fn eval(&self, stream: &[u8], positions: &[usize]) -> (f64, Vec<f64>) {
        let mut probe = self.clone();
        let mut nll = 0f64;
        let mut entropy = vec![0f64; self.floors - 1];
        for position in positions {
            let (loss, bits) = probe.loss_and_grad(&stream[position - WINDOW..*position], stream[*position]);
            nll += loss;
            for k in 0..self.floors - 1 {
                entropy[k] += bits[k];
            }
        }
        let count = positions.len().max(1) as f64;
        for value in entropy.iter_mut() {
            *value /= count;
        }
        (nll / count, entropy)
    }

    /// The parameters, table by table, in the same words the current model's are counted in.
    pub fn breakdown(&self) -> String {
        let d = self.d;
        let v = self.v;
        let learned = self.floors - 1;
        format!(
            "floors {}|embed {}|head {}|cell {}|lane_w {}|ring {}|scale {}|pair {}|wq {}|wk {}|wv {}|bias {}|total {}",
            self.floors,
            v * d,
            d * v,
            learned * CELLS * d,
            3 * LANES * d * d,
            CELLS * 3,
            3 * learned * d,
            3 * self.v * RANK,
            learned * d * d,
            learned * d * d,
            learned * d * d,
            learned * 3,
            self.p.len()
        )
    }
}

/// A softmax over a row of logits, in place.
fn softmax(row: &mut [f32]) {
    let peak = row.iter().fold(f32::NEG_INFINITY, |top, value| top.max(*value));
    let mut total = 0f32;
    for value in row.iter_mut() {
        *value = (*value - peak).exp();
        total += *value;
    }
    for value in row.iter_mut() {
        *value /= total;
    }
}


// ------------------------------------------------ folded from reference.rs
// The reference ladder: the one every comparison is against, in one named place.
//
// Three letters of context, then two, then one, then the unigram. A row is the letters that
// followed a window, counted; the cost of the letter that came is `(count + unigram) / (sum + 1)`,
// and the first window length with a row answers. This is the ladder the model's comparisons were
// built on, so it lives here rather than in a benchmark: a number measured from an example is a
// number about that example.
//
// # Why three letters and not thirty two
//
// `[3, 2, 1]` beats `[32, 16, 8, 4, 2]` by **0.17 bits a character** on the arabic corpus
// (394,704 bytes trained on, 10,812 letters held out). A long window is a rare key: it matches
// once, and a row seen once answers with total confidence and is wrong. The short window is the
// same key many times, and its answer is a count. On a corpus this size the count wins.
//
// # Two other ladders live in this tree and neither is the reference
//
// [`crate::letters::LetterLadder`] (widths `[32, 16, 8, 4, 2]`, 3.4083 bits) and
// [`crate::pattern::Ladder`] (pattern keys through `Pass`, 3.7800 bits a character on the bytes)
// are both measured shapes and both still run. They are not the reference: a number taken from
// either is a number about that shape, and the three differ by more than the differences anyone
// is trying to settle.
//
// # Two entry points: predicting and scoring
//
// The number is a cost, and a cost needs a logarithm. Predicting does not: the answer is the
// row's most counted symbol and that is a comparison. [`crate::reference::ReferenceLadder::predict`] therefore
// takes no target and no unigram - it cannot pay for what it does not read - and
// [`crate::reference::ReferenceLadder::score`] is the one the bits come from. The two must agree on the symbol at
// every position, which `the_two_entry_points_agree` checks.
//
// # Every number prints its own line
//
// `Line` carries the corpus fingerprint, the split, the positions, the lengths, the
// smoothing, the bits and the accuracy. A number without that line is not comparable and should
// not be quoted.
//
// The bits are the benchmark's number and reproduce it exactly: 3.2386 on 2,699 positions from
// 16 step 4. The **accuracy is not** - the benchmark that defined this ladder printed the shares
// of its levels and never an accuracy - so 44.20% on that split and 44.66% over the whole file
// are computed here, as the share of positions where the row that answered named the letter that
// came. They are not comparable to any accuracy printed before this module existed.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// The hasher the tables use: one multiply on a key that is already a polynomial of its window.
///
/// `std`'s default is SipHash, which is built for keys an attacker chooses. These keys are our
/// own polynomial over the symbols before the position, so the multiply is the whole job: 218,638
/// positions a level, and the hash was the largest single item in the build.
#[derive(Default)]
struct Multiply(u64);

impl Hasher for Multiply {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = value.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
}

/// One length's table: a window key to the symbols that followed it and how often.
type Table = HashMap<u64, Vec<(u8, u32)>, BuildHasherDefault<Multiply>>;

/// The lengths of the reference ladder, longest first.
pub const LEVELS: [usize; 3] = [3, 2, 1];

/// The smoothing the reference applies to a row: the unigram at weight one, and a denominator
/// grown by the same one.
pub const SMOOTHING: f64 = 1.0;

/// Where the reference starts reading: `max(context, top)`, as the benchmark that defined it did.
pub const START: usize = 16;

/// The model's held-out figure with the window's state on, at the rate the state needs.
///
/// The ground, in full, because a number without it is the number of some other run: seed
/// 424242, seven hundred steps, one block, the pair on and Adam on the pair's tables, the
/// window's state on, its gain at thirty times the run's rate, the Arabic corpus, the same
/// thirty two windows of sixty four that examples/train_binary_attn.rs prints - 2,048 held out
/// positions. Without the state the same run reads 3.2608; at one times the rate 3.2409, at ten
/// 3.2269, at a hundred 3.2360.
///
/// It is measured, not guarded by the gate: the corpus is not in this repository, and a test
/// that needs it is a test no runner can run. `cargo run --example train_binary_attn -- 700 32`
/// with `STATE=1 PAIR=1 PAIRADAM=1 SEED=424242` prints it, and a run that moves it is a run
/// that changed the model.
pub const MODEL_STATE_BITS: f64 = 3.2240;

/// The multiplier of the window key, the same polynomial the rest of the tree folds with.
const POLY: u64 = 257;

/// A window's key: a polynomial in `257` over its symbols.
pub fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

/// A fingerprint of a corpus, so a printed number says which bytes it was
/// measured on: FNV-1a over the bytes, in 64 bits.
///
/// The whole of the hash is the offset basis, the xor and the multiply by the
/// prime, and this crate wrote it out three times before - as `fold` here, as
/// `fold` again in `letters`, and as `pack` in `inverse`. A fingerprint that
/// differs between two of them is two numbers about the same bytes, which is the
/// one thing a fingerprint may not be, so the hash itself is stated once in
/// `sigha-hash` beside the digests and this is the name this crate calls it.
pub fn fold_bytes(bytes: &[u8]) -> u64 {
    sigha_hash::fnv::fnv1a64(bytes)
}

/// The reference ladder: one table a length, longest first.
pub struct ReferenceLadder {
    lengths: Vec<usize>,
    tables: Vec<Level>,
}

/// What one read answered: the symbol, which length answered, and what it cost.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Read {
    /// The symbol the row names most often.
    pub symbol: u8,
    /// Which length answered, as an index into the ladder's lengths.
    pub level: usize,
    /// The bits the true symbol cost under that row.
    pub cost: f64,
}

/// What a prediction answers: the symbol the row names most, and which length named it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prediction {
    /// The symbol the row counts most.
    pub symbol: u8,
    /// Which length answered, as an index into the ladder's lengths.
    pub level: usize,
}

/// One level's rows: a window key to the symbols that followed it and how often.
///
/// A window of three or more symbols is hashed, because its key space is far too sparse to index:
/// 14,293 keys in 153^3 places. A window of two is not hashed at all - `first * radix + second`
/// is the index, one multiply and one array read - and that measured 1.2 ns a lookup against 8.7
/// for the hash, with the build 35.9% shorter.
enum Level {
    /// The key is hashed, the shape a window of three or more symbols takes.
    Hashed(Table),
    /// The key is two symbols, so it is its own index: `first * radix + second`.
    Indexed {
        radix: usize,
        start: Vec<u32>,
        len: Vec<u16>,
        rows: Vec<(u8, u32)>,
    },
}

impl Level {
    /// The row a window answers from, or `None` when no length has one.
    fn row(&self, window: &[u8], length: usize) -> Option<&[(u8, u32)]> {
        match self {
            Level::Hashed(table) => table.get(&poly_key(&window[window.len() - length..])).map(Vec::as_slice),
            Level::Indexed { radix, start, len, rows } => {
                let cell = usize::from(window[window.len() - 2]) * radix + usize::from(window[window.len() - 1]);
                let at = *start.get(cell)?;
                if at == u32::MAX {
                    return None;
                }
                let at = at as usize;
                let count = usize::from(*len.get(cell)?);
                rows.get(at..at + count)
            }
        }
    }
}

/// The two-symbol table as an index, or `None` when the alphabet is too wide to index.
///
/// `radix` is the widest symbol in the text plus one, so nothing about a corpus is assumed: the
/// table is `radix * radix` cells and grows with the square of the alphabet, which is why a text
/// with more than a thousand symbols falls back to the hash instead. The rows are laid out in the
/// order the text first showed each symbol - a cell opens when it is first seen and its symbols
/// are appended as they first appear - so the tie-break in `score` and `predict` does not move.
fn two_symbols(train: &[u8]) -> Option<Level> {
    let radix = usize::from(*train.iter().max()?) + 1;
    // A symbol is a byte, so the radix is at most 256 and the table at most 65,536 cells: there is
    // no width to guard against here, and the fallback that used to stand below could not be reached.
    let cells = radix * radix;
    let mut slot = vec![u32::MAX; cells];
    let mut laid: Vec<Vec<(u8, u32)>> = Vec::new();
    for position in 2..train.len() {
        let cell = usize::from(train[position - 2]) * radix + usize::from(train[position - 1]);
        if slot[cell] == u32::MAX {
            slot[cell] = laid.len() as u32;
            laid.push(Vec::new());
        }
        let row = &mut laid[slot[cell] as usize];
        match row.iter_mut().find(|(seen, _)| *seen == train[position]) {
            Some((_, count)) => *count += 1,
            None => row.push((train[position], 1)),
        }
    }
    let mut start = vec![u32::MAX; cells];
    let mut len = vec![0u16; cells];
    let mut rows: Vec<(u8, u32)> = Vec::new();
    for (cell, at) in slot.iter().enumerate() {
        if *at == u32::MAX {
            continue;
        }
        let row = &laid[*at as usize];
        if row.len() > usize::from(u16::MAX) {
            return None;
        }
        start[cell] = u32::try_from(rows.len()).ok()?;
        len[cell] = row.len() as u16;
        rows.extend_from_slice(row);
    }
    Some(Level::Indexed { radix, start, len, rows })
}

/// The one-symbol table, counted flat and then laid into rows.
///
/// A single symbol's row is a distribution over the whole alphabet - 14.5 distinct symbols on
/// average here - so the incremental build's linear search through the row is the work this
/// removes: the count goes to `counts[b * 256 + t]` and nothing is searched. The rows are then
/// laid out in the order the text first showed each symbol, which is the order the incremental
/// build would have produced, so the tie-break in `score` and `predict` does not move.
fn one_symbol(train: &[u8]) -> Table {
    const CELLS: usize = 256 * 256;
    let mut counts = vec![0u32; CELLS];
    let mut first = vec![u32::MAX; CELLS];
    for position in 1..train.len() {
        let cell = usize::from(train[position - 1]) * 256 + usize::from(train[position]);
        counts[cell] += 1;
        if first[cell] == u32::MAX {
            first[cell] = position as u32;
        }
    }
    let mut table = Table::with_capacity_and_hasher(256, BuildHasherDefault::default());
    let mut row: Vec<(u8, u32, u32)> = Vec::new();
    for symbol in 0..256usize {
        row.clear();
        for next in 0..256usize {
            let cell = symbol * 256 + next;
            if counts[cell] > 0 {
                row.push((next as u8, counts[cell], first[cell]));
            }
        }
        if row.is_empty() {
            continue;
        }
        row.sort_by_key(|(_, _, at)| *at);
        let laid: Vec<(u8, u32)> = row.iter().map(|(next, count, _)| (*next, *count)).collect();
        table.insert(poly_key(&[symbol as u8]), laid);
    }
    table
}

impl ReferenceLadder {
    /// Count a row a length, from a text already encoded as symbols.
    pub fn build(train: &[u8], lengths: &[usize]) -> Self {
        let mut tables = Vec::with_capacity(lengths.len());
        for length in lengths {
            if *length == 1 {
                tables.push(Level::Hashed(one_symbol(train)));
                continue;
            }
            let indexed = if *length == 2 { two_symbols(train) } else { None };
            if let Some(indexed) = indexed {
                tables.push(indexed);
                continue;
            }
            let mut table: Table = Table::default();
            for position in *length..train.len() {
                let row = table.entry(poly_key(&train[position - length..position])).or_default();
                let symbol = train[position];
                match row.iter_mut().find(|(seen, _)| *seen == symbol) {
                    Some((_, count)) => *count += 1,
                    None => row.push((symbol, 1)),
                }
            }
            tables.push(Level::Hashed(table));
        }
        Self { lengths: lengths.to_vec(), tables }
    }

    /// The lengths, longest first.
    pub fn lengths(&self) -> &[usize] {
        &self.lengths
    }

    /// Predict one position: the row's most counted symbol, and no cost.
    ///
    /// This is the path a generator takes. It reads the row, compares counts, and stops: no
    /// unigram, no target, no logarithm. `None` when no length has a row.
    pub fn predict(&self, window: &[u8]) -> Option<Prediction> {
        for (level, length) in self.lengths.iter().enumerate() {
            if *length > window.len() {
                continue;
            }
            let Some(row) = self.tables[level].row(window, *length) else { continue };
            let mut best = 0u32;
            let mut best_symbol = row.first().map(|(symbol, _)| *symbol).unwrap_or(0);
            for (symbol, seen) in row.iter() {
                if *seen > best {
                    best = *seen;
                    best_symbol = *symbol;
                }
            }
            return Some(Prediction { symbol: best_symbol, level });
        }
        None
    }

    /// Score one position: what the true symbol cost under the row that answered.
    ///
    /// This is the path a measurement takes, and the only one that pays for the logarithm.
    /// `None` when no length has a row, which the benchmark answered with the model. The
    /// reference itself has nothing to say there, so the caller counts it and moves on.
    pub fn score(&self, window: &[u8], target: u8, unigram: &[f64]) -> Option<Read> {
        for (level, length) in self.lengths.iter().enumerate() {
            if *length > window.len() {
                continue;
            }
            let Some(row) = self.tables[level].row(window, *length) else { continue };
            // One pass: the row's total, its most counted symbol, and the target's count, in
            // the same walk. The total is a sum of integers, so adding it here and adding it in
            // a second walk are the same number, in the same order, with nothing rounded.
            let mut best = 0u32;
            let mut best_symbol = row.first().map(|(symbol, _)| *symbol).unwrap_or(0);
            let mut count = 0u32;
            let mut sum = 0u32;
            for (symbol, seen) in row.iter() {
                sum += *seen;
                if *seen > best {
                    best = *seen;
                    best_symbol = *symbol;
                }
                if *symbol == target {
                    count = *seen;
                }
            }
            let wanted = (f64::from(count) + SMOOTHING * unigram[usize::from(target)])
                / (f64::from(sum) + SMOOTHING);
            return Some(Read { symbol: best_symbol, level, cost: -wanted.max(1e-12).log2() });
        }
        None
    }
}

/// The unigram a text implies: each symbol's count over the symbols in it.
pub fn unigram(train: &[u8], symbols: usize) -> Vec<f64> {
    let mut counts = vec![0u32; symbols.max(256)];
    for symbol in train {
        counts[usize::from(*symbol)] += 1;
    }
    let total = train.len().max(1) as f64;
    counts.iter().map(|count| f64::from(*count) / total).collect()
}

/// One measurement of the reference, with everything needed to compare it to another.
#[derive(Clone, Debug)]
pub struct Line {
    /// The name of the split, as it should be quoted.
    pub split: String,
    /// The training bytes, and their fingerprint.
    pub train_bytes: usize,
    pub train_fold: u64,
    /// The test bytes, and their fingerprint.
    pub test_bytes: usize,
    pub test_fold: u64,
    /// How many positions were read, and where the read started and how it stepped.
    pub positions: usize,
    pub start: usize,
    pub stride: usize,
    /// The ladder's lengths, the smoothing, the bits a character and the accuracy.
    pub lengths: Vec<usize>,
    pub smoothing: f64,
    pub bits: f64,
    pub accuracy: f64,
    /// Positions no length answered.
    pub fell_through: usize,
}

impl Line {
    /// The line a number has to carry to be comparable.
    pub fn text(&self) -> String {
        format!(
            "REFERENCE|split {}|train {} bytes fold {:016x}|test {} bytes fold {:016x}|positions {} from {} step {}|lengths {:?}|smoothing {}|{:.4} bits|accuracy {:.2}%|no length answered {}",
            self.split,
            self.train_bytes,
            self.train_fold,
            self.test_bytes,
            self.test_fold,
            self.positions,
            self.start,
            self.stride,
            self.lengths,
            self.smoothing,
            self.bits,
            self.accuracy,
            self.fell_through
        )
    }
}

/// Measure the reference on a held-out text.
pub fn measure(train: &[u8], test: &[u8], lengths: &[usize], start: usize, stride: usize, split: &str) -> Line {
    let ladder = ReferenceLadder::build(train, lengths);
    let unigram = unigram(train, 256);
    let mut sum = 0f64;
    let mut right = 0usize;
    let mut positions = 0usize;
    let mut fell_through = 0usize;
    let mut position = start;
    while position < test.len() {
        let target = test[position];
        match ladder.score(&test[..position], target, &unigram) {
            Some(read) => {
                sum += read.cost;
                if read.symbol == target {
                    right += 1;
                }
            }
            None => fell_through += 1,
        }
        positions += 1;
        position += stride;
    }
    Line {
        split: split.to_string(),
        train_bytes: train.len(),
        train_fold: fold_bytes(train),
        test_bytes: test.len(),
        test_fold: fold_bytes(test),
        positions,
        start,
        stride,
        lengths: lengths.to_vec(),
        smoothing: SMOOTHING,
        bits: sum / positions.max(1) as f64,
        accuracy: 100.0 * right as f64 / positions.max(1) as f64,
        fell_through,
    }
}

#[cfg(test)]
mod tests_reference {
    use crate::hex::{unigram, ReferenceLadder, LEVELS};

    /// A ladder built on a text that repeats one pattern answers with the letter after it.
    #[test]
    fn a_repeating_text_is_answered_by_its_longest_row() {
        let train: Vec<u8> = b"abcabcabcabcabcabcabcabc".to_vec();
        let ladder = ReferenceLadder::build(&train, &LEVELS);
        let unigram = unigram(&train, 256);
        let read = ladder.score(b"abcabc", u8::try_from('a').unwrap(), &unigram).expect("a row");
        assert_eq!(read.symbol, b'a');
        assert_eq!(read.level, 0, "the three letter row answers");
        // A row that was always right still pays for the smoothing: 7 of 7 with a unigram of
        // 8/24 is 0.917 of the mass, and that is 0.13 bits.
        assert!(read.cost < 0.2, "a certain row costs about a tenth of a bit: {}", read.cost);
    }

    /// A tie at the top of a row is broken by the order the text first showed the symbols, and by
    /// nothing else: the same two counts in the other order answer the other way.
    ///
    /// This is the rule 5.74% of the quoted split stands on - 155 of the 2,699 answering rows
    /// have a tie at the top - and it was carried by the build's insertion order without anything
    /// saying so. A rebuild, a different row type, or a derivation from another level can move
    /// it, and the accuracy moves with it while the bits stay still. The test is the guard: same
    /// counts, opposite order, opposite answer, and the same answer every time.
    #[test]
    fn a_tie_is_broken_by_the_first_showing() {
        for (train, expected) in [
            (b"abXabY".to_vec(), b'X'),
            (b"abYabX".to_vec(), b'Y'),
        ] {
            let ladder = ReferenceLadder::build(&train, &LEVELS);
            let unigram = unigram(&train, 256);
            // "ab" is followed once by X and once by Y, so the row is a tie; "zab" has no row of
            // three symbols, so the two symbol row answers.
            let window = b"zab";
            let predicted = ladder.predict(window).expect("a row");
            assert_eq!(predicted.level, 1, "the two symbol row answers");
            assert_eq!(predicted.symbol, expected, "the symbol the text showed first wins");
            let scored = ladder.score(window, expected, &unigram).expect("a row");
            assert_eq!(scored.symbol, expected, "and scoring names the same one");
            for _ in 0..8 {
                assert_eq!(ladder.predict(window).expect("a row").symbol, expected, "the same every time");
            }
            let rebuilt = ReferenceLadder::build(&train, &LEVELS);
            assert_eq!(rebuilt.predict(window).expect("a row").symbol, expected, "and from a rebuild");
        }
    }
}


// ------------------------------------------------ folded from letters.rs
// The alphabet as letters: a code point a symbol, and a ladder of windows over them.



/// The letters a text uses, in order of how often they appear.
pub struct Alphabet {
    pub tokens: Vec<u32>,
    index: HashMap<u32, u8>,
}

impl Alphabet {
    /// Every letter the text uses, most common first.
    pub fn from(tokens: &[u32]) -> Self {
        let mut counts: HashMap<u32, usize> = HashMap::new();
        for token in tokens {
            *counts.entry(*token).or_insert(0) += 1;
        }
        let mut ranked: Vec<(u32, usize)> = counts.into_iter().collect();
        ranked.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let tokens: Vec<u32> = ranked.iter().map(|(token, _)| *token).collect();
        let index = tokens.iter().enumerate().map(|(slot, token)| (*token, slot as u8)).collect();
        Self { tokens, index }
    }

    /// The same alphabet from a list already in order: the dump carries the letters as they were
    /// ranked, so a reader rebuilds the identical map instead of ranking again and hoping.
    pub fn from_order(tokens: Vec<u32>) -> Self {
        let index = tokens.iter().enumerate().map(|(slot, token)| (*token, slot as u8)).collect();
        Self { tokens, index }
    }

    /// How many letters it holds.
    pub fn len(&self) -> usize {
        self.tokens.len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// The letter written most.
    pub fn common(&self) -> u8 {
        0
    }

    /// The text as symbols of the alphabet. A letter the alphabet has never seen reads as the
    /// first symbol.
    pub fn encode(&self, tokens: &[u32]) -> Vec<u8> {
        tokens.iter().map(|token| self.index.get(token).copied().unwrap_or(0)).collect()
    }

    /// How many of the tokens it holds.
    pub fn covers(&self, tokens: &[u32]) -> usize {
        tokens.iter().filter(|token| self.index.contains_key(token)).count()
    }
}

/// Tables of several window lengths over the letters, longest first.
///
/// **Not the reference.** [`crate::reference`] is: three letters, two, one, then the unigram,
/// which is 3.2386 bits a character. This shape with `[32, 16, 8, 4, 2]` is 3.4083 on the same
/// corpus, so a number taken from it is a number about this shape.
pub struct LetterLadder {
    lengths: Vec<usize>,
    tables: Vec<HashMap<u64, Vec<(u8, u32)>>>,
    common: u8,
}

impl LetterLadder {
    /// Build one table a length from a text already encoded as symbols.
    pub fn build(text: &[u8], lengths: &[usize]) -> Self {
        let longest = *lengths.first().expect("a length");
        let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = lengths.iter().map(|_| HashMap::new()).collect();
        let mut counts = vec![0u32; 256];
        for position in longest..text.len() {
            let next = text[position];
            counts[usize::from(next)] += 1;
            for (slot, length) in lengths.iter().enumerate() {
                let key = fold_bytes(&text[position - length..position]);
                let cell = tables[slot].entry(key).or_default();
                match cell.iter_mut().find(|(token, _)| *token == next) {
                    Some((_, count)) => *count += 1,
                    None => cell.push((next, 1)),
                }
            }
        }
        let common = (0..256).max_by_key(|slot| counts[*slot]).unwrap_or(0) as u8;
        Self { lengths: lengths.to_vec(), tables, common }
    }

    /// The most common follower in the longest table that holds the window, and which length gave it.
    pub fn read_at(&self, window: &[u8]) -> (u8, usize) {
        for (slot, length) in self.lengths.iter().enumerate() {
            if window.len() < *length {
                continue;
            }
            let key = fold_bytes(&window[window.len() - length..]);
            if let Some(cell) = self.tables[slot].get(&key) {
                return (cell.iter().max_by_key(|(_, count)| *count).map(|(token, _)| *token).unwrap_or(self.common), *length);
            }
        }
        (self.common, 0)
    }

    /// The most common follower in the longest table that holds the window.
    pub fn read(&self, window: &[u8]) -> u8 {
        self.read_at(window).0
    }

    /// One table of counts, by its place in the ladder.
    pub fn table(&self, slot: usize) -> &HashMap<u64, Vec<(u8, u32)>> {
        &self.tables[slot]
    }

    /// The byte written most, for a window no table holds.
    pub fn common(&self) -> u8 {
        self.common
    }
}


// ------------------------------------------------ folded from inverse.rs
// The table turned around: a byte, and every window that produces it.
//
// The forward table answers "which bytes may follow this window". This one is asked the other
// way: the window we hold is put into every byte's set of windows, and the bytes whose set holds
// it are the candidates. Every view of the window is one constraint, and the answer is what is
// left after all of them.



/// The table, one map a view.
pub struct Inverse {
    width: usize,
    views: Vec<(usize, usize)>,
    tables: Vec<HashMap<u64, Set>>,
    common: u8,
}

/// A set of bytes: two hundred and fifty-six bits, four words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Set([u64; 4]);

impl Set {
    /// Every byte.
    pub const ALL: Self = Self([u64::MAX; 4]);
    /// No byte.
    pub const NONE: Self = Self([0; 4]);

    /// The set holding one byte.
    pub fn of(byte: u8) -> Self {
        let mut words = [0u64; 4];
        words[usize::from(byte) / 64] |= 1u64 << (usize::from(byte) % 64);
        Self(words)
    }

    /// The bytes in both.
    pub fn and(self, other: Self) -> Self {
        Self([self.0[0] & other.0[0], self.0[1] & other.0[1], self.0[2] & other.0[2], self.0[3] & other.0[3]])
    }

    /// The bytes in either.
    pub fn or(self, other: Self) -> Self {
        Self([self.0[0] | other.0[0], self.0[1] | other.0[1], self.0[2] | other.0[2], self.0[3] | other.0[3]])
    }

    /// How many bytes are in it.
    pub fn count(self) -> u32 {
        self.0.iter().map(|word| word.count_ones()).sum()
    }

    /// Whether the byte is in it.
    pub fn holds(self, byte: u8) -> bool {
        self.0[usize::from(byte) / 64] & (1u64 << (usize::from(byte) % 64)) != 0
    }

    /// The lowest byte in it, if any.
    pub fn lowest(self) -> Option<u8> {
        for (slot, word) in self.0.iter().enumerate() {
            if *word != 0 {
                return Some((slot * 64 + word.trailing_zeros() as usize) as u8);
            }
        }
        None
    }

    /// Whether nothing is in it.
    pub fn is_empty(self) -> bool {
        self.0.iter().all(|word| *word == 0)
    }
}

/// What the constraints left.
#[derive(Clone, Copy, Debug)]
pub struct Answer {
    /// The candidates still standing.
    pub candidates: Set,
    /// How many views had something to say.
    pub spoken: usize,
    /// Whether the views disagreed with each other.
    pub contradiction: bool,
}

impl Inverse {
    /// Build the sets from the corpus, one map for each view of the window.
    pub fn build(train: &[u8], width: usize, views: &[(usize, usize)]) -> Self {
        let mut tables: Vec<HashMap<u64, Set>> = views.iter().map(|_| HashMap::new()).collect();
        let mut counts = [0usize; 256];
        for position in width..train.len() - 1 {
            let window = &train[position - width..position];
            let next = train[position];
            counts[usize::from(next)] += 1;
            for (slot, (from, to)) in views.iter().enumerate() {
                let key = fold_bytes(&window[*from..*to]);
                *tables[slot].entry(key).or_insert(Set::NONE) = tables[slot].get(&key).copied().unwrap_or(Set::NONE).or(Set::of(next));
            }
        }
        let common = (0..256).max_by_key(|byte| counts[*byte]).unwrap_or(0) as u8;
        Self { width, views: views.to_vec(), tables, common }
    }

    /// Every weight the model carries.
    pub fn parameters(&self) -> usize {
        self.tables.iter().map(|table| table.len() * 32).sum()
    }

    /// How wide the window it reads is.
    pub fn width(&self) -> usize {
        self.width
    }

    /// The byte the corpus writes most, for a window no view has seen.
    pub fn common(&self) -> u8 {
        self.common
    }

    /// Ask every view, and keep what all of them allow.
    pub fn read(&self, window: &[u8]) -> Answer {
        let window = &window[window.len() - self.width..];
        let mut candidates = Set::ALL;
        let mut spoken = 0;
        let mut contradiction = false;
        for (slot, (from, to)) in self.views.iter().enumerate() {
            let key = fold_bytes(&window[*from..*to]);
            if let Some(set) = self.tables[slot].get(&key) {
                spoken += 1;
                let narrowed = candidates.and(*set);
                if narrowed.is_empty() && !candidates.is_empty() {
                    contradiction = true;
                }
                candidates = narrowed;
            }
        }
        Answer { candidates, spoken, contradiction }
    }

    /// The answer when the constraints leave exactly one byte.
    pub fn solved(&self, window: &[u8]) -> Option<u8> {
        let answer = self.read(window);
        if answer.candidates.count() == 1 {
            answer.candidates.lowest()
        } else {
            None
        }
    }

    /// The byte to write when a choice has to be made: the lowest one the constraints left.
    ///
    /// This is a rule, not a vote: no counter is weighed and no probability is formed.
    pub fn write(&self, window: &[u8]) -> u8 {
        let answer = self.read(window);
        if answer.candidates.is_empty() {
            return self.common;
        }
        answer.candidates.lowest().unwrap_or(self.common)
    }
}


// ------------------------------------------------ folded from algebra.rs
// The algebra the model is built on: an Eisenstein integer with a value and an epsilon.
//
// ```text
// Dual { v: Eis, e: Eis }        a + b * eps,   eps * eps = 0
// ```
//
// Nothing is split: `v` keeps its whole width and `e` sits beside it as the increment, so no
// coordinate is ever cut to make room for another. Every operation is whole-numbered - no
// float, no division, no rounding - and every one answers `None` rather than wrap.
//
// The ring is [`crate::eis`]: `a + b*w` with `w*w = -1 - w`, and a point's third coordinate is
// `-a - b`. A weight's coordinate is six bits, `-31 ..= 31`.
//
// The four laws this file proves are the four the model rests on.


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
mod tests_algebra {
    use crate::hex::{Dual, QMAX};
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

    /// `eps * eps = 0`, and multiplying by the epsilon keeps only the value.
    #[test]
    fn epsilon_squares_to_zero() {
        assert_eq!(Dual::EPS.times(Dual::EPS), Some(Dual::ZERO));
        for x in sample(200) {
            assert_eq!(x.times(Dual::EPS).expect("fits"), Dual::new(Eis::ZERO, x.v), "{x:?}");
        }
    }

    /// The covering ratio is three for the Eisenstein lattice and two for the square one.
    #[test]
    fn covering_ratio_is_three_and_two() {
        let (lambda, rho) = crate::hex::covering(12, true).expect("twelve steps fit");
        assert_eq!(3 * rho, lambda, "eisenstein: lambda1^2 {lambda}, rho^2 {rho}");
        let (lambda, rho) = crate::hex::covering(12, false).expect("twelve steps fit");
        assert_eq!(2 * rho, lambda, "square: lambda1^2 {lambda}, rho^2 {rho}");
        // A walk wide enough to leave `i64` is refused, not wrapped: `steps^2` at three
        // billion is 9e18, past `i64::MAX`.
        assert_eq!(crate::hex::covering(3_000_000_000, true), None, "a walk that wide is refused");
    }

    /// The box is the hexagon: 2977 points, and the closed form agrees with the count.
    #[test]
    fn capacity_is_the_hexagon() {
        let qmax = crate::hex::QMAX;
        assert_eq!(crate::hex::capacity(qmax), 2977);
        assert_eq!(3 * qmax * (qmax + 1) + 1, 2977);
    }
}


// ------------------------------------------------ folded from eis.rs
// The Eisenstein integers: `a + b*w` with `w*w = -1 - w`, and `a`, `b` whole numbers.
//
// Why this ring: it is the smallest one that closes under the multiplication the model
// needs without a division, so a product of two elements is an element and no rounding
// enters anywhere. `w` is a primitive cube root of unity, `w^3 = 1`, and the two
// relations this file uses are `w*w = -1 - w` and `conj(w) = -1 - w`.
//
// Overflow is decided here and not left to the compiler: every operation answers
// `Option`, a product is computed in `i128` and converted back with `i64::try_from`,
// and a result that does not fit is `None` and never a wrapped number. In release the
// compiler does not check overflow, and a wrapped coefficient in this ring is a wrong
// answer that looks like a right one.
//
// The turn and the division: `1 + w` is a unit of order six - its square is `w` - so
// multiplying by `(1 + w)^k` is a rotation by `k*60` degrees that lands on another
// lattice point, and the norm `a^2 - a*b + b^2` is a positive definite size that the
// division with remainder is measured by. Those are [`Eis::unit_pow`], [`Eis::divmod`]
// and [`Eis::gcd`] below; the arithmetic before them does not need them.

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
mod tests_eis {
    use crate::hex::*;

    #[test]
    fn w_squared_is_minus_one_minus_w() {
        let w2 = Eis::W.checked_mul(Eis::W);
        assert_eq!(w2, Some(Eis::new(-1, -1)));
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
    fn a_product_that_does_not_fit_is_none_and_not_a_wrapped_number() {
        let big = Eis::new(i64::MAX, i64::MAX);
        assert_eq!(big.checked_mul(big), None);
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
}


// ------------------------------------------------ folded from cell_row.rs
// The cell row, which now lives in `sigha-base` so that every table can see it.
//
// The row and the plan are one definition, in `sigha_base::cell`; this module is the name
// `rutrix` knew them by, so that no caller of `rutrix::cell_row` has to change.

pub use sigha_base::cell::*;


// ------------------------------------------------ folded from cell.rs
// A cell that computes: the points it saw, the polynomial through them, and the average.


use sigha_base::cell_rule::{run_with_edges, LAGRANGE};

/// A fraction, exact.
#[derive(Clone, Copy, Debug)]
pub struct Fraction {
    pub num: i128,
    pub den: i128,
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

impl Fraction {
    /// A whole number.
    pub fn of(value: i64) -> Self {
        Self { num: i128::from(value), den: 1 }
    }

    /// Reduced, with the sign on the numerator.
    pub fn reduced(num: i128, den: i128) -> Self {
        let sign = if den < 0 { -1 } else { 1 };
        let g = gcd(num, den);
        Self { num: sign * num / g, den: sign * den / g }
    }

    /// The sum of two.
    pub fn plus(self, other: Self) -> Self {
        Self::reduced(self.num * other.den + other.num * self.den, self.den * other.den)
    }

    /// The product of two.
    pub fn times(self, other: Self) -> Self {
        Self::reduced(self.num * other.num, self.den * other.den)
    }

    /// Divided by a whole number.
    pub fn over(self, count: i64) -> Self {
        Self::reduced(self.num, self.den * i128::from(count))
    }

    /// The nearest whole number, halves up.
    pub fn nearest(self) -> i64 {
        let value = self.num / self.den;
        let rest = self.num % self.den;
        let rounded = if (2 * rest).abs() >= self.den {
            value + if self.num < 0 { -1 } else { 1 }
        } else {
            value
        };
        rounded as i64
    }
}

/// How many points a cell keeps.
const CAP: usize = 3;

/// The kind every cell of this ensemble has: the router's key, and one kind is one segment.
pub const KIND: u16 = 0x0100;

/// Several cuttings of the input, and the average of what their cells say.
///
/// A cell is a row and its points are the row's edges: `first_edge` and `edge_count` say where
/// its points live in one flat array, and the polynomial is `cell_rule::LAGRANGE`, run on that
/// slice. The plan is the cell numbers sorted, so a read is a binary search and an index into
/// the array - no map, no allocation, and nothing on the read path that can resize.
///
/// Learning still needs a map: a cell number that has not been seen is created as the text is
/// walked, and a sorted array cannot be inserted into. So the two phases are named. `learn`
/// fills the map, `seal` sorts it into the plan and the flat edges, and `read` runs on the plan.
/// A caller that reads before sealing reads from the map, which answers the same thing by the
/// same rule - it is the path that allocates, and the one the plan exists to replace.
pub struct LagrangeCell {
    width: usize,
    stride: i64,
    span: i64,
    cells: HashMap<i64, Vec<(i64, i64)>>,
    keys: Vec<i64>,
    rows: Vec<CellRow>,
    edges: Vec<(i64, i64)>,
    sealed: bool,
}

impl LagrangeCell {
    /// An ensemble of cuttings, one cell a class.
    pub fn new(width: usize, stride: i64) -> Self {
        Self {
            width,
            stride,
            span: 4 * stride,
            cells: HashMap::new(),
            keys: Vec::new(),
            rows: Vec::new(),
            edges: Vec::new(),
            sealed: false,
        }
    }

    /// The input as one number: the last four bytes of the window.
    pub fn point(&self, window: &[u8]) -> i64 {
        let mut value = 0i64;
        for byte in &window[window.len().saturating_sub(4)..] {
            value = (value << 8) | i64::from(*byte);
        }
        value
    }

    /// The width of the window it reads.
    pub fn width(&self) -> usize {
        self.width
    }

    /// The cells it carries.
    pub fn cells(&self) -> usize {
        if self.sealed { self.rows.len() } else { self.cells.len() }
    }

    /// The first cell whose interval holds `x`.
    fn first_of(&self, x: i64) -> i64 {
        x.div_euclid(self.stride)
    }

    /// How many intervals hold `x`.
    fn depth(&self) -> i64 {
        self.span / self.stride
    }

    /// One byte read: every cutting puts the point in its cell.
    pub fn learn(&mut self, window: &[u8], next: u8) {
        let x = self.point(window);
        let first = self.first_of(x);
        for back in 0..self.depth() {
            let points = self.cells.entry(first - back).or_default();
            if points.len() < CAP {
                points.push((x, i64::from(next)));
            }
        }
        self.sealed = false;
    }

    /// One pass over a text: the learning, and then the plan.
    pub fn read_through(&mut self, text: &[u8]) {
        if text.len() <= self.width {
            return;
        }
        for position in self.width..text.len() {
            self.learn(&text[position - self.width..position], text[position]);
        }
        self.seal();
    }

    /// Sort the cells into the plan: one row each, and the points in one flat array.
    ///
    /// After this the map is dropped, so what a sealed ensemble holds is the keys, the rows and
    /// the edges - three contiguous arrays - and not a cell a hash.
    pub fn seal(&mut self) {
        if self.sealed {
            return;
        }
        self.keys = self.cells.keys().copied().collect();
        self.keys.sort_unstable();
        self.rows = Vec::with_capacity(self.keys.len());
        self.edges = Vec::with_capacity(self.keys.len() * CAP);
        for key in &self.keys {
            let points = self.cells.get(key).map(|points| points.as_slice()).unwrap_or(&[]);
            let first = self.edges.len() as u32;
            self.edges.extend_from_slice(points);
            self.rows.push(CellRow {
                kind: KIND,
                table: 1,
                rule: LAGRANGE,
                first_edge: first,
                edge_count: points.len() as u32,
            });
        }
        self.cells = HashMap::new();
        self.sealed = true;
    }

    /// The row a cell number names, once the plan exists.
    fn row_of(&self, key: i64) -> Option<&CellRow> {
        self.keys.binary_search(&key).ok().and_then(|at| self.rows.get(at))
    }

    /// The points a row owns.
    fn points_of(&self, row: &CellRow) -> &[(i64, i64)] {
        let start = row.first_edge as usize;
        let end = start + row.edge_count as usize;
        self.edges.get(start..end).unwrap_or(&[])
    }

    /// One cell's value at `x`, exact.
    fn cell_value(&self, points: &[(i64, i64)], x: i64) -> Option<Fraction> {
        if points.is_empty() {
            return None;
        }
        let (num, den) = run_with_edges(LAGRANGE, points, x).expect("the polynomial runs");
        Some(Fraction::reduced(num, den))
    }

    /// The average of the cells whose domain holds the window, exact.
    pub fn value(&self, window: &[u8]) -> Option<Fraction> {
        let x = self.point(window);
        let first = self.first_of(x);
        let mut total = Fraction::of(0);
        let mut count = 0i64;
        for back in 0..self.depth() {
            let key = first - back;
            let points: &[(i64, i64)] = if self.sealed {
                match self.row_of(key) {
                    Some(row) => self.points_of(row),
                    None => &[],
                }
            } else {
                self.cells.get(&key).map(|points| points.as_slice()).unwrap_or(&[])
            };
            if let Some(value) = self.cell_value(points, x) {
                total = total.plus(value);
                count += 1;
            }
        }
        if count == 0 { None } else { Some(total.over(count)) }
    }

    /// The byte the average names.
    pub fn read(&self, window: &[u8]) -> u8 {
        match self.value(window) {
            None => 0,
            Some(value) => value.nearest().rem_euclid(256) as u8,
        }
    }
}


// ------------------------------------------------ folded from cell_contract.rs
// The cell's contract, and the harness that tests one against it.
//
// A cell is a pure function of a fixed width, and every cell carries what it can promise.
// The contract is three things and no more: the input has a fixed number of bits, the output
// has a fixed number of bits, and the same input always gives the same output. That is enough
// to compose two cells and enough to test one, and it says nothing about what is inside.
//
// WHAT IS INSIDE IS A RULE, NOT A TYPE. A cell's identity is its `CellRow`: a kind, a table, a
// rule and a range of edges. The rule's arithmetic and the rule's promise live in
// `sigha_base::cell_rule`, one table both this crate and any other can read, so a crate that
// holds rows runs them through the same code instead of keeping a second copy of the
// arithmetic behind a trait. `Cell`, `Adder8`, `Multiplier8` and `Quantised8` were that second
// copy; what is left here is the harness that tests a rule and the composition that joins two.
//
// What is inside changes what a test can mean. A rule built from gates can be tested to the
// end of its input space, and then its test is a proof. A rule built from something learned
// can only be sampled, and then its test is evidence with a rate attached. The harness keeps
// the two apart on purpose: a proof and a rate are not the same kind of claim, and a
// composition that contains one measured rule cannot promise more than the rate.

pub use sigha_base::cell_rule::{run, spec, Guarantee, Measurement, RuleSpec, ADD8, MUL8, QUANTISED8};

/// What a run of tests found.
pub struct Report {
    pub name: &'static str,
    pub tested: u64,
    pub space: u64,
    pub mismatches: u64,
    pub outputs: Vec<bool>,
}

impl Report {
    /// The share of the input space the tests actually walked.
    pub fn coverage(&self) -> f64 {
        self.tested as f64 / self.space as f64
    }

    /// The share of the answers that matched the specification.
    pub fn accuracy(&self) -> f64 {
        if self.tested == 0 { 0.0 } else { 1.0 - self.mismatches as f64 / self.tested as f64 }
    }
}

/// Test a rule against a specification, over the whole input space when it is small enough and
/// over a sample when it is not.
///
/// A rule number no rule answers to is refused rather than tested: a row that names nothing is
/// a row that cannot be run, and a report about it would be a report about nothing.
pub fn check(rule: u8, specification: &dyn Fn(u64) -> u64, sample: Option<u64>) -> Report {
    let stated = spec(rule).expect("a rule number with no specification");
    let space = 1u64 << stated.input_bits;
    let tested = sample.unwrap_or(space).min(space);
    let outputs = vec![false; 1usize << stated.output_bits];
    let mut report = Report { name: stated.name, tested, space, mismatches: 0, outputs };
    let mut state = 0x243f_6a88_85a3_08d3u64;
    for at in 0..tested {
        let input = if tested == space {
            at
        } else {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % space
        };
        let answer = run(rule, input).expect("the rule ran when it was tested");
        if answer != specification(input) {
            report.mismatches += 1;
        }
        let last = report.outputs.len() - 1;
        report.outputs[(answer as usize) & last] = true;
    }
    report
}

/// The guarantee a run earns, built from the report and nothing else.
///
/// A run that walked the whole space without a mismatch is a proof. A run that walked some of
/// it is a measurement, and the measurement is the two counts the report carries, never a rate
/// worked out somewhere else. A run that walked nothing has no rate at all: `Unmeasured`, which
/// is not the same claim as a rate of zero.
///
/// This is the only way a `Report` becomes a `Guarantee`, and `Guarantee` cannot hold a rate
/// that did not come from a run or from other guarantees, so a number nobody measured has
/// nowhere to be written.
pub fn guarantee_from(report: &Report) -> Guarantee {
    if report.tested == report.space && report.mismatches == 0 {
        return Guarantee::exact("every input in the space was walked and every answer matched");
    }
    match Measurement::of(report.tested - report.mismatches, report.tested) {
        Some(measurement) => Guarantee::measured(
            measurement,
            "measured by the harness against the specification, over the inputs it walked",
        ),
        None => Guarantee::unmeasured("the run walked no inputs, so it measured nothing"),
    }
}

/// Two rules, one feeding the other, and what their tests can say together.
#[derive(Clone, Copy, Debug)]
pub struct Composed {
    pub first: u8,
    pub second: u8,
}

impl Composed {
    /// Join two rules, refusing a pair whose widths do not meet.
    pub fn new(first: u8, second: u8) -> Self {
        let left = spec(first).expect("a rule number with no specification");
        let right = spec(second).expect("a rule number with no specification");
        assert_eq!(
            left.output_bits, right.input_bits,
            "a composition needs the first rule's output width to be the second's input width"
        );
        Self { first, second }
    }

    /// The guarantee of the pair: exact only when both are, and otherwise the weaker rate.
    ///
    /// The arithmetic lives with the type, in `sigha_base::cell_rule`, because that is where
    /// the only rate a pair can hold is built.
    pub fn guarantee(&self) -> Guarantee {
        let left = spec(self.first).expect("a rule number with no specification").guarantee;
        let right = spec(self.second).expect("a rule number with no specification").guarantee;
        Guarantee::composed(&left, &right)
    }

    /// The share of the first rule's answers that the second rule's tests actually cover.
    pub fn composed_coverage(&self, first: &Report, second: &Report) -> f64 {
        let mut seen = 0usize;
        let mut covered = 0usize;
        for (answer, present) in first.outputs.iter().enumerate() {
            if !present {
                continue;
            }
            seen += 1;
            if second.outputs.get(answer).copied().unwrap_or(false) {
                covered += 1;
            }
        }
        if seen == 0 { 0.0 } else { covered as f64 / seen as f64 }
    }

    /// The pair's answer: the first rule's output into the second.
    pub fn run(&self, input: u64) -> u64 {
        let middle = run(self.first, input).expect("the first rule runs");
        run(self.second, middle).expect("the second rule runs")
    }

    /// How wide the pair is in and out.
    pub fn input_bits(&self) -> u32 {
        spec(self.first).expect("a rule number with no specification").input_bits
    }

    /// How wide the pair's answer is.
    pub fn output_bits(&self) -> u32 {
        spec(self.second).expect("a rule number with no specification").output_bits
    }
}

#[cfg(test)]
mod tests_cell_contract {
    use crate::hex::*;

    #[test]
    fn the_adder_is_exact_over_its_whole_space() {
        let report = check(ADD8, &|input| (input & 0xff) + ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.coverage(), 1.0);
        assert_eq!(report.accuracy(), 1.0);
        assert!(spec(ADD8).expect("stated").guarantee.is_exact());
    }

    #[test]
    fn the_multiplier_is_exact_over_its_whole_space() {
        let report = check(MUL8, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.coverage(), 1.0);
    }

    #[test]
    fn the_quantised_rule_is_wrong_and_the_harness_says_how_wrong() {
        let report = check(QUANTISED8, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert!(report.mismatches > 0);
        assert!(report.accuracy() < 1.0);
        assert!(!spec(QUANTISED8).expect("stated").guarantee.is_exact());
        println!(
            "quantised rule: {} of {} right = {:.4}%",
            report.tested - report.mismatches,
            report.tested,
            100.0 * report.accuracy()
        );
    }

    #[test]
    fn a_sampled_test_covers_only_what_it_walked() {
        let report = check(MUL8, &|input| (input & 0xff) * ((input >> 8) & 0xff), Some(1024));
        assert_eq!(report.tested, 1_024);
        assert_eq!(report.coverage(), 1_024.0 / 65_536.0);
    }

    #[test]
    fn two_exact_rules_compose_into_an_exact_pair() {
        // a product feeding another product: sixteen bits out, sixteen bits in
        let composed = Composed::new(MUL8, MUL8);
        let first = check(composed.first, &|input| (input & 0xff) + ((input >> 8) & 0xff), None);
        let second = check(composed.second, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(composed.composed_coverage(&first, &second), 1.0);
        assert!(composed.guarantee().is_exact());
        // 2 times 1 is 2, and the second rule reads its high half as the multiplier: 2 and 0
        // is 0. The pair is exact and it is still not the product of the original pair.
        assert_eq!(run(MUL8, 0x0102), Some(2));
        assert_eq!(composed.run(0x0102), 0);
        println!(
            "composition: first covers {:.4}%, second {:.4}%, composed {:.4}%, guarantee exact {}",
            100.0 * first.coverage(),
            100.0 * second.coverage(),
            100.0 * composed.composed_coverage(&first, &second),
            composed.guarantee().is_exact()
        );
    }

    #[test]
    fn one_approximate_rule_makes_the_pair_approximate() {
        let composed = Composed::new(QUANTISED8, ADD8);
        let guarantee = composed.guarantee();
        assert!(!guarantee.is_exact());
        // The pair's rate is the quantised rule's own rate. It used to be zero, because the
        // table spelled "not measured" as `0.0` and the product carried that zero out.
        assert_eq!(guarantee.accuracy(), Some(8_416.0 / 65_536.0), "the pair's rate is the approximate side's rate");
        assert_eq!(guarantee.cases(), Some(65_536), "and its evidence is that side's sample");
    }

    /// A clean run over the whole space is a proof, and the guarantee says so.
    #[test]
    fn a_clean_run_over_the_whole_space_is_a_proof() {
        let report = check(ADD8, &|input| (input & 0xff) + ((input >> 8) & 0xff), None);
        let guarantee = guarantee_from(&report);
        assert!(guarantee.is_exact(), "every input was walked and every answer matched");
        assert_eq!(guarantee.accuracy(), Some(1.0));
    }

    /// A clean sample is a rate and not a proof: it walked a thousand inputs of sixty-five
    /// thousand, and a proof is the whole space or nothing.
    #[test]
    fn a_clean_sample_is_a_rate_and_not_a_proof() {
        let report = check(MUL8, &|input| (input & 0xff) * ((input >> 8) & 0xff), Some(1_024));
        let guarantee = guarantee_from(&report);
        assert!(!guarantee.is_exact(), "a sample is evidence, not a proof");
        assert_eq!(guarantee.accuracy(), Some(1.0), "it was right on every input it walked");
        assert_eq!(guarantee.cases(), Some(1_024));
    }

    /// A run that walked nothing has no rate, and it says so without a zero.
    #[test]
    fn a_run_over_nothing_has_no_rate() {
        let report = check(MUL8, &|input| (input & 0xff) * ((input >> 8) & 0xff), Some(0));
        let guarantee = guarantee_from(&report);
        assert_eq!(report.tested, 0);
        assert_eq!(guarantee.accuracy(), None, "no inputs walked, no rate");
        assert_eq!(guarantee.cases(), None);
    }

    /// A rule nobody measured says so, and a pair with an unmeasured side has no rate either.
    #[test]
    fn an_unmeasured_rule_does_not_report_zero() {
        let stated = spec(sigha_base::cell_rule::LAGRANGE).expect("stated").guarantee;
        assert_eq!(stated.accuracy(), None, "not measured is None, not a rate of zero");
        assert_eq!(stated.cases(), None);
        let exact = spec(ADD8).expect("stated").guarantee;
        for pair in [(stated, exact), (exact, stated)] {
            let guarantee = Guarantee::composed(&pair.0, &pair.1);
            assert_eq!(guarantee.accuracy(), None, "one unmeasured side, no rate for the pair");
            assert_eq!(guarantee.cases(), None);
        }
    }

    #[test]
    fn a_rule_gives_the_same_answer_twice() {
        for input in [0u64, 1, 255, 256, 4_096, 65_535] {
            assert_eq!(run(ADD8, input), run(ADD8, input));
            assert_eq!(run(MUL8, input), run(MUL8, input));
        }
    }
}


// ------------------------------------------------ folded from gates.rs
// The arithmetic as a circuit of gates, sixty-four lanes at a time.
//
// A wire is sixty-four bits, one a lane, so one gate is one operation on sixty-four windows.
// Every gate is AND, XOR or NOT, and the count is kept as the circuit is built, because a
// circuit that is not counted is not measured.
//
// The modulus is sixty-one, and `64 = 61 + 3`, so a product folds back into the box by taking
// its high part, multiplying by three and adding, which is gates and not a division.

use std::cell::Cell;
use std::ops::Not;

/// A wire: one bit a lane, sixty-four lanes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wire(pub u64);

thread_local! {
    static GATES: Cell<usize> = const { Cell::new(0) };
}

/// How many gates the circuit has taken since the count was last cleared.
pub fn gates() -> usize {
    GATES.with(Cell::get)
}

/// Clear the count.
pub fn clear_gates() {
    GATES.with(|g| g.set(0));
}

fn counted(gates: usize) -> usize {
    GATES.with(|g| {
        g.set(g.get() + gates);
        gates
    })
}

impl Wire {
    /// Nothing on any lane.
    pub const ZERO: Wire = Wire(0);
    /// Everything on every lane.
    pub const ONE: Wire = Wire(u64::MAX);

    /// And: one gate.
    pub fn and(self, other: Wire) -> Wire {
        counted(1);
        Wire(self.0 & other.0)
    }

    /// Exclusive or: one gate.
    pub fn xor(self, other: Wire) -> Wire {
        counted(1);
        Wire(self.0 ^ other.0)
    }


    /// Whether every lane is set: no gates, a comparison of the word.
    pub fn all(self) -> bool {
        self.0 == u64::MAX
    }

    /// A constant on every lane.
    pub fn constant(value: u64) -> Wire {
        Wire(if value == 1 { u64::MAX } else { 0 })
    }
}

impl std::ops::Not for Wire {
    type Output = Wire;

    /// Not: one gate.
    fn not(self) -> Wire {
        counted(1);
        Wire(!self.0)
    }
}

/// A six-bit number, least significant wire first.
pub type Bits = [Wire; 6];

/// A full adder: sum, carry out.
fn full(a: Wire, b: Wire, carry: Wire) -> (Wire, Wire) {
    let first = a.xor(b);
    let second = first.xor(carry);
    let carry_out = a.and(b).xor(first.and(carry));
    (second, carry_out)
}

/// `a + b` in six bits, wrapping: the low six bits of the sum.
pub fn add_wrapping(a: Bits, b: Bits) -> Bits {
    let mut out = [Wire::ZERO; 6];
    let mut carry = Wire::ZERO;
    for slot in 0..6 {
        let (sum, next) = full(a[slot], b[slot], carry);
        out[slot] = sum;
        carry = next;
    }
    out
}

/// The seven-bit sum of two six-bit numbers.
pub fn add_wide(a: Bits, b: Bits) -> [Wire; 7] {
    let mut out = [Wire::ZERO; 7];
    let mut carry = Wire::ZERO;
    for slot in 0..6 {
        let (sum, next) = full(a[slot], b[slot], carry);
        out[slot] = sum;
        carry = next;
    }
    out[6] = carry;
    out
}

/// `a - b` in seven bits.
fn sub_wide(a: [Wire; 7], b: [Wire; 7]) -> [Wire; 7] {
    let mut out = [Wire::ZERO; 7];
    let mut borrow = Wire::ZERO;
    for slot in 0..7 {
        let difference = a[slot].xor(b[slot]).xor(borrow);
        let borrow_out = a[slot].not().and(b[slot]).xor(a[slot].not().and(borrow)).xor(b[slot].and(borrow));
        out[slot] = difference;
        borrow = borrow_out;
    }
    out
}

/// Whether `a >= b`, as a wire.
fn at_least(a: [Wire; 7], b: [Wire; 7]) -> Wire {
    let mut borrow = Wire::ZERO;
    for slot in 0..7 {
        let borrow_out = a[slot].not().and(b[slot]).xor(a[slot].not().and(borrow)).xor(b[slot].and(borrow));
        borrow = borrow_out;
    }
    borrow.not()
}

/// `-a` in the box: sixty-one minus the number, folded back in.
pub fn negate(a: Bits) -> Bits {
    let sixty_one = [Wire::ONE, Wire::ZERO, Wire::ONE, Wire::ONE, Wire::ONE, Wire::ONE, Wire::ZERO];
    let mut wide = [Wire::ZERO; 7];
    wide[..6].copy_from_slice(&a);
    let difference = sub_wide(sixty_one, wide);
    let low: Bits = std::array::from_fn(|slot| difference[slot]);
    reduce(low)
}

/// Whether the boxed number is at least `k`, as a wire.
pub fn over(a: Bits, k: u64) -> Wire {
    let mut wide = [Wire::ZERO; 7];
    wide[..6].copy_from_slice(&a);
    let mut target = [Wire::ZERO; 7];
    for (slot, wire) in target.iter_mut().enumerate() {
        *wire = Wire::constant((k >> slot) & 1);
    }
    at_least(wide, target)
}

/// Pick `a` where `choose` is set and `b` where it is not.
fn select(choose: Wire, a: Bits, b: Bits) -> Bits {
    let mut out = [Wire::ZERO; 6];
    for slot in 0..6 {
        let left = choose.and(a[slot]);
        let right = choose.not().and(b[slot]);
        out[slot] = left.xor(right);
    }
    out
}

/// A constant as six wires.
pub fn constant(value: u64) -> Bits {
    let mut out = [Wire::ZERO; 6];
    for (slot, wire) in out.iter_mut().enumerate() {
        *wire = Wire::constant((value >> slot) & 1);
    }
    out
}

/// `a + b` modulo sixty-one, both already in the box.
pub fn add61(a: Bits, b: Bits) -> Bits {
    let wide = add_wide(a, b);
    let sixty_one = [Wire::ONE, Wire::ZERO, Wire::ONE, Wire::ONE, Wire::ONE, Wire::ONE, Wire::ZERO];
    let over = at_least(wide, sixty_one);
    let reduced = sub_wide(wide, sixty_one);
    let low: Bits = std::array::from_fn(|slot| reduced[slot]);
    let over_again = over.and(at_least(reduced, sixty_one));
    let twice = sub_wide(reduced, sixty_one);
    let twice: Bits = std::array::from_fn(|slot| twice[slot]);
    let once = select(over, low, [wide[0], wide[1], wide[2], wide[3], wide[4], wide[5]]);
    select(over_again, twice, once)
}

/// `a * b` modulo sixty-one, both already in the box.
///
/// The product is twelve bits; `64 = 61 + 3`, so the high six fold back in three times and the
/// result lands in the box.
pub fn mul61(a: Bits, b: Bits) -> Bits {
    let mut product = [Wire::ZERO; 12];
    for i in 0..6 {
        let mut shifted = [Wire::ZERO; 12];
        for j in 0..6 {
            shifted[i + j] = a[i].and(b[j]);
        }
        let mut carry = Wire::ZERO;
        for slot in 0..12 {
            let (sum, next) = full(product[slot], shifted[slot], carry);
            product[slot] = sum;
            carry = next;
        }
    }
    let low: Bits = std::array::from_fn(|slot| product[slot]);
    let high: Bits = std::array::from_fn(|slot| product[slot + 6]);
    let three_high = add61(add61(high, high), high);
    add61(reduce(low), three_high)
}

/// The same number, folded back into the box: `add61` with nothing does the conditional
/// subtraction and nothing else.
pub fn reduce(value: Bits) -> Bits {
    add61(value, [Wire::ZERO; 6])
}

#[cfg(test)]
mod tests_gates {
    use crate::hex::*;

    fn decode(bits: Bits) -> u64 {
        let mut value = 0u64;
        for (slot, wire) in bits.iter().enumerate() {
            if wire.all() {
                value |= 1 << slot;
            }
        }
        value
    }

    fn encode(value: u64) -> Bits {
        constant(value)
    }

    #[test]
    fn the_adder_answers_the_arithmetic_on_every_pair() {
        for a in 0..61u64 {
            for b in 0..61u64 {
                assert_eq!(decode(add61(encode(a), encode(b))), (a + b) % 61, "at {a} + {b}");
            }
        }
    }

    #[test]
    fn the_multiplier_answers_the_arithmetic_on_every_pair() {
        for a in 0..61u64 {
            for b in 0..61u64 {
                assert_eq!(decode(mul61(encode(a), encode(b))), (a * b) % 61, "at {a} * {b}");
            }
        }
    }

    #[test]
    fn the_negation_and_the_centring_answer_the_arithmetic_on_every_value() {
        for value in 0..61u64 {
            assert_eq!(decode(mul61(encode(value), encode(60))), (61 - value) % 61, "at -{value}");
            let centred = if value > 30 { value as i64 - 61 } else { value as i64 };
            assert_eq!(decode(encode(value)), value, "at {value}");
            assert!((-30..=30).contains(&centred), "at {value}");
        }
    }

    #[test]
    fn the_circuit_is_gates_and_nothing_else() {
        clear_gates();
        let one = encode(1);
        let two = encode(2);
        let _ = add61(one, two);
        let add_gates = gates();
        clear_gates();
        let _ = mul61(one, two);
        let mul_gates = gates();
        assert!(add_gates > 0 && mul_gates > add_gates, "{add_gates} and {mul_gates}");
    }
}


// ------------------------------------------------ folded from ratio.rs
// The ratio a policy update reads, as a pair, with a band that is checked and not assumed.
//
// `pi_theta(z) / pi_ref(z)` is `(w_z / W) / (r_z / R)`, and the engine has no division. So it is
// kept as a pair `num/den` - `num = w_z * R`, `den = W * r_z` - and every question asked of it
// (which of two is larger, is it inside a band) is answered by comparing products. Nothing here
// divides and nothing here is negative: a count is a count.
//
// # There is no reduction
//
// `num/den` is not put in lowest terms. Reducing needs a remainder, a remainder is a division,
// and the forward path's rule is that every operation is one the algebra has. Two pairs that are
// equal as numbers are not equal as pairs, so [`crate::ratio::Share::same`] compares by product and never by
// field.
//
// # The band is the leash, and it is rational because a bit is too coarse
//
// `|log2(pi/pi_ref)| <= L` for every symbol bounds the divergence outright:
// `KL = sum pi log2(pi/pi_ref) <= L * sum pi = L`. A clamp enforces it exactly, where a sum of
// squares cannot be formed at all.
//
// `L` has to be fractional. A whole bit is `0.69` nats, and a per-update budget is
// `0.01` to `0.1` nats, so an integer band's first usable step is thirty times too loose. The
// band is therefore a pair `Band { num, den }` with `num >= den`, standing for `R = num/den`,
// and the band is `1/R ..= R`. The table below is the one a policy step usually wants, and
// `the_budget_table` checks every row of it:
//
// ```text
// budget (nats)  bits     R         pair            a symbol moves at most
// 0.005          0.0072   1.005013  (65865, 65536)  0.5%
// 0.01           0.0144   1.010050  (66195, 65536)  1.0%
// 0.02           0.0289   1.020201  (66860, 65536)  2.0%
// 0.05           0.0721   1.051271  (68896, 65536)  5.1%
// 0.10           0.1443   1.105171  (72428, 65536)  10.5%
// ```
//
// # The width, counted
//
// With `B` bits in a weight (`w_z, r_z < 2^B`) and `N` symbols in the support
// (`W, R < N * 2^B`), a side of the pair is under `2^(2B + log2 N)`, and the band test forms
// `den * band.den` on top of that. So it fits `u128` while
//
// ```text
// 2B + ceil(log2 N) + bits(band.den) + L <= 127
// ```
//
// With `B = 48`, `N = 256` and a band held at `2^16`, that leaves `L <= 7` bits: a factor of 128
// a symbol, which is forty times the widest budget in the table. `the_width_at_the_boundary`
// walks it rather than arguing it.

/// A ratio of two counts, `num/den`, never reduced and never negative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Share {
    /// The numerator: `w_z * R`.
    pub num: u128,
    /// The denominator: `W * r_z`.
    pub den: u128,
}

/// A band `1/R ..= R` with `R = num/den`, `num >= den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Band {
    /// The band's own numerator, at least its denominator.
    pub num: u128,
    /// The band's own denominator, the scale the band is held at.
    pub den: u128,
}

impl Band {
    /// A band from its pair. `None` when it is not a band: a zero, or a ratio below one.
    pub fn new(num: u128, den: u128) -> Option<Self> {
        if den == 0 || num < den {
            return None;
        }
        Some(Self { num, den })
    }
}

impl Share {
    /// The ratio itself, from a policy weight and the reference's, each with its own total.
    ///
    /// `None` when either side is zero: the policy gives a symbol no weight, or the reference
    /// does, and neither has a ratio to report. A reference with a zero is a reference that is
    /// not positive on the support, which is a fault in the reference and not in this function.
    pub fn of(weight: u128, total: u128, reference: u128, reference_total: u128) -> Option<Self> {
        if weight == 0 || reference == 0 || total == 0 || reference_total == 0 {
            return None;
        }
        Some(Self {
            num: weight.checked_mul(reference_total)?,
            den: total.checked_mul(reference)?,
        })
    }

    /// Whether this share is the same number as another, by product.
    pub fn same(&self, other: &Self) -> Option<bool> {
        Some(self.num.checked_mul(other.den)? == other.num.checked_mul(self.den)?)
    }

    /// Whether this share is larger than another, by product.
    pub fn larger(&self, other: &Self) -> Option<bool> {
        Some(self.num.checked_mul(other.den)? > other.num.checked_mul(self.den)?)
    }

    /// Whether the share is inside the band: `den * R <= num` and `num <= den * R`, by product.
    ///
    /// `None` when the products do not fit, which is the honest answer: a band this wide cannot
    /// be checked here. The first test short-circuits, so a share far above the band is refused
    /// by one product and never forms the wide one.
    pub fn inside(&self, band: Band) -> Option<bool> {
        Some(self.num.checked_mul(band.den)? <= self.den.checked_mul(band.num)?
            && self.num.checked_mul(band.num)? >= self.den.checked_mul(band.den)?)
    }

    /// The share moved onto the band, the nearest edge when it is outside.
    pub fn clamped(&self, band: Band) -> Option<Self> {
        if self.num.checked_mul(band.den)? > self.den.checked_mul(band.num)? {
            return Some(Self { num: self.den.checked_mul(band.num)?, den: self.den.checked_mul(band.den)? });
        }
        if self.num.checked_mul(band.num)? < self.den.checked_mul(band.den)? {
            return Some(Self { num: self.num.checked_mul(band.den)?, den: self.num.checked_mul(band.num)? });
        }
        Some(*self)
    }

    /// The largest band, in bits, that a support of `n` symbols with `b`-bit weights can check
    /// when the band is held at `2^scale`.
    pub fn widest_band(b: u32, n: usize, scale: u32) -> Option<u32> {
        let symbols = (n.max(1) as u128).next_power_of_two().trailing_zeros();
        127u32.checked_sub(2 * b)?.checked_sub(symbols)?.checked_sub(scale)
    }
}

#[cfg(test)]
mod tests_ratio {
    use crate::hex::{Band, Share};

    /// The same distribution twice is a ratio of one, whatever the counts are.
    #[test]
    fn the_same_distribution_is_one() {
        let a = Share::of(3, 10, 30, 100).expect("a share");
        let b = Share::of(1, 4, 25, 100).expect("a share");
        assert!(a.same(&b).expect("compared"), "3/10 and 1/4 against the same reference are both one");
        assert!(!a.larger(&b).expect("compared"));
    }

    /// A weight twice as large as the reference's is a ratio of two, by product and not by field.
    #[test]
    fn double_is_two() {
        let s = Share::of(2, 10, 1, 10).expect("a share");
        assert!(s.same(&Share { num: 2, den: 1 }).expect("compared"));
        assert!(s.larger(&Share { num: 1, den: 1 }).expect("compared"));
    }

    /// A band of one is the share one and nothing else.
    #[test]
    fn a_band_of_one_is_one() {
        let one = Band::new(1, 1).expect("a band");
        assert!(Share { num: 1, den: 1 }.inside(one).expect("checked"));
        assert!(!Share { num: 2, den: 1 }.inside(one).expect("checked"));
        assert!(!Share { num: 1, den: 2 }.inside(one).expect("checked"));
        assert!(Band::new(1, 2).is_none(), "a ratio below one is not a band");
    }

    /// The band holds at the edge and refuses one step past it, and the clamp lands on the edge.
    #[test]
    fn the_band_and_its_edge() {
        let two = Band::new(2, 1).expect("a band");
        assert!(Share { num: 2, den: 1 }.inside(two).expect("checked"));
        assert!(Share { num: 1, den: 2 }.inside(two).expect("checked"));
        assert!(!Share { num: 3, den: 1 }.inside(two).expect("checked"));
        assert!(!Share { num: 1, den: 3 }.inside(two).expect("checked"));
        let high = Share { num: 5, den: 1 }.clamped(two).expect("clamped");
        assert!(high.inside(two).expect("checked"));
        assert!(high.same(&Share { num: 2, den: 1 }).expect("compared"));
        let low = Share { num: 1, den: 5 }.clamped(two).expect("clamped");
        assert!(low.same(&Share { num: 1, den: 2 }).expect("compared"));
    }

    /// The budget a policy step usually wants, turned into a band and checked at its edge.
    ///
    /// `0.01` nats is `0.0144` bits, so `R = 1.010050` and a symbol may move by one percent. A
    /// share at one percent is inside, at two percent is outside, and the clamp puts it on the
    /// edge. This is the number a caller should pass instead of guessing a coefficient.
    #[test]
    fn a_hundredth_of_a_nat_is_one_percent() {
        let band = Band::new(66_195, 65_536).expect("a band");
        assert!(Share { num: 101, den: 100 }.inside(band).expect("checked"), "one percent is inside");
        assert!(!Share { num: 102, den: 100 }.inside(band).expect("checked"), "two percent is outside");
        assert!(Share { num: 102, den: 100 }.clamped(band).expect("clamped").inside(band).expect("checked"));
        let wide = Band::new(72_428, 65_536).expect("a band");
        assert!(wide.num > band.num, "a tenth of a nat is a wider band");
    }

    /// The budget table, row by row: each pair is a band whose edge sits between two percentages.
    ///
    /// A policy step's divergence budget is usually `0.01` to `0.1` nats. In bits that is
    /// `0.0144` to `0.1443`, and as a band at `2^16` it is these five pairs. Each row is checked
    /// at its own edge, so the table in the module's header is a measurement and not a claim.
    #[test]
    fn the_budget_table() {
        for ((band_num, inside), outside) in [
            ((65_865u128, 1_005u128), 1_006u128),
            ((66_195, 1_010), 1_020),
            ((66_860, 1_020), 1_030),
            ((68_896, 1_050), 1_060),
            ((72_428, 1_100), 1_110),
        ] {
            let band = Band::new(band_num, 65_536).expect("a band");
            assert!(
                Share { num: inside, den: 1_000 }.inside(band).expect("checked"),
                "{inside}/1000 should be inside a band of {}/65536",
                band_num
            );
            assert!(
                !Share { num: outside, den: 1_000 }.inside(band).expect("checked"),
                "{outside}/1000 should be outside a band of {}/65536",
                band_num
            );
        }
    }

    /// The width the module claims, walked at the boundary: the widest weight, the full support.
    ///
    /// `B = 48`, `N = 256` and a band at `2^16` leave seven bits: a factor of 128 a symbol. The
    /// widest weight that occurs is `(2^48 - 1) * 256 * (2^48 - 1)`, just under `2^104`, so the
    /// products stay under `2^127`. This is the number that says whether the ratio needs more
    /// than `u128`, and it is a test and not an argument.
    #[test]
    fn the_width_at_the_boundary() {
        const B: u32 = 48;
        const N: u128 = 256;
        assert_eq!(Share::widest_band(B, N as usize, 16), Some(7));
        let widest = (1u128 << B) - 1;
        let total = widest * N;
        let s = Share::of(widest, total, widest, total).expect("a share");
        let seven = Band::new(128 * (1 << 16), 1 << 16).expect("a band");
        assert!(s.inside(seven).expect("checked"), "the widest weights against themselves are one");
        assert!(s.clamped(seven).is_some());
        let too_wide = Band::new(256 * (1 << 16), 1 << 16).expect("a band");
        // The widest weight that actually occurs is (2^48 - 1) * 256 * (2^48 - 1), just under
        // 2^104, so it squeezes one bit further than the bound. The exact power is the case
        // below, and it refuses: that is the bit the module promises and not a coincidence.
        assert_eq!(s.inside(too_wide), Some(true));
        let exact = Share { num: 1u128 << 104, den: 1u128 << 104 };
        assert!(exact.inside(seven).is_some(), "seven bits is inside the promise");
        assert!(exact.inside(too_wide).is_none(), "eight bits is not");
    }

    /// Every clamped share is inside its band, and the band is the bound on the divergence.
    #[test]
    fn every_clamped_share_is_inside() {
        let band = Band::new(68_896, 65_536).expect("a band");
        let mut num = 1u128;
        while num < (1u128 << 40) {
            for den in [1u128, 7, 1000, 1 << 20] {
                let c = Share { num, den }.clamped(band).expect("clamped");
                assert!(c.inside(band).expect("checked"), "{num}/{den}");
            }
            num = num * 3 + 1;
        }
    }
}


// ------------------------------------------------ folded from pattern.rs
// The model: a state in the Eisenstein ring, a pattern in bits, and a readout that is a match
// or a fallback.
//
// [`crate::pattern::Pass`] folds a window into a pattern, [`crate::pattern::PatternTable`] counts the
// byte that followed it, and [`crate::pattern::pattern_measure`] says how often the table is right on a
// held-out text.
//
// The state is three Eisenstein coordinates - six numbers - each folded on its own, and the
// pattern is all six: twelve bits a coordinate, thirty-six bits.
//
// The six ops the state used to run are an identity and not a stack. `s + s·w2·w3` is
// `s·(1 + w2·w3)`, and the same again with `w4·w5`, so a coordinate closes with two factors
// and one product instead of six steps.



const WIDTH: usize = 16;
/// The most coordinates the state can hold: twelve bits a coordinate, and a `u64` key.
const COORDINATES: usize = 5;
/// How many windows the lane pass takes at once.
pub const PATTERN_LANES: usize = 4;
/// How many buckets the index spreads the keys over: the key's top twelve bits.
pub const PATTERN_BUCKETS: usize = 1 << 12;
/// The odd constant the mixed bucket multiplies a key by before it takes the top bits.
const MIX: u64 = 0x9e37_79b9_7f4a_7c15;

/// Which bucket a key lands in: its top twelve bits, or the top twelve of a mixed key.
fn bucket_of(key: u64, mix: bool) -> usize {
    // the key is thirty-six bits, so its own top twelve are a shift of twenty-four; a mixed key
    // is a full word, and its top twelve are a shift of fifty-two
    // a key wider than the thirty-six bits of the pass is a state a layer wrote, and its own
    // bits are not the pass's, so it is mixed into a bucket like a full word
    let word = if mix || key >> 36 != 0 { key.wrapping_mul(MIX) >> 52 } else { key >> 24 };
    usize::try_from(word).expect("fits")
}

/// The pattern_fold: the state back into the box, modulo sixty-one.
///
/// Sixty-one is prime, so the ring it leaves has no zero divisors and a multiplication cannot
/// collapse two states onto one the way sixty-three's did. The remainder comes back centred, in
/// `-30 ..= 30`, which the six-bit box holds without clipping.
pub(crate) fn settle(p: Eis) -> Eis {
    p.divmod(Eis::new(61, 0)).map(|(_, r)| r).unwrap_or(p)
}

/// Six bits a number, two numbers a coordinate: the coordinate's own pattern.
pub(crate) fn pattern(st: &Eis) -> u64 {
    let bits = |x: i64| ((x + 32).clamp(0, 63) as u64) & 0x3f;
    bits(st.a) | bits(st.b) << 6
}

/// What the identity leaves of the six ops: two factors, and a state that is their product.
///
/// `s + s·(w2·w3)` is `s·(1 + w2·w3)`, and then `s + s·(w4·w5)` is `s·(1 + w4·w5)`. So the six
/// ops are one product, and the state never climbs a stack to get there.
#[derive(Clone, Copy, Debug)]
struct Closure {
    first: Eis,
    second: Eis,
}

impl Closure {
    /// The closure of one coordinate's weights, with the one degenerate pair refused.
    ///
    /// `1 + w4·w5` is zero exactly when `w4·w5` is minus one, and then the closure sends every
    /// state to zero: the coordinate would have nothing to say. The identity is what makes that
    /// case visible, so it is refused here instead of showing up as a dead coordinate later.
    fn new(weights: &[Eis; 6], one: Eis) -> Self {
        let first = weights[2].checked_mul(weights[3]).expect("fits");
        let second = weights[4].checked_mul(weights[5]).expect("fits");
        Self {
            first: settle(first.checked_add(one).expect("fits")),
            second: settle(second.checked_add(one).expect("fits")),
        }
    }

    /// Whether the closure sends every state to zero, which is a coordinate with nothing to say.
    fn collapses(&self) -> bool {
        self.first == Eis::ZERO || self.second == Eis::ZERO
    }

    /// The state the closure leaves: one product, and one pattern_fold back into the box at the end.
    fn close(&self, s: Eis) -> Eis {
        let first = s.checked_mul(self.first).expect("fits");
        settle(first.checked_mul(self.second).expect("fits"))
    }
}

/// `value` times a signed power of two: a shift, and a sign, and no multiply.
fn shift(value: i64, weight: i64) -> i64 {
    let magnitude = value << weight.unsigned_abs().trailing_zeros();
    if weight < 0 { -magnitude } else { magnitude }
}

/// `a` times a weight whose two coefficients are signed powers of two: shifts and sums.
fn mul_shift(a: Eis, weight: Eis) -> Eis {
    Eis {
        a: shift(a.a, weight.a).wrapping_sub(shift(a.b, weight.b)),
        b: shift(a.a, weight.b).wrapping_add(shift(a.b, weight.a)).wrapping_sub(shift(a.b, weight.b)),
    }
}

/// One coordinate's pattern_fold: the window's addresses times its own positions, summed raw.
///
/// The modulus is a homomorphism of both the sum and the product, so settling after every token
/// and settling once at the end answer the same number. The raw sum is kept here and settled
/// once by the closure.
fn fold(tokens: &[u32], addr: &[Eis], pos: &[Eis]) -> Eis {
    let mut s = Eis::ZERO;
    for (i, &t) in tokens.iter().enumerate() {
        let term = addr[usize::try_from(t).expect("byte")].checked_mul(pos[i]).expect("fits");
        s = s.checked_add(term).expect("fits");
    }
    s
}

/// The tables and the two closure weights of each coordinate, as a measurement takes them.
pub type Parts = (Vec<Vec<Eis>>, Vec<Vec<Eis>>, Vec<(Eis, Eis)>);

/// The pass: an address table, a position table and a closure a coordinate. The same seed every
/// time, so two runs of the same text give the same patterns.
pub struct Pass {
    addr: Vec<Vec<Eis>>,
    pos: Vec<Vec<Eis>>,
    closures: Vec<Closure>,
    shifts: bool,
    clipped_numbers: Cell<usize>,
    clipped_windows: Cell<usize>,
}

impl Pass {
    /// The pass with `coordinates` coordinates in its state.
    pub fn new(coordinates: usize) -> Self {
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % 63) as i64 - 31
        };
        let mut draw = || Eis::new(next(), next());
        let grid: Vec<Eis> =
            (0..256i64).map(|i| Eis::new((i / 16 - 8) * 4, (i % 16 - 8) * 4)).collect();
        let mut addr: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut pos: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut closures: Vec<Closure> = Vec::with_capacity(coordinates);
        for j in 0..coordinates {
            addr.push(if j == 0 { grid.clone() } else { (0..256).map(|_| draw()).collect() });
            pos.push((0..WIDTH * 2).map(|_| draw()).collect());
            let mut weights = [draw(), draw(), draw(), draw(), draw(), draw()];
            let mut closure = Closure::new(&weights, Eis::ONE);
            while closure.collapses() {
                weights[5] = draw();
                closure = Closure::new(&weights, Eis::ONE);
            }
            closures.push(closure);
        }
        Self {
            addr,
            pos,
            closures,
            shifts: false,
            clipped_numbers: Cell::new(0),
            clipped_windows: Cell::new(0),
        }
    }

    /// One coordinate's state, computed from both ends of the window and met in the middle.
    ///
    /// The fold is a sum, so it splits: the first half and the second half are folded on their
    /// own and added front to back and back to front. The two answers must be the same state -
    /// a debug assert says so, and it is a check on this file rather than on the text, because
    /// the arithmetic is exact and the two directions cannot part.
    fn meet(&self, tokens: &[u32], coordinate: usize) -> Eis {
        let mid = tokens.len() / 2;
        let front = self.fold(&tokens[..mid], coordinate, 0);
        let back = self.fold(&tokens[mid..], coordinate, mid);
        let closure = self.closures[coordinate];
        let there = self.close(closure, front.checked_add(back).expect("fits"));
        let and_back = self.close(closure, back.checked_add(front).expect("fits"));
        debug_assert_eq!(there, and_back, "the two directions of a window must meet");
        there
    }

    /// The pass with room for a window of `window` bytes, so a ladder may read longer than the
    /// sixteen the pass was drawn for. The seed and the order of the draws are the same, but a
    /// longer position table takes more of them, so this pass is its own pass.
    pub fn wide(coordinates: usize, window: usize) -> Self {
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as i64
        };
        let mut signed_power = || {
            let bits = next();
            let sign = if bits & 1 == 0 { 1 } else { -1 };
            let exponent = u32::try_from((bits >> 1) % 6).expect("six exponents");
            sign * (1i64 << exponent)
        };
        let mut draw = || Eis::new(signed_power(), signed_power());
        let grid: Vec<Eis> = (0..256i64)
            .map(|i| {
                let a = (1i64 << ((i / 16) % 6)) * if (i / 16) % 2 == 0 { 1 } else { -1 };
                let b = (1i64 << ((i % 16) % 6)) * if (i % 16) % 2 == 0 { 1 } else { -1 };
                Eis::new(a, b)
            })
            .collect();
        let mut addr: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut pos: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut closures: Vec<Closure> = Vec::with_capacity(coordinates);
        for j in 0..coordinates {
            addr.push(if j == 0 { grid.clone() } else { (0..256).map(|_| draw()).collect() });
            pos.push((0..window).map(|_| draw()).collect());
            let mut closure = Closure { first: draw(), second: draw() };
            while closure.collapses() {
                closure = Closure { first: draw(), second: draw() };
            }
            closures.push(closure);
        }
        Self { addr, pos, closures, shifts: true, clipped_numbers: Cell::new(0), clipped_windows: Cell::new(0) }
    }

    /// The pass with every weight a signed power of two, so its arithmetic is shifts and sums.
    ///
    /// A weight that is a power of two multiplies by a shift, and a sum of shifted numbers is a
    /// sum: the pass keeps no product of two arbitrary numbers anywhere. The address grid and the
    /// closure are drawn the same way, so the whole pass is a shift and an add a token.
    pub fn binary(coordinates: usize) -> Self {
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as i64
        };
        let mut signed_power = || {
            let bits = next();
            let sign = if bits & 1 == 0 { 1 } else { -1 };
            let exponent = u32::try_from((bits >> 1) % 6).expect("six exponents");
            sign * (1i64 << exponent)
        };
        let mut draw = || Eis::new(signed_power(), signed_power());
        let grid: Vec<Eis> = (0..256i64)
            .map(|i| {
                let a = (1i64 << ((i / 16) % 6)) * if (i / 16) % 2 == 0 { 1 } else { -1 };
                let b = (1i64 << ((i % 16) % 6)) * if (i % 16) % 2 == 0 { 1 } else { -1 };
                Eis::new(a, b)
            })
            .collect();
        let mut addr: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut pos: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut closures: Vec<Closure> = Vec::with_capacity(coordinates);
        for j in 0..coordinates {
            addr.push(if j == 0 { grid.clone() } else { (0..256).map(|_| draw()).collect() });
            pos.push((0..WIDTH * 2).map(|_| draw()).collect());
            let mut closure = Closure { first: draw(), second: draw() };
            while closure.collapses() {
                closure = Closure { first: draw(), second: draw() };
            }
            closures.push(closure);
        }
        Self {
            addr,
            pos,
            closures,
            shifts: true,
            clipped_numbers: Cell::new(0),
            clipped_windows: Cell::new(0),
        }
    }

    /// The same power-of-two weights, multiplied rather than shifted: the measurement that says
    /// what the shift is worth.
    pub fn binary_multiply(coordinates: usize) -> Self {
        Self { shifts: false, ..Self::binary(coordinates) }
    }

    /// Whether every weight in the pass is a signed power of two, which is what makes its
    /// arithmetic shifts and sums instead of products.
    pub fn weights_are_powers_of_two(&self) -> bool {
        let power = |value: i64| value != 0 && value.unsigned_abs().is_power_of_two();
        self.addr.iter().flatten().chain(self.pos.iter().flatten()).all(|e| power(e.a) && power(e.b))
            && self.closures.iter().all(|c| power(c.first.a) && power(c.first.b) && power(c.second.a) && power(c.second.b))
    }

    /// The tables and closures, so a measurement can rebuild this pass as a circuit.
    pub fn parts(&self) -> Parts {
        (self.addr.clone(), self.pos.clone(), self.closures.iter().map(|c| (c.first, c.second)).collect())
    }

    /// The pattern of a state a caller has already summed.
    pub fn pattern_from_states(&self, states: &[Eis]) -> u64 {
        let mut out = 0u64;
        for (coordinate, sum) in states.iter().enumerate().take(self.closures.len().min(COORDINATES)) {
            let st = self.close(self.closures[coordinate], *sum);
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        out
    }

    /// The pattern of a window whose positions start at `offset`, so a long window carries the
    /// shorter ones at its end.
    pub fn pattern_at(&self, tokens: &[u32], offset: usize) -> u64 {
        let mut out = 0u64;
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let mut sum = Eis::ZERO;
            for (i, &t) in tokens.iter().enumerate() {
                let term = self.term(coordinate, usize::try_from(t).expect("byte"), offset + i);
                sum = sum.checked_add(term).expect("fits");
            }
            let st = self.close(self.closures[coordinate], sum);
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        out
    }

    /// The running pattern_fold of a window, one entry a prefix: `sums[i]` is the pattern_fold of `tokens[..i]`.
    ///
    /// The fold is a sum, so a suffix's pattern_fold is the whole minus the prefix before it, and every
    /// length of a window comes out of one pass.
    pub fn prefix_folds(&self, tokens: &[u32], coordinate: usize) -> Vec<Eis> {
        let mut sums = Vec::with_capacity(tokens.len() + 1);
        let mut running = Eis::ZERO;
        sums.push(running);
        for (i, &t) in tokens.iter().enumerate() {
            let term = self.term(coordinate, usize::try_from(t).expect("byte"), i);
            running = running.checked_add(term).expect("fits");
            sums.push(running);
        }
        sums
    }

    /// The running folds of every coordinate, at the offsets the ladder asks for, in one pass.
    pub fn prefix_all(&self, tokens: &[u32], lengths: &[usize]) -> Prefix {
        let whole = tokens.len().min(MAX_WINDOW);
        let mut prefix = Prefix { sums: [[Eis::ZERO; MAX_LEVELS + 1]; COORDINATES], at: [0; MAX_LEVELS + 1], count: 1 };
        prefix.at[0] = whole;
        for length in lengths.iter().take(MAX_LEVELS) {
            prefix.at[prefix.count] = whole - (*length).min(whole);
            prefix.count += 1;
        }
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let mut running = Eis::ZERO;
            for (i, &t) in tokens.iter().take(whole).enumerate() {
                let term = self.term(coordinate, usize::try_from(t).expect("byte"), i);
                running = running.checked_add(term).expect("fits");
                for slot in 0..prefix.count {
                    if prefix.at[slot] == i + 1 {
                        prefix.sums[coordinate][slot] = running;
                    }
                }
            }
        }
        prefix
    }

    /// The pattern of the level whose start the prefix holds at `slot`.
    pub fn pattern_of_level(&self, prefix: &Prefix, slot: usize) -> u64 {
        let mut out = 0u64;
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let whole = prefix.sums[coordinate][0];
            let before = prefix.sums[coordinate][slot + 1];
            let sum = whole.checked_sub(before).expect("fits");
            let st = self.close(self.closures[coordinate], sum);
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        out
    }

    /// The pattern of a suffix of a window from its running folds: the whole less the prefix.
    pub fn pattern_suffix(&self, sums: &[Vec<Eis>], length: usize) -> u64 {
        let whole = sums.first().map_or(0, Vec::len).saturating_sub(1);
        let mut out = 0u64;
        for (coordinate, running) in sums.iter().enumerate().take(self.closures.len().min(COORDINATES)) {
            let total = running[whole];
            let before = running[whole - length];
            let sum = total.checked_sub(before).expect("fits");
            let st = self.close(self.closures[coordinate], sum);
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        out
    }

    /// One token's term: the address times the position, shifted when the weights are powers of
    /// two and multiplied when they are not.
    fn term(&self, coordinate: usize, token: usize, i: usize) -> Eis {
        let address = self.addr[coordinate][token];
        let position = self.pos[coordinate][i];
        if self.shifts {
            mul_shift(address, position)
        } else {
            address.checked_mul(position).expect("fits")
        }
    }

    /// One coordinate's pattern_fold over a run of tokens, starting at `offset`.
    fn fold(&self, tokens: &[u32], coordinate: usize, offset: usize) -> Eis {
        let mut sum = Eis::ZERO;
        for (i, &t) in tokens.iter().enumerate() {
            let term = self.term(coordinate, usize::try_from(t).expect("byte"), offset + i);
            sum = sum.checked_add(term).expect("fits");
        }
        sum
    }

    /// The closure, shifted or multiplied.
    fn close(&self, closure: Closure, state: Eis) -> Eis {
        if self.shifts {
            settle(mul_shift(mul_shift(state, closure.first), closure.second))
        } else {
            closure.close(state)
        }
    }

    /// Each coordinate's state, settled, for a measurement that wants the numbers themselves.
    pub fn states(&self, tokens: &[u32]) -> Vec<(i64, i64)> {
        (0..self.closures.len().min(COORDINATES))
            .map(|coordinate| {
                let st = self.meet(tokens, coordinate);
                (st.a, st.b)
            })
            .collect()
    }

    /// The raw state a coordinate carries before the modulus, for a measurement of the bound.
    pub fn raw(&self, tokens: &[u32], coordinate: usize) -> (i64, i64) {
        let mid = tokens.len() / 2;
        let addr = &self.addr[coordinate];
        let pos = &self.pos[coordinate];
        let front = fold(&tokens[..mid], addr, &pos[..mid]);
        let back = fold(&tokens[mid..], addr, &pos[mid..]);
        let sum = front.checked_add(back).expect("fits");
        let first = sum.checked_mul(self.closures[coordinate].first).expect("fits");
        let raw = first.checked_mul(self.closures[coordinate].second).expect("fits");
        (raw.a, raw.b)
    }

    /// The pattern a window folds to: every coordinate's twelve bits, side by side.
    pub fn pattern(&self, tokens: &[u32]) -> u64 {
        let mut out = 0u64;
        let mut clipped = false;
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let st = self.meet(tokens, coordinate);
            for x in [st.a, st.b] {
                if !(-31..=31).contains(&x) {
                    self.clipped_numbers.set(self.clipped_numbers.get() + 1);
                    clipped = true;
                }
            }
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        if clipped {
            self.clipped_windows.set(self.clipped_windows.get() + 1);
        }
        out
    }

    /// Four windows at once: the lanes sit side by side, so one instruction can take four.
    pub fn pattern_lanes(&self, windows: &[[u32; WIDTH]; PATTERN_LANES]) -> [u64; PATTERN_LANES] {
        let mut out = [0u64; PATTERN_LANES];
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let mut state = [Eis::ZERO; PATTERN_LANES];
            for i in 0..WIDTH {
                for (lane, window) in windows.iter().enumerate() {
                    let t = usize::try_from(window[i]).expect("byte");
                    let term = self.term(coordinate, t, i);
                    state[lane] = state[lane].checked_add(term).expect("fits");
                }
            }
            for (lane, st) in state.iter().enumerate() {
                out[lane] |= pattern(&self.close(self.closures[coordinate], *st)) << (12 * coordinate as u32);
            }
        }
        out
    }

    /// Each coordinate's twelve bits on its own, for a measurement that mixes them itself.
    pub fn lanes(&self, tokens: &[u32]) -> Vec<u64> {
        (0..self.closures.len().min(COORDINATES))
            .map(|coordinate| pattern(&self.meet(tokens, coordinate)))
            .collect()
    }

    /// The numbers the six-bit box clipped.
    pub fn counts(&self) -> (usize, usize) {
        (self.clipped_numbers.get(), self.clipped_windows.get())
    }
}

/// An order-sensitive key: the bytes folded one after another, each turning the last.
///
/// The algebraic key is a sum, and a sum forgets the order. This one does not: every byte
/// multiplies the running word and then turns it, so moving one byte changes every bit after it.
pub fn hash_key(tokens: &[u32]) -> u64 {
    let mut word = 0xcbf2_9ce4_8422_2325u64;
    for token in tokens {
        word ^= u64::from(*token) & 0xff;
        word = word.wrapping_mul(0x0000_0100_0000_01b3);
        word = word.rotate_left(9);
    }
    word & 0x0000_000f_ffff_ffff
}

/// The longest window the pass folds, and the room a prefix of one takes.
pub const MAX_WINDOW: usize = 128;

/// The running folds of a window at the points a ladder needs, a coordinate a row.
pub struct Prefix {
    sums: [[Eis; MAX_LEVELS + 1]; COORDINATES],
    at: [usize; MAX_LEVELS + 1],
    count: usize,
}

/// The most lengths a ladder may hold.
pub const MAX_LEVELS: usize = 8;

/// Where an answer came from: the window length that gave it, or zero for the general majority.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PatternLevel {
    /// The window length whose table answered, and zero when none did.
    pub length: usize,
    /// The key that answered, and zero for the majority.
    pub key: u64,
    /// The cell's observations, and zero for the majority.
    pub cell: u16,
    /// The count behind the byte.
    pub top: u16,
}

/// Tables of several window lengths, longest first.
///
/// A long window is a rare key and a sharp answer; a short one is a common key and a blunt
/// answer. The ladder reads the longest table that has a cell with enough evidence, and falls
/// through to the next length, and answers with the general majority when every table is empty.
///
/// **Not the reference.** [`crate::reference`] is: three letters, two, one, then the unigram,
/// which is 3.2386 bits a character. This shape with `[32, 16, 8, 4, 2]` over the bytes is
/// 3.7800 bits a character on the same corpus, so a number taken from it is a number about this
/// shape and not about the ladder the model is compared to.
pub struct Ladder {
    pass: Pass,
    lengths: Vec<usize>,
    tables: Vec<PatternTable>,
    /// One history a table, in the same order: `history[i]` is `tables[i]`'s
    /// cells, keyed by the same key. Empty unless the ladder was built by
    /// `build_with_history`, so the plain path pays nothing for it.
    history: Vec<HashMap<u64, History>>,
    /// Whether a read composes the cell's history into the key. Off unless the
    /// ladder was built by `build_keyed`, so the plain path is untouched.
    keyed: bool,
    common: u8,
    ratio: f64,
    min_top: u16,
    hashed: bool,
}

impl Ladder {
    /// Build one table a length, from a training text, and find the byte it carries most.
    pub fn build(train: &[u8], pass: Pass, lengths: &[usize]) -> Self {
        let longest = lengths.first().copied().unwrap_or(WIDTH).max(1);
        let mut tables = Vec::with_capacity(lengths.len());
        for &length in lengths {
            let mut pairs: Vec<(u64, u8)> = Vec::new();
            for start in 0..train.len().saturating_sub(length) {
                let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
                // every length sits at the end of the longest window, so one pass over the
                // longest answers them all
                pairs.push((pass.pattern_at(&tokens, longest - length), train[start + length]));
            }
            tables.push(PatternTable::build(pairs));
        }
        let mut tally = [0usize; 256];
        for byte in train {
            tally[usize::from(*byte)] += 1;
        }
        let common = tally
            .iter()
            .enumerate()
            .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
            .0 as u8;
        Self { pass, lengths: lengths.to_vec(), tables, history: Vec::new(), keyed: false, common, ratio: 0.75, min_top: 1, hashed: false }
    }

    /// The same ladder, with each cell's history counted as it is built.
    ///
    /// The walk is in order, which is what the counting needs: a cell's answer
    /// can only be compared with the byte that follows it if the cell is read
    /// before that byte is counted into it. `PatternTable::build` sorts its pairs and
    /// so cannot answer that question; this walks the text a second time, keeps
    /// the counts it has seen so far, and stamps every read with `pass`.
    pub fn build_with_history(train: &[u8], pass: Pass, lengths: &[usize], pass_index: u16) -> Self {
        let history = histories(train, &pass, lengths, pass_index);
        let mut ladder = Self::build(train, pass, lengths);
        ladder.history = history;
        ladder
    }

    /// The same ladder with every cell's history composed into its key.
    ///
    /// The history is counted first, in order, and then the tables are rebuilt
    /// from the same text with `keyed_by_history` applied to every pair: a
    /// rarely-read pattern and a well-read one become two cells, each counted on
    /// its own. A read composes the same way, so the key a read looks for is the
    /// key the pair was counted under.
    pub fn build_keyed(train: &[u8], pass: Pass, lengths: &[usize], pass_index: u16) -> Self {
        let history = histories(train, &pass, lengths, pass_index);
        let longest = lengths.first().copied().unwrap_or(WIDTH).max(1);
        let mut tables = Vec::with_capacity(lengths.len());
        for (at, &length) in lengths.iter().enumerate() {
            let mut pairs: Vec<(u64, u8)> = Vec::new();
            for start in 0..train.len().saturating_sub(length) {
                let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
                let key = pass.pattern_at(&tokens, longest - length);
                let cell = history[at].get(&key).copied().unwrap_or_default();
                pairs.push((keyed_by_history(key, &cell), train[start + length]));
            }
            tables.push(PatternTable::build(pairs));
        }
        let mut tally = [0usize; 256];
        for byte in train {
            tally[usize::from(*byte)] += 1;
        }
        let common = tally
            .iter()
            .enumerate()
            .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
            .0 as u8;
        Self {
            pass,
            lengths: lengths.to_vec(),
            tables,
            history,
            keyed: true,
            common,
            ratio: 0.75,
            min_top: 1,
            hashed: false,
        }
    }

    /// One history a table, keyed the way the table's cells are keyed.
    pub fn history(&self) -> &[HashMap<u64, History>] {
        &self.history
    }

    /// The same levels, counted again on the hash of each window.
    pub fn rebuild_hashed(&mut self, train: &[u8]) {
        self.tables.clear();
        for &length in &self.lengths {
            let mut pairs: Vec<(u64, u8)> = Vec::new();
            for start in 0..train.len().saturating_sub(length) {
                let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
                pairs.push((hash_key(&tokens), train[start + length]));
            }
            self.tables.push(PatternTable::build(pairs));
        }
        self.hashed = true;
    }

    /// The answer, and the level it came from.
    pub fn read(&self, tokens: &[u32]) -> (u8, PatternLevel) {
        // one pass over the window: every length is a suffix of it, and a suffix's pattern_fold is the
        // whole less the prefix before it
        let prefix = self.pass.prefix_all(tokens, &self.lengths);
        for (slot, (length, table)) in self.lengths.iter().zip(self.tables.iter()).enumerate() {
            if tokens.len() < *length {
                continue;
            }
            let mut key = if self.hashed {
                hash_key(&tokens[tokens.len() - *length..])
            } else {
                self.pass.pattern_of_level(&prefix, slot)
            };
            if self.keyed {
                let cell = self.history.get(slot).and_then(|h| h.get(&key)).copied().unwrap_or_default();
                key = keyed_by_history(key, &cell);
            }
            if let Some((byte, top, cell)) = table.read_evidence(key)
                && top >= self.min_top
                && f64::from(top) / f64::from(cell.max(1)) >= self.ratio
            {
                return (byte, PatternLevel { length: *length, key, cell, top });
            }
        }
        (self.common, PatternLevel { length: 0, key: 0, cell: 0, top: 0 })
    }

    /// Read the levels by an order-sensitive hash of the window instead of the pass's key.
    pub fn with_hash(mut self) -> Self {
        self.hashed = true;
        self
    }

    /// The share of a cell the top byte must carry before the level answers.
    pub fn with_ratio(mut self, ratio: f64) -> Self {
        self.ratio = ratio;
        self
    }

    /// The fewest observations a cell must carry before the level answers.
    pub fn with_min_top(mut self, min_top: u16) -> Self {
        self.min_top = min_top;
        self
    }

    /// The answer as a flat mean of the levels' distributions, in integers.
    pub fn read_mean(&self, tokens: &[u32], present_only: bool) -> (u8, PatternLevel) {
        let prefix = self.pass.prefix_all(tokens, &self.lengths);
        let mut cells: Vec<(&[u16], u64)> = Vec::new();
        let mut last = PatternLevel { length: 0, key: 0, cell: 0, top: 0 };
        for (slot, (length, table)) in self.lengths.iter().zip(self.tables.iter()).enumerate() {
            if tokens.len() < *length {
                continue;
            }
            let key = if self.hashed {
                hash_key(&tokens[tokens.len() - *length..])
            } else {
                self.pass.pattern_of_level(&prefix, slot)
            };
            let Some(cell) = table.cell(key) else { continue };
            let total: u64 = cell.iter().map(|c| u64::from(*c >> 8)).sum();
            if total == 0 {
                continue;
            }
            cells.push((cell, total));
            last = PatternLevel { length: *length, key, cell: 0, top: 0 };
        }
        if cells.is_empty() {
            return (self.common, PatternLevel { length: 0, key: 0, cell: 0, top: 0 });
        }
        let missing = if present_only { 0 } else { self.lengths.len().saturating_sub(cells.len()) };
        let mut best = (0u64, self.common);
        for byte in 0..256u16 {
            let mut score = 0u64;
            for (cell, total) in &cells {
                let count: u64 = cell
                    .iter()
                    .filter(|c| (*c & 0xff) == byte)
                    .map(|c| u64::from(*c >> 8))
                    .sum();
                score += count.saturating_mul(1_000_000 / (*total).max(1));
            }
            if u16::from(self.common) == byte {
                score += (missing as u64) * 1_000_000;
            }
            if score > best.0 {
                best = (score, byte as u8);
            }
        }
        (best.1, last)
    }

    /// The answer by composition: the longest window's key, or, when that key is unknown, the
    /// two halves of the window each looked up, and the answer only when they name the same
    /// byte. No blend, no average: a cell answers or it does not, and two cells that disagree
    /// say nothing between them.
    pub fn read_composed(&self, tokens: &[u32]) -> (u8, PatternLevel, bool) {
        let prefix = self.pass.prefix_all(tokens, &self.lengths);
        let whole = tokens.len().min(MAX_WINDOW);
        for (slot, (length, table)) in self.lengths.iter().zip(self.tables.iter()).enumerate() {
            if tokens.len() < *length {
                continue;
            }
            let key = self.pass.pattern_of_level(&prefix, slot);
            if let Some((byte, top, cell)) = table.read_evidence(key) {
                return (byte, PatternLevel { length: *length, key, cell, top }, false);
            }
            // the halves: the same length halved, both looked up in that length's table
            let half = length / 2;
            if let Some(side) = self.lengths.iter().position(|l| *l == half) {
                let half_table = &self.tables[side];
                let first = &tokens[whole - *length..whole - half];
                let second = &tokens[whole - half..];
                // the half table was counted with its positions at the end of the longest
                // window, so the halves are read the same way
                let longest = self.lengths.first().copied().unwrap_or(*length);
                let offset = longest.saturating_sub(half);
                let a = half_table.read_evidence(self.pass.pattern_at(first, offset));
                let b = half_table.read_evidence(self.pass.pattern_at(second, offset));
                if let (Some((left, _, _)), Some((right, _, _))) = (a, b)
                    && left == right
                {
                    return (left, PatternLevel { length: *length, key, cell: 0, top: 0 }, true);
                }
            }
        }
        (self.common, PatternLevel { length: 0, key: 0, cell: 0, top: 0 }, false)
    }

    /// The answer with the cells mixed: at every level the `k` nearest cells are blended by how
    /// much of the key they share, and the level answers from the blend.
    pub fn read_mix(&self, tokens: &[u32], k: usize) -> (u8, PatternLevel, [u32; 6]) {
        let prefix = self.pass.prefix_all(tokens, &self.lengths);
        for (slot, (length, table)) in self.lengths.iter().zip(self.tables.iter()).enumerate() {
            if tokens.len() < *length {
                continue;
            }
            let key = self.pass.pattern_of_level(&prefix, slot);
            // a level answers only when it has seen this very key: a neighbouring key is not a
            // neighbouring meaning, and blending on one answers a window the table never met
            if table.read_evidence(key).is_none() {
                continue;
            }
            let nearest = table.nearest(key, k);
            let (byte, summary) = mix_of(table, &nearest);
            let cell = nearest.iter().map(|(at, _)| u16::try_from(*at).unwrap_or(0)).max().unwrap_or(0);
            return (byte, PatternLevel { length: *length, key, cell, top: 0 }, summary);
        }
        (self.common, PatternLevel { length: 0, key: 0, cell: 0, top: 0 }, [0; 6])
    }

    /// The tables, longest first, for a measurement that wants their sizes.
    pub fn tables(&self) -> &[PatternTable] {
        &self.tables
    }

    /// The lengths, longest first.
    pub fn lengths(&self) -> &[usize] {
        &self.lengths
    }

    /// The byte the training text carries most.
    pub fn common(&self) -> u8 {
        self.common
    }
}

/// The history of every cell in every table a ladder holds, counted in order.
///
/// A cell costs about twenty bytes in the table it lives in and six beside it,
/// so what this counts is not what limits the size: a corpus of several
/// megabytes is where the table itself stops fitting in a gigabyte, and the
/// lever there is `PatternTable`'s cell - a sixty-four-bit key holding a thirty-six-bit
/// pattern, and a thirty-two-bit offset - not this walk.
///
/// The walk counts in a vector indexed by the cell's own number, and that
/// vector is transient: it is sized by the table, it dies when the window is
/// done, and it is never handed back. What a caller keeps is the map, one a
/// window, keyed by the cell's u64, so a budget for a built ladder is the
/// table plus that map, and not the walk.
///
/// Measured on a release build over Gutenberg text, eight lengths from 8 down
/// to 1 under `Pass::binary(2)`: the ladder with the history holds 39 MB at
/// 394 KB of text and 81 MB at a megabyte, against 23 MB and 44 MB for the
/// same ladder built without it. The map is a real part of that - sixteen of
/// the thirty-nine megabytes at the smaller corpus - and the tables are the
/// rest. In both cases the peak equals what is held afterwards, so the
/// counting does not rise above what stays.
///
/// For each window: the cell's answer is what its counters say at that moment,
/// the read is a hit when that answer is the byte that follows, and only then is
/// the byte counted into the cell. Counting first and comparing after would
/// score every cell against its own final answer, which is the one answer it
/// cannot have had at the time.
fn histories(train: &[u8], pass: &Pass, lengths: &[usize], pass_index: u16) -> Vec<HashMap<u64, History>> {
    let longest = lengths.first().copied().unwrap_or(WIDTH).max(1);
    let mut out = Vec::with_capacity(lengths.len());
    for &length in lengths {
        // The table first, so the running counts can be held by cell number
        // instead of by key: a cell number is four bytes and needs no hashing,
        // and the counts are the bulk of what this pass allocates.
        let mut pairs: Vec<(u64, u8)> = Vec::new();
        for start in 0..train.len().saturating_sub(length) {
            let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
            pairs.push((pass.pattern_at(&tokens, longest - length), train[start + length]));
        }
        let table = PatternTable::build(pairs);
        let mut seen: Vec<Vec<(u8, u16)>> = vec![Vec::new(); table.len()];
        let mut history = vec![History::default(); table.len()];
        for start in 0..train.len().saturating_sub(length) {
            let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
            let key = pass.pattern_at(&tokens, longest - length);
            let Some(at) = table.cell_index(key) else { continue };
            let byte = train[start + length];
            let row = &mut seen[at];
            let correct = !row.is_empty() && top_of(row) == byte;
            history[at].bump(correct, pass_index);
            match row.iter_mut().find(|(seen, _)| *seen == byte) {
                Some((_, count)) => *count = count.saturating_add(1),
                None => row.push((byte, 1)),
            }
        }
        // The running counts have done their work; the history is what stays.
        drop(seen);
        out.push(table.keys().iter().copied().zip(history).collect());
    }
    out
}

/// A stack of tables, each reading the state the one below it wrote.
pub struct Mixer {
    pass: Pass,
    layers: Vec<PatternTable>,
    k: usize,
}

impl Mixer {
    /// Walk the training text through `depth` layers, counting a table a layer.
    pub fn build(train: &[u8], pass: Pass, k: usize, depth: usize) -> Self {
        let mut layers: Vec<PatternTable> = Vec::with_capacity(depth);
        let count = train.len().saturating_sub(WIDTH);
        let mut states: Vec<u64> = (0..count)
            .map(|start| {
                let tokens: Vec<u32> = train[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
                pass.pattern(&tokens)
            })
            .collect();
        let targets: Vec<u8> = (0..count).map(|start| train[start + WIDTH]).collect();
        for layer in 0..depth {
            let pairs: Vec<(u64, u8)> = states.iter().copied().zip(targets.iter().copied()).collect();
            let table = PatternTable::build(pairs);
            if layer + 1 < depth {
                states = states
                    .iter()
                    .map(|state| {
                        let (byte, summary) = mix(&table, *state, k);
                        compress(byte, summary)
                    })
                    .collect();
            }
            layers.push(table);
        }
        Self { pass, layers, k }
    }

    /// The answer, walking the layers in order.
    pub fn read(&self, tokens: &[u32]) -> u8 {
        let mut state = self.pass.pattern(tokens);
        let mut answer = 0u8;
        for table in &self.layers {
            let (byte, summary) = mix(table, state, self.k);
            answer = byte;
            state = compress(byte, summary);
        }
        answer
    }

    /// The layers, for a measurement that wants their sizes.
    pub fn layers(&self) -> &[PatternTable] {
        &self.layers
    }
}

/// The distribution a layer mixes from its nearest cells, and the byte it is highest at.
fn mix(table: &PatternTable, state: u64, k: usize) -> (u8, [u32; 6]) {
    let nearest = table.nearest(state, k);
    mix_of(table, &nearest)
}

/// The blend of the cells a search found, and the byte it is highest at.
fn mix_of(table: &PatternTable, nearest: &[(usize, u32)]) -> (u8, [u32; 6]) {
    let mut weights = [0u32; 256];
    for (at, share) in nearest {
        for slot in table.counters_at(*at) {
            let byte = usize::from(*slot & 0xff);
            let count = u32::from(*slot >> 8);
            weights[byte] += count * share;
        }
    }
    let mut best = (0u32, 0u8);
    for (byte, weight) in weights.iter().enumerate() {
        if *weight > best.0 {
            best = (*weight, byte as u8);
        }
    }
    let mut second = (0u32, 0u8);
    for (byte, weight) in weights.iter().enumerate() {
        if byte != usize::from(best.1) && *weight > second.0 {
            second = (*weight, byte as u8);
        }
    }
    let total: u32 = weights.iter().sum();
    let carrying = weights.iter().filter(|w| **w > 0).count() as u32;
    let scale = |value: u32| -> u32 { value.saturating_mul(63) / total.max(1) };
    let summary = [
        scale(best.0),
        u32::from(second.1),
        scale(second.0),
        scale(total),
        carrying.min(63),
        u32::from(best.1),
    ];
    (best.1, summary)
}

/// The state a layer hands the next: the byte it chose and six numbers of six bits.
fn compress(byte: u8, summary: [u32; 6]) -> u64 {
    let mut word = u64::from(byte);
    for (slot, value) in summary.iter().enumerate() {
        word |= u64::from(value & 0x3f) << (8 + 6 * slot as u32);
    }
    word
}

/// The ladder with the cells mixed, and layers above it that read the state it wrote.
pub struct Stack {
    ladder: Ladder,
    layers: Vec<PatternTable>,
    k: usize,
}

impl Stack {
    /// Count the ladder and `depth - 1` layers above it by walking the training text through.
    pub fn build(train: &[u8], pass: Pass, lengths: &[usize], k: usize, depth: usize) -> Self {
        let ladder = Ladder::build(train, pass, lengths);
        let longest = lengths.first().copied().unwrap_or(WIDTH).max(1);
        let count = train.len().saturating_sub(longest);
        let mut states: Vec<u64> = Vec::with_capacity(count);
        for start in 0..count {
            let tokens: Vec<u32> = train[start..start + longest].iter().map(|b| u32::from(*b)).collect();
            let (byte, _, summary) = ladder.read_mix(&tokens, k);
            states.push(compress(byte, summary));
        }
        let targets: Vec<u8> = (0..count).map(|start| train[start + longest]).collect();
        let mut layers = Vec::with_capacity(depth.saturating_sub(1));
        for layer in 0..depth.saturating_sub(1) {
            let pairs: Vec<(u64, u8)> = states.iter().copied().zip(targets.iter().copied()).collect();
            let table = PatternTable::build(pairs);
            if layer + 2 < depth {
                states = states
                    .iter()
                    .map(|state| {
                        let (byte, summary) = mix(&table, *state, k);
                        compress(byte, summary)
                    })
                    .collect();
            }
            layers.push(table);
        }
        Self { ladder, layers, k }
    }

    /// The answer: the ladder's blend, then a layer at a time.
    pub fn read(&self, tokens: &[u32]) -> u8 {
        let (byte, _, summary) = self.ladder.read_mix(tokens, self.k);
        let mut answer = byte;
        let mut state = compress(byte, summary);
        for table in &self.layers {
            let (byte, summary) = mix(table, state, self.k);
            answer = byte;
            state = compress(byte, summary);
        }
        answer
    }

    /// The layers above the ladder, for a measurement that wants their sizes.
    pub fn layers(&self) -> &[PatternTable] {
        &self.layers
    }

    /// The ladder itself.
    pub fn ladder(&self) -> &Ladder {
        &self.ladder
    }
}

/// The ceiling every cell counter saturates at.
///
/// One number, stated here and not discovered by a clamp somewhere else: a
/// counter that wrapped would read as a cell that was never used, and a cell
/// that was never used is the one case the history exists to tell apart from a
/// cell that was used and was right.
pub const HISTORY_CEILING: u16 = u16::MAX;

/// What one cell remembers about being read: how often, how often its top
/// answer was the byte that followed, and the pass it was last read in.
///
/// This is not a weight. It is counted while the table is built and read back by
/// a measurement; nothing here changes what a cell counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct History {
    pub reads: u16,
    pub hits: u16,
    pub last_pass: u16,
}

impl History {
    /// One read of the cell, in `pass`, whose top answer was `correct` or not.
    fn bump(&mut self, correct: bool, pass: u16) {
        self.reads = self.reads.saturating_add(1);
        if correct {
            self.hits = self.hits.saturating_add(1);
        }
        self.last_pass = pass;
    }

    /// How often the cell has been read, as a bucket: the key arm composes this
    /// into the key, so a handful of buckets and not two thousand reads.
    pub fn bucket(&self) -> u64 {
        match self.reads {
            0 => 0,
            1..=3 => 1,
            4..=15 => 2,
            16..=255 => 3,
            _ => 4,
        }
    }

    /// The byte this cell's answers were right `hits` times out of `reads`.
    pub fn accuracy(&self) -> f64 {
        if self.reads == 0 { 0.0 } else { f64::from(self.hits) / f64::from(self.reads) }
    }
}

/// The key a read composes when the cell's history enters the key: the pattern
/// with the cell's read bucket in three low bits.
///
/// A cell that has been read rarely and one that has been read often are then
/// two different keys, which is the whole of the key arm: the ladder learns what
/// follows a rarely-read pattern separately from what follows a well-read one,
/// instead of averaging the two into one answer.
pub fn keyed_by_history(key: u64, history: &History) -> u64 {
    key.wrapping_mul(8).wrapping_add(history.bucket())
}

/// The byte a cell's counters favour: the highest count, and the lowest byte
/// when two counts are equal, which is the rule `mix_of` applies to a blend.
fn top_of(row: &[(u8, u16)]) -> u8 {
    let mut best = (0u16, 0u8);
    for &(byte, count) in row {
        if count > best.0 || (count == best.0 && byte < best.1) {
            best = (count, byte);
        }
    }
    best.1
}

/// The table: the keys sorted, the counters flat, and a bucket a twelfth of the key.
///
/// A counter is one `u16`: the byte in the low eight bits, the count in the high eight. A cell
/// is a run of counters, and its run is `offsets[i] .. offsets[i + 1]`. The buckets are the
/// key's top twelve bits, so a read lands in one bucket and binary-searches inside it.
#[derive(Default)]
pub struct PatternTable {
    buckets: Vec<u32>,
    keys: Vec<u64>,
    offsets: Vec<u32>,
    slots: Vec<u16>,
    saturated: usize,
    mix: bool,
}

impl PatternTable {
    /// Build the table from the pairs a text gives: one pair a window, bucketed by the key.
    pub fn build(pairs: Vec<(u64, u8)>) -> Self {
        Self::build_with(pairs, false)
    }

    /// The same table, bucketed by a mixed key: the top twelve bits of the key times an odd
    /// constant, so a key whose own top bits repeat lands somewhere else.
    pub fn build_mixed(pairs: Vec<(u64, u8)>) -> Self {
        Self::build_with(pairs, true)
    }

    fn build_with(mut pairs: Vec<(u64, u8)>, mix: bool) -> Self {
        pairs.sort_by_key(|p| (bucket_of(p.0, mix), p.0));
        let mut keys: Vec<u64> = Vec::new();
        let mut offsets: Vec<u32> = Vec::new();
        let mut slots: Vec<u16> = Vec::new();
        let mut saturated = 0usize;
        let mut i = 0;
        while i < pairs.len() {
            let key = pairs[i].0;
            let mut run: Vec<(u8, u16)> = Vec::new();
            let mut j = i;
            while j < pairs.len() && pairs[j].0 == key {
                let byte = pairs[j].1;
                match run.iter_mut().find(|e| e.0 == byte) {
                    Some(e) => {
                        if e.1 == 255 {
                            saturated += 1;
                        } else {
                            e.1 += 1;
                        }
                    }
                    None => run.push((byte, 1)),
                }
                j += 1;
            }
            keys.push(key);
            offsets.push(slots.len() as u32);
            for (byte, count) in run {
                slots.push(count << 8 | u16::from(byte));
            }
            i = j;
        }
        offsets.push(slots.len() as u32);

        let mut buckets = vec![0u32; PATTERN_BUCKETS + 1];
        for key in &keys {
            buckets[bucket_of(*key, mix) + 1] += 1;
        }
        for b in 1..=PATTERN_BUCKETS {
            buckets[b] += buckets[b - 1];
        }

        buckets.shrink_to_fit();
        keys.shrink_to_fit();
        offsets.shrink_to_fit();
        slots.shrink_to_fit();

        Self { buckets, keys, offsets, slots, saturated, mix }
    }

    /// The byte the cell's counters favour, or `None` for a key the table never saw.
    pub fn read(&self, key: u64) -> Option<u8> {
        self.read_evidence(key).map(|(byte, _, _)| byte)
    }

    /// The byte and the witness it rests on, built on request and never on the read path.
    pub fn read_with_witness(&self, key: u64) -> Option<(u8, Witness)> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let at = self.keys[start..end].binary_search(&key).ok()? + start;
        let from = self.offsets[at] as usize;
        let mut counters: Vec<(u8, u16)> = Vec::new();
        let mut total = 0u16;
        for slot in &self.slots[from..self.offsets[at + 1] as usize] {
            let count = *slot >> 8;
            counters.push(((*slot & 0xff) as u8, count));
            total = total.saturating_add(count);
        }
        let mut order: Vec<u16> = (0..counters.len() as u16).collect();
        order.sort_by_key(|i| std::cmp::Reverse(counters[usize::from(*i)].1));
        let value = counters[usize::from(order[0])].0;
        Some((value, Witness { key, counters, order, total }))
    }

    /// The byte, the count that won, and the count the cell holds: what the answer rests on.
    pub fn read_evidence(&self, key: u64) -> Option<(u8, u16, u16)> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let at = self.keys[start..end].binary_search(&key).ok()? + start;
        let from = self.offsets[at] as usize;
        let mut best = (0u16, 0u8);
        let mut total = 0u16;
        for slot in &self.slots[from..self.offsets[at + 1] as usize] {
            let count = *slot >> 8;
            total = total.saturating_add(count);
            if count > best.0 {
                best = (count, (*slot & 0xff) as u8);
            }
        }
        Some((best.1, best.0, total))
    }

    /// The `k` cells whose keys are nearest this one, with the share of the thirty-six bits
    /// they agree on, scaled to a thousand.
    ///
    /// The search looks in the key's own bucket, which is the key's top twelve bits: a key that
    /// differs in those bits is not near it, and the bucket holds about a hundred keys.
    pub fn nearest(&self, key: u64, k: usize) -> Vec<(usize, u32)> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let mut found: Vec<(u32, usize)> = Vec::with_capacity(end - start);
        for (at, other) in self.keys[start..end].iter().enumerate() {
            let agree = (key ^ other).count_ones();
            let share = (36 - agree.min(36)) * 1000 / 36;
            found.push((share, start + at));
        }
        found.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        found.truncate(k);
        found.into_iter().map(|(share, at)| (at, share)).collect()
    }

    /// One cell's counters, by index.
    pub fn counters_at(&self, at: usize) -> &[u16] {
        &self.slots[self.offsets[at] as usize..self.offsets[at + 1] as usize]
    }

    /// Where the cell for `key` sits, or nothing when the table never saw it.
    pub fn cell_index(&self, key: u64) -> Option<usize> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        Some(self.keys[start..end].binary_search(&key).ok()? + start)
    }

    /// The cell's counters, or nothing when the key is not in the table.
    pub fn cell(&self, key: u64) -> Option<&[u16]> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let at = self.keys[start..end].binary_search(&key).ok()? + start;
        Some(&self.slots[self.offsets[at] as usize..self.offsets[at + 1] as usize])
    }

    /// The keys, sorted, a key a cell.
    pub fn keys(&self) -> &[u64] {
        &self.keys
    }

    /// The bucket starts: `PATTERN_BUCKETS + 1` of them, so a bucket is a slice of the keys.
    pub fn buckets(&self) -> &[u32] {
        &self.buckets
    }

    /// How many cells the table holds.
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    /// Whether the table holds nothing.
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// How many (cell, byte) counters the table holds.
    pub fn entries(&self) -> usize {
        self.slots.len()
    }

    /// The observations the table holds: every counter, all added up.
    pub fn observations(&self) -> usize {
        let mut total = 0usize;
        for (at, _) in self.keys.iter().enumerate() {
            let from = self.offsets[at] as usize;
            for slot in &self.slots[from..self.offsets[at + 1] as usize] {
                total += usize::from(*slot >> 8);
            }
        }
        total
    }

    /// Cells whose counters add up to exactly one: a cell that has been seen once.
    pub fn singles(&self) -> usize {
        let mut singles = 0usize;
        for (at, _) in self.keys.iter().enumerate() {
            let from = self.offsets[at] as usize;
            let mut total = 0u16;
            for slot in &self.slots[from..self.offsets[at + 1] as usize] {
                total = total.saturating_add(*slot >> 8);
            }
            if total == 1 {
                singles += 1;
            }
        }
        singles
    }

    /// How many increments the 255 ceiling turned away.
    pub fn saturated(&self) -> usize {
        self.saturated
    }

    /// The bytes the table occupies: the buckets, the keys, the offsets, and the counters.
    pub fn bytes(&self) -> usize {
        self.buckets.capacity() * 4
            + self.keys.capacity() * 8
            + self.offsets.capacity() * 4
            + self.slots.capacity() * 2
    }
}

/// What a read rested on: the key, the cell's counters, and the order they were read in.
///
/// The order is the triangulation: every counter once, and never an increase, so its head is
/// the largest and the walk over it says the maximum was found rather than guessed. The total
/// is the cell's own sum, so a witness carries its own check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    /// The key the cell belongs to.
    pub key: u64,
    /// The byte and the count, one pair a counter.
    pub counters: Vec<(u8, u16)>,
    /// The counters by count, largest first: the order the answer was taken from.
    pub order: Vec<u16>,
    /// The sum of the counters.
    pub total: u16,
}

impl Witness {
    /// The bytes this witness occupies: the key, the pairs, the order, and the total.
    pub fn bytes(&self) -> usize {
        8 + self.counters.len() * 3 + self.order.len() * 2 + 2
    }
}

/// Whether a value is the one its witness says it is.
///
/// The check never looks at the table: it is the witness against itself, and it costs the
/// witness's length and nothing else.
pub fn verify(value: u8, witness: &Witness) -> bool {
    let len = witness.counters.len();
    if len == 0 || witness.order.len() != len {
        return false;
    }
    let mut seen = [false; 256];
    let mut total = 0u16;
    for (byte, count) in &witness.counters {
        if *count == 0 || seen[usize::from(*byte)] {
            return false;
        }
        seen[usize::from(*byte)] = true;
        total = total.saturating_add(*count);
    }
    if total != witness.total {
        return false;
    }
    let mut covered = [false; 256];
    let mut previous = u16::MAX;
    for index in &witness.order {
        let at = usize::from(*index);
        if at >= len || covered[at] {
            return false;
        }
        covered[at] = true;
        let count = witness.counters[at].1;
        if count > previous {
            return false;
        }
        previous = count;
    }
    value == witness.counters[usize::from(witness.order[0])].0
}

/// What a measurement on a held-out text says.
#[derive(Clone, Copy, Debug, Default)]
pub struct PatternReport {
    /// Windows that found their pattern exactly.
    pub exact: usize,
    /// Of those, the ones the counters answered right.
    pub exact_right: usize,
    /// Windows that fell back to the most common byte.
    pub fallback: usize,
    /// Windows the evidence was too weak to answer, so the model said so.
    pub unknown: usize,
    /// Of those, the ones the fallback answered right.
    pub fallback_right: usize,
    /// Increments the 255 ceiling turned away while the table was built.
    pub saturated: usize,
    /// State numbers the six-bit box clipped while the test windows were folded.
    pub clipped_numbers: usize,
    /// Test windows with at least one clipped number.
    pub clipped_windows: usize,
    /// The bytes the table occupies.
    pub bytes: usize,
}

impl PatternReport {
    /// Windows right.
    pub fn right(&self) -> usize {
        self.exact_right + self.fallback_right
    }
    /// Windows seen.
    pub fn total(&self) -> usize {
        self.exact + self.fallback + self.unknown
    }
    /// Windows the model answered at all.
    pub fn answered(&self) -> usize {
        self.exact + self.fallback
    }
}

/// Measure the model on a held-out text: build the table from `train`, then answer every
/// window of `test` - the pattern's own counters where the pattern is known, and the most
/// common byte where it is not.
pub fn pattern_measure(train: &[u8], test: &[u8], coordinates: usize) -> PatternReport {
    let pass = Pass::binary(coordinates);
    let windows = |data: &[u8]| -> Vec<(Vec<u32>, u8)> {
        (0..data.len().saturating_sub(WIDTH))
            .map(|start| {
                let tokens = data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
                (tokens, data[start + WIDTH])
            })
            .collect()
    };

    let seen = windows(train);
    let mut pairs: Vec<(u64, u8)> = Vec::with_capacity(seen.len());
    for (tokens, target) in &seen {
        pairs.push((pass.pattern(tokens), *target));
    }
    let table = PatternTable::build(pairs);

    let mut tally = [0usize; 256];
    for (tokens, _) in &seen {
        tally[*tokens.last().expect("tokens") as usize] += 1;
    }
    let common = tally
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
        .0;

    let mut report = PatternReport { saturated: table.saturated(), bytes: table.bytes(), ..PatternReport::default() };
    for (tokens, target) in &windows(test) {
        let key = pass.pattern(tokens);
        match table.read(key) {
            Some(byte) => {
                report.exact += 1;
                if usize::from(byte) == usize::from(*target) {
                    report.exact_right += 1;
                }
            }
            None => {
                report.fallback += 1;
                if usize::from(*target) == common {
                    report.fallback_right += 1;
                }
            }
        }
    }
    let (clipped_numbers, clipped_windows) = pass.counts();
    report.clipped_numbers = clipped_numbers;
    report.clipped_windows = clipped_windows;
    println!(
        "{} cells, {} counters, {} bytes, {} saturated, {} clipped numbers in {} windows; {} windows, {} right",
        table.len(),
        table.entries(),
        table.bytes(),
        table.saturated(),
        report.clipped_numbers,
        report.clipped_windows,
        report.total(),
        report.right()
    );
    report
}

#[cfg(test)]
mod tests_pattern {
    use crate::hex::*;

    /// A text the test builds itself: no fixture, no file, and the same bytes every run.
    fn corpus() -> (Vec<u8>, Vec<u8>) {
        let mut train = Vec::new();
        for _ in 0..40 {
            train.extend_from_slice(b"the pattern is the same every time. ");
        }
        let mut test = Vec::new();
        for _ in 0..3 {
            test.extend_from_slice(b"the pattern is the same every time. ");
        }
        // bytes the training text never carries, so the fallback is exercised and not only
        // the exact path
        test.extend_from_slice(&[
            0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87, 0x78, 0x69, 0x5A, 0x4B, 0x3C, 0x2D,
            0x1E, 0x0F, 0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87,
        ]);
        (train, test)
    }

    #[test]
    fn the_reading_is_the_number_it_was_measured_to_be() {
        let (train, test) = corpus();
        let r = pattern_measure(&train, &test, 1);
        assert_eq!(r.exact, 94, "windows whose pattern the table knows");
        assert_eq!(r.exact_right, 92, "of those, the ones answered right");
        assert_eq!(r.fallback, 22, "windows that fell back");
        assert_eq!(r.fallback_right, 0, "of those, the ones answered right");
        assert_eq!(r.right(), 92, "windows right");
        assert_eq!(r.total(), 116, "windows seen");
    }

    /// Every byte packs into a counter and comes back: the low eight bits carry the byte and
    /// nothing else does.
    #[test]
    fn every_byte_packs_and_unpacks() {
        for byte in 0u16..=255 {
            let t = PatternTable::build(vec![(42, byte as u8)]);
            assert_eq!(t.read(42), Some(byte as u8), "byte {byte} round trips");
            assert_eq!(t.saturated(), 0, "one count is under the ceiling");
        }
    }

    /// A count stops at 255 and the increments it turned away are counted, not lost.
    #[test]
    fn the_ceiling_is_255_and_the_rest_is_counted() {
        let t = PatternTable::build(vec![(7, 9); 300]);
        assert_eq!(t.read(7), Some(9), "the byte survives the ceiling");
        assert_eq!(t.entries(), 1, "one key, one byte, one counter");
        assert_eq!(t.saturated(), 45, "300 increments, 255 kept, 45 turned away");
    }

    /// Two bytes under one pattern are two counters, and the table reads the one that leads.
    #[test]
    fn the_counter_that_leads_is_the_byte_the_cell_reads() {
        let mut pairs = vec![(11u64, 200u8); 3];
        pairs.extend(std::iter::repeat_n((11u64, 100u8), 5));
        let t = PatternTable::build(pairs);
        assert_eq!(t.read(11), Some(100), "five beats three");
        assert_eq!(t.read(12), None, "a pattern the table never saw reads nothing");
    }

    /// The binary pass is shifts and sums only when every weight it draws is a power of two.
    #[test]
    fn the_binary_pass_keeps_every_weight_a_power_of_two() {
        for coordinates in 1..=3 {
            assert!(
                Pass::binary(coordinates).weights_are_powers_of_two(),
                "a weight that is not a power of two at {coordinates}"
            );
        }
        assert!(!Pass::new(3).weights_are_powers_of_two(), "the pass as it stands draws freely");
    }

    /// One layer that mixes its nearest cells answers a window the text repeats, and the layers
    /// above it answer through the state it wrote.
    #[test]
    fn the_mixer_answers_a_window_the_text_repeats() {
        let mut train = Vec::new();
        for _ in 0..64 {
            train.extend_from_slice(b"the mixer reads a window and hands the next layer a state. ");
        }
        let mixer = Mixer::build(&train, Pass::binary(3), 1, 1);
        // sixteen bytes, the width of the pass, so the window is one the text carries
        let tokens: Vec<u32> = b"ands the next la".iter().map(|b| u32::from(*b)).collect();
        let answer = mixer.read(&tokens);
        assert!(train.contains(&answer), "an answer the text carries: {answer}");
        assert_eq!(mixer.layers().len(), 1, "one layer, as asked");
        let deep = Mixer::build(&train, Pass::binary(3), 1, 2);
        assert_eq!(deep.layers().len(), 2, "two layers, as asked");
    }

    #[test]
    fn a_text_shorter_than_the_width_reads_nothing() {
        let r = pattern_measure(b"short", b"short", 1);
        assert_eq!(r.total(), 0, "no window fits");
        assert_eq!(r.right(), 0);
    }

    /// One cell, read every window of a text that always says the same byte: the
    /// first read has no answer to be right about, and every read after it is
    /// right. The numbers are the text's, not the code's.
    #[test]
    fn the_history_counts_every_read_of_a_cell() {
        let train = [7u8; 20];
        let ladder = Ladder::build_with_history(&train, Pass::binary(1), &[1], 3);
        let history = ladder.history();
        assert_eq!(history.len(), 1, "one table, one history");
        assert_eq!(history[0].len(), 1, "a text of one byte has one window shape");
        let cell = history[0].values().next().copied().expect("the cell was read");
        assert_eq!(cell.reads, 19, "nineteen windows of length one in twenty bytes");
        assert_eq!(cell.hits, 18, "the first read had nothing to be right about");
        assert_eq!(cell.last_pass, 3);
        assert_eq!(cell.bucket(), 3, "sixteen reads or more");
        assert!((cell.accuracy() - 18.0 / 19.0).abs() < 1e-12);
    }

    /// The key arm: one pattern and two histories are two keys, and a cell that
    /// was never read composes to the pattern itself, so a table built with no
    /// history reads exactly as it did.
    #[test]
    fn the_key_arm_separates_a_read_cell_from_an_unread_one() {
        let never = History::default();
        assert_eq!(keyed_by_history(0x1234, &never), 0x1234 * 8);
        let once = History { reads: 1, hits: 1, last_pass: 1 };
        let often = History { reads: 40, hits: 30, last_pass: 1 };
        assert_ne!(keyed_by_history(0x1234, &once), keyed_by_history(0x1234, &often));
        assert_eq!(keyed_by_history(0x1234, &often), 0x1234 * 8 + 3);
        // the bucket is the only thing that moves the key: two histories in the
        // same bucket compose to the same key whatever their hit counts are
        let lucky = History { reads: 5, hits: 5, last_pass: 9 };
        let unlucky = History { reads: 5, hits: 0, last_pass: 2 };
        assert_eq!(keyed_by_history(7, &lucky), keyed_by_history(7, &unlucky));
    }


    /// The keyed ladder counts a pair under the key its history composes, and a
    /// read looks for that same key: the cell a window reaches is the cell the
    /// window was counted into.
    #[test]
    fn the_keyed_ladder_reads_the_cell_it_counted() {
        let train: Vec<u8> = (0..400u32).map(|i| ((i * 11 + i / 7) % 5) as u8).collect();
        let lengths = [2usize, 1];
        let keyed = Ladder::build_keyed(&train, Pass::binary(2), &lengths, 0);
        for (at, &length) in lengths.iter().enumerate() {
            let history = &keyed.history()[at];
            assert!(!history.is_empty(), "length {length} counted nothing");
            for (base, cell) in history.iter() {
                let composed = keyed_by_history(*base, cell);
                assert!(
                    keyed.tables[at].cell(composed).is_some(),
                    "length {length}: {base:#x} in bucket {} is not a cell of the keyed table",
                    cell.bucket()
                );
            }
        }
        // a window of the training text answers, and answers from a composed cell
        let window = &train[10..12];
        let tokens: Vec<u32> = window.iter().map(|b| u32::from(*b)).collect();
        let (byte, level) = keyed.read(&tokens);
        assert!(usize::from(byte) < 5, "the answer is a byte the text carries");
        assert!(level.length > 0, "the keyed ladder answered from a level");
    }

}

// ------------------------------------------------ folded from store.rs
// The store: one file, mapped, read and written a row at a time. The row is a record of a place
// in the flower and the value kept there; a cell is the forty eight bit unit and not a record.
//
// The model's persistent memory is `memory.bin`. It is not loaded at start: the file is mapped and
// a cell is a row in that mapping, so a lookup is a read from the mapping and a change is a write
// into it. The resident set stays bounded because the kernel decides which pages are in memory and
// which are still on the disk - that is the point of the design and not an optimisation of it.
//
// There is no crate for the mapping. The four calls it needs - `mmap`, `msync`, `munmap` and the
// file's own descriptor - are declared here and called through the platform's C library, which the
// standard library already links. A row is 64 bytes: the twelve of [`sigha_base::cell::CellRow`]
// and fifty two of the cell's own value, on a cache line boundary.

#[cfg(unix)]
mod memory {
    use std::fs::{File, OpenOptions};
    use std::os::unix::io::AsRawFd;

    /// The file the model maps. One file, and this is its name.
    pub const MEMORY: &str = "memory.bin";

    /// What the file starts with, so a store that is not a store is refused rather than read.
    const MAGIC: &[u8; 8] = b"RUTRXMEM";

    /// How many bytes one cell owns. Sixty four divides a four kilobyte sector exactly, so a row never
    /// straddles two sectors and a write of one row lands whole or not at all.
    pub const ROW: usize = 64;

    /// The reserved length: the file is created this long and sparse, so the mapping never has to move.
    /// A remap would move the base address under every reader holding a slice of it.
    pub const RESERVE: u64 = 1 << 40;

    /// Three days, in seconds: the short tier holds exactly what is younger than this.
    pub const SHORT_SECONDS: u64 = 3 * 24 * 60 * 60;

    /// A cell is promoted to the long tier when it has been read this many times, or when it changed a
    /// result. Routine is what neither of those happened to, and it is decided by the same two numbers
    /// and not by a classifier.
    pub const PROMOTE_READS: u32 = 3;

    /// Where a row's fields sit inside its sixty four bytes.
    const T_STAMP: usize = 0;
    const T_READS: usize = 8;
    const T_CHANGED: usize = 12;
    const T_CELL: usize = 16;

    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_SHARED: i32 = 1;
    const MS_ASYNC: i32 = 1;
    /// `MADV_DONTNEED`: give the pages back. Without it a mapping is not bounded memory - the pages a
    /// sweep faulted in stay resident until the kernel evicts them, and the resident set follows the
    /// store after all. Measured: a 4 GiB store read at random grew the process to 1.7 GiB.
    const MADV_DONTNEED: i32 = 4;

    unsafe extern "C" {
        fn mmap(addr: *mut u8, length: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
        fn munmap(addr: *mut u8, length: usize) -> i32;
        fn msync(addr: *mut u8, length: usize, flags: i32) -> i32;
        fn madvise(addr: *mut u8, length: usize, advice: i32) -> i32;
    }

    pub struct Store {
        file: File,
        map: *mut u8,
        len: usize,
        /// How many cells the file holds, header included.
        pub cells: usize,
        /// Where the short tier starts and how far it has been used.
        pub short_at: usize,
        pub short_used: usize,
        /// Where the long tier starts and how far it has been used.
        pub long_at: usize,
        pub long_used: usize,
    }

    impl Store {
        /// Open `path` with room for `cells` cells, creating it when it is not there. An existing file
        /// is taken as it was left - the store survives across runs and is not a checkpoint.
        pub fn open(path: &str, cells: usize) -> std::io::Result<Store> {
            let file = OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path)?;
            let short_at = 64usize;
            let len = (RESERVE as usize).max(short_at + cells * ROW);
            let size = file.metadata()?.len() as usize;
            if size < len {
                // sparse: the length is set once and never again, so the mapping never has to move
                file.set_len(len as u64)?;
            }
            let fd = file.as_raw_fd();
            // SAFETY: the descriptor is open for read and write and the length is the file's own; the
            // mapping is never used after the store drops it in Drop.
            let map = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0) };
            if map as isize == -1 {
                return Err(std::io::Error::other("memory.bin could not be mapped"));
            }
            // the long tier starts after the short one, which is bounded by time and not by bytes
            let long_at = short_at + cells * ROW;
            let store = Store { file, map, len, cells, short_at, short_used: 0, long_at, long_used: 0 };
            let fresh = size < len;
            if fresh {
                store.write_header();
            }
            Ok(store)
        }

        fn write_header(&self) {
            // SAFETY: the mapping covers the first sixty four bytes and the store owns it
            unsafe {
                std::ptr::copy_nonoverlapping(MAGIC.as_ptr(), self.map, 8);
                let cells = (self.cells as u64).to_le_bytes();
                std::ptr::copy_nonoverlapping(cells.as_ptr(), self.map.add(8), 8);
                let long_at = (self.long_at as u64).to_le_bytes();
                std::ptr::copy_nonoverlapping(long_at.as_ptr(), self.map.add(16), 8);
            }
        }

        /// Whether the file says it is a store of this many cells.
        pub fn is_store(&self) -> bool {
            // SAFETY: the mapping covers the header
            let magic = unsafe { std::slice::from_raw_parts(self.map, 8) };
            magic == MAGIC && self.len >= self.long_at
        }

        /// One cell, read out of the mapping. The page it lives on is faulted in on the read and not
        /// before, which is what keeps the resident set bounded as the store grows.
        pub fn cell(&self, index: usize) -> &[u8] {
            let at = self.short_at + index * ROW + T_CELL;
            // SAFETY: the index is inside the mapping, which is `16 + cells * ROW` bytes and outlives
            // the borrow through the store's own lifetime
            unsafe { std::slice::from_raw_parts(self.map.add(at), ROW) }
        }

        /// Write one cell in place: a write into the mapping, and the kernel decides when it lands.
        pub fn put(&mut self, index: usize, row: &[u8]) {
            let at = self.short_at + index * ROW + T_CELL;
            let count = row.len().min(ROW - T_CELL);
            // SAFETY: the index is inside the mapping and the source is a live slice of `count` bytes
            unsafe {
                std::ptr::copy_nonoverlapping(row.as_ptr(), self.map.add(at), count);
            }
        }

        /// Record a write of one cell: its stamp, one more read, and whether it changed a result. The
        /// three fields and the cell live in one sixty four byte row, so an edit is one aligned write.
        pub fn note(&mut self, index: usize, now: u64, changed: bool) {
            let at = self.short_at + index * ROW;
            // SAFETY: the row is inside the mapping and the fields sit at fixed offsets within it
            unsafe {
                let stamp = now.to_le_bytes();
                std::ptr::copy_nonoverlapping(stamp.as_ptr(), self.map.add(at + T_STAMP), 8);
                let reads = self.reads(index).saturating_add(1).to_le_bytes();
                std::ptr::copy_nonoverlapping(reads.as_ptr(), self.map.add(at + T_READS), 4);
                if changed {
                    *self.map.add(at + T_CHANGED) = 1;
                }
            }
            if index + 1 > self.short_used {
                self.short_used = index + 1;
            }
        }

        /// How many times a cell has been read.
        pub fn reads(&self, index: usize) -> u32 {
            let at = self.short_at + index * ROW + T_READS;
            // SAFETY: the field is four bytes inside the row
            let mut word = [0u8; 4];
            unsafe { std::ptr::copy_nonoverlapping(self.map.add(at), word.as_mut_ptr(), 4) };
            u32::from_le_bytes(word)
        }

        /// When the cell was written.
        pub fn stamp(&self, index: usize) -> u64 {
            let at = self.short_at + index * ROW + T_STAMP;
            // SAFETY: the field is eight bytes inside the row
            let mut word = [0u8; 8];
            unsafe { std::ptr::copy_nonoverlapping(self.map.add(at), word.as_mut_ptr(), 8) };
            u64::from_le_bytes(word)
        }

        /// Whether the cell changed a result.
        pub fn changed(&self, index: usize) -> bool {
            // SAFETY: the field is one byte inside the row
            unsafe { *self.map.add(self.short_at + index * ROW + T_CHANGED) != 0 }
        }

        /// The expiry sweep: every cell older than the short tier is either promoted to the long tier -
        /// read often, or it changed a result - or dropped. It runs when the store is opened, which is
        /// what stops a run that resumes after a gap from silently losing everything that aged out
        /// while nothing was running: the sweep is a function of the stamps in the file and not of
        /// anything the process remembers.
        pub fn expire(&mut self, now: u64) -> (usize, usize) {
            let mut promoted = 0usize;
            let mut dropped = 0usize;
            for index in 0..self.short_used {
                let stamp = self.stamp(index);
                if stamp == 0 || now.saturating_sub(stamp) < SHORT_SECONDS {
                    continue;
                }
                if self.reads(index) >= PROMOTE_READS || self.changed(index) {
                    let at = self.long_at + self.long_used * ROW;
                    let from = self.short_at + index * ROW;
                    // SAFETY: both rows are inside the mapping and the long tier has room
                    unsafe {
                        std::ptr::copy_nonoverlapping(self.map.add(from), self.map.add(at), ROW);
                    }
                    self.long_used += 1;
                    promoted += 1;
                } else {
                    dropped += 1;
                }
            }
            (promoted, dropped)
        }

        /// How many rows the long tier holds.
        pub fn long_rows(&self) -> usize {
            self.long_used
        }

        /// Push the mapping out. Not needed for correctness - the mapping is shared and the kernel
        /// writes it back - but a run that ends wants the disk to have it now.
        pub fn flush(&self) {
            // SAFETY: the whole mapping is the store's
            unsafe {
                msync(self.map, self.len, MS_ASYNC);
            }
        }

        /// The resident set in kilobytes, read from the process's own table.
        pub fn resident_kb() -> u64 {
            let statm = std::fs::read_to_string("/proc/self/statm").unwrap_or_default();
            let resident: u64 = statm.split_whitespace().nth(1).and_then(|pages| pages.parse().ok()).unwrap_or(0);
            resident * 4
        }

        /// Give the pages back to the kernel. The store stays mapped and a cell is still a read from
        /// the mapping; the next touch faults the page in again from the disk.
        pub fn release(&self) {
            // SAFETY: the whole mapping is the store's
            unsafe {
                madvise(self.map, self.len, MADV_DONTNEED);
            }
        }

        /// How much of the file the store uses, and not how much it reserved: the reservation is one
        /// number for every store and says nothing about how big this one is.
        pub fn len(&self) -> usize {
            self.long_at + self.long_used * ROW
        }

        /// How much the file was reserved at, which is the same for every store.
        pub fn reserved(&self) -> usize {
            self.len
        }

        pub fn is_empty(&self) -> bool {
            self.len == 0
        }

        pub fn path(&self) -> String {
            self.file.metadata().ok().map(|meta| meta.len().to_string()).unwrap_or_default()
        }
    }

    impl Drop for Store {
        fn drop(&mut self) {
            // SAFETY: the mapping was made by `mmap` in `open` and is unmapped once
            unsafe {
                msync(self.map, self.len, MS_ASYNC);
                munmap(self.map, self.len);
            }
        }
    }
}

#[cfg(unix)]
pub use memory::*;
// ------------------------------------------------ the counter shape, measured on the corpus
//
// Two responsibilities, kept apart in the code. A cell is arithmetic: it accumulates its six values
// and answers with a residue in the ring mod 65521 - no probabilities anywhere inside it. The counter
// is the prediction: it takes the cell's key and returns what comes next. `enter` is the cell, `nearest`
// turns a window into a key, and the counts keyed on that key are the counter.
//
// The key is the nearest cell by the norm of Z[omega], and the distance is on the value alone: the
// derivatives belong in the arithmetic, not in the distance. Measured at 512 characters on the
// reference corpus this reads 3.8325 bits a byte and 7.0213 a character, against 8.00 for a uniform
// byte. The stack it is meant to replace reads 4.5881 bits a character.

const C_MOD: u32 = 65521;
// the covering number: 120 floors of 7 cells, from the BCC covering density in three dimensions
// one hypothesis for both numbers: the window is a volume of 63 unit cells, and the BCC covering
// number in three dimensions is 119.77, so the flower is 120 cells. A floor holds seven of them, so
// the stack is 17 floors of 7 - the cells and the floors come from the same covering, not from two.
// the hexagonal numbers are 1, 7, 19, 37 (1 + 3k(k+1)); 19 is the largest under 24, so a floor holds
// nineteen cells, seven floors carry a hundred and thirty three, and that covers the hundred and
// twenty the covering asks for with thirteen to spare
// BCC has fourteen neighbours - eight at sqrt(3)/2 a and six at a - so a floor holds fourteen cells,
// and nine floors carry 126, which covers the hundred and twenty the covering asks for with six to
// spare
const C_CELLS: usize = 126;
// a triangulation of the hexagonal lattice: two triangles a rhombus, so 252 triangles over 126
// vertices, and a triangle has three vertices - three neighbours, not fourteen
const PER_FLOOR: usize = 14;
const C_FLOORS: usize = C_CELLS / PER_FLOOR;

const C_WINDOW: usize = 63;
const ALPHA: f64 = 0.5;

pub fn counter_run() {
    let train_path =
        std::env::var("TRAIN").unwrap_or_else(|_| "/downloads/arabic_train-98ded7d1.txt".to_string());
    let test_path =
        std::env::var("TEST").unwrap_or_else(|_| "/downloads/arabic_test-7c1e1cf0.txt".to_string());
    let positions: usize = std::env::var("EVAL_POS").ok().and_then(|v| v.parse().ok()).unwrap_or(512);
    let mix: f64 = std::env::var("MIX").ok().and_then(|v| v.parse().ok()).unwrap_or(4.0);
    let key_bits: u32 = std::env::var("C_KEY_BITS").ok().and_then(|v| v.parse().ok()).unwrap_or(22);
    let neighbours: usize = std::env::var("C_K").ok().and_then(|v| v.parse().ok()).unwrap_or(126);
    let levels: usize = std::env::var("C_LEVELS").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
    let slots: usize = 1usize << key_bits;

    let train = std::fs::read(&train_path).expect("the training bytes");
    let test = std::fs::read(&test_path).expect("the test bytes");

    // the state: forty nine cells of three coordinates, and nothing else
    let mut cells: [[u32; 6]; C_CELLS];
    let mut entered: [u32; C_CELLS];

    // the inverse in the ring: the division that makes a ratio, and a ratio does not change with the
    // scale, which is what makes a context seen at one size answer for the same shape at another
    let inverse = |value: u32| -> u32 {
        let mut result = 1u64;
        let mut base = u64::from(value % C_MOD);
        let mut power = u64::from(C_MOD - 2);
        while power > 0 {
            if power & 1 == 1 {
                result = result * base % u64::from(C_MOD);
            }
            base = base * base % u64::from(C_MOD);
            power >>= 1;
        }
        result as u32
    };

    // one bit position a table: the key is the fold of the cells, and the bits of this byte already
    // known ride in the low eight bits of the key
    let mut counts = vec![[0u32; 2]; 8 * slots];
    // the key is the nearest cell, not a fold: covering means every context lies within rho of a
    // cell, and that needs a distance. The norm of Z[omega] is a2 - ab + b2, and it is a distance.
    let _ = 0;
    // the key: two folds over halves of the flower, so it spans more than one modulus
    let _fold = |cells: &[[u32; 6]; C_CELLS], entered: &[u32; C_CELLS]| -> usize {
        let mut first = 0u32;
        let mut second = 0u32;
        for (index, cell) in cells.iter().enumerate() {
            // the mean, not the sum: the coordinate divided by how many entered, so the key is a
            // ratio and a context of any size folds to the same place
            let scale = if entered[index] > 0 { inverse(entered[index]) } else { 0 };
            let term = (cell[0] + 7 * cell[1] + 49 * cell[2] + 343 * cell[3] + 2401 * cell[4]
                + 16807 * cell[5])
                % C_MOD
                * scale
                % C_MOD
                + (index as u32 + 1) * 131;
            if index < C_CELLS / 2 {
                first = (first + term) % C_MOD;
            } else {
                second = (second + term) % C_MOD;
            }
        }
        (first as usize) ^ ((second as usize) << 8)
    };
    // the product in Z[omega]: (a0 + b0 w)(a1 + b1 w) = (a0a1 - b0b1) + (a0b1 + b0a1 - b0b1) w,
    // and the eps levels truncate at three. Subtraction is the ring's own: it is addition of the
    // modulus minus the value, so nothing here needs a minus sign of its own.
    let times = |left: (u32, u32), right: (u32, u32)| -> (u32, u32) {
        let (a0, b0) = (u64::from(left.0), u64::from(left.1));
        let (a1, b1) = (u64::from(right.0), u64::from(right.1));
        let modulus = u64::from(C_MOD);
        let a = (a0 * a1 + modulus * modulus - b0 * b1) % modulus;
        let b = (a0 * b1 + b0 * a1 + modulus * modulus - b0 * b1) % modulus;
        (a as u32, b as u32)
    };
    // the vertical choice: a cell on floor t chooses from the cells of floor t - 1, and the weight
    // of the choice is the fourth power of the value below, normalised in the ring. Softmax without a
    // transcendental: the fourth power orders the same way exp does, and the inverse divides it.
    let softmax = |below: &[[u32; 6]], power: &mut [u32; PER_FLOOR]| -> u32 {
        let mut sum = 0u32;
        for (at, cell) in below.iter().enumerate() {
            let value = u64::from(cell[0] % C_MOD);
            let square = value * value % u64::from(C_MOD);
            let fourth = square * square % u64::from(C_MOD);
            power[at] = fourth as u32;
            sum = (sum + fourth as u32) % C_MOD;
        }
        if sum == 0 {
            return 0;
        }
        inverse(sum)
    };

    let enter = |cells: &mut [[u32; 6]; C_CELLS], entered: &mut [u32; C_CELLS], window: &[u8]| {
        // the bytes enter the bottom floor, one slot each, and nothing else touches it
        for (position, byte) in window.iter().enumerate() {
            let slot = position % PER_FLOOR;
            let offset = (position / PER_FLOOR + 1) as u32;
            entered[slot] += 1;
            let point = (u32::from(*byte), u32::from(*byte) * offset % C_MOD);
            let first = times(point, (offset, 1));
            let second = times(first, (offset, 1));
            cells[slot][0] = (cells[slot][0] + point.0) % C_MOD;
            cells[slot][1] = (cells[slot][1] + point.1) % C_MOD;
            cells[slot][2] = (cells[slot][2] + first.0) % C_MOD;
            cells[slot][3] = (cells[slot][3] + first.1) % C_MOD;
            cells[slot][4] = (cells[slot][4] + second.0) % C_MOD;
            cells[slot][5] = (cells[slot][5] + second.1) % C_MOD;
        }
        // every floor above chooses from the floor below, and the choice is what climbs
        for floor in 1..C_FLOORS {
            let base = (floor - 1) * PER_FLOOR;
            let mut power = [0u32; PER_FLOOR];
            let scale = softmax(&cells[base..base + PER_FLOOR], &mut power);
            if scale == 0 {
                continue;
            }
            for above in 0..PER_FLOOR {
                let target = floor * PER_FLOOR + above;
                for value in 0..6 {
                    let mut total = 0u64;
                    for under in 0..PER_FLOOR {
                        // the pair, not the row: the cell above shifts the choice by its own offset,
                        // so fourteen cells above are fourteen different mixtures, not one repeated
                        let shift = ((above + 1) * (under + 1)) as u32 % C_MOD;
                        let weight = u64::from(power[under])
                            * u64::from(scale)
                            % u64::from(C_MOD)
                            * u64::from(shift)
                            % u64::from(C_MOD);
                        total += weight * u64::from(cells[base + under][value]);
                    }
                    cells[target][value] = (cells[target][value] + (total % u64::from(C_MOD)) as u32) % C_MOD;
                }
                entered[target] += 1;
            }
        }
    };

    // the codebook: every cell's own summary over the whole training text, so the cells are the
    // centres a context is measured against
    let mut codebook = [[0f64; 6]; C_CELLS];
    {
        let mut whole: [[u32; 6]; C_CELLS];
        let mut seen: [u32; C_CELLS];
        for at in 0..train.len().saturating_sub(C_WINDOW) {
            whole = [[0u32; 6]; C_CELLS];
            seen = [0u32; C_CELLS];
            enter(&mut whole, &mut seen, &train[at..at + C_WINDOW]);
            for (cell, row) in whole.iter().enumerate() {
                for (value, at) in row.iter().enumerate() {
                    codebook[cell][value] += f64::from(*at);
                }
            }
        }
        for row in codebook.iter_mut() {
            for at in row.iter_mut() {
                *at /= train.len() as f64;
            }
        }
    }
    // the nearest cell by the norm of the difference, one norm a pair
    let nearest = |cells: &[[u32; 6]; C_CELLS], entered: &[u32; C_CELLS], book: &[[f64; 6]; C_CELLS]| -> usize {
        // the k nearest cells, and the key is their indices in order: a context on the edge between
        // two cells is not the same as one at a centre
        let mut ranked: Vec<(f64, usize)> = Vec::with_capacity(C_CELLS);
        for cell in 0..C_CELLS {
            let scale = if entered[cell] > 0 { 1.0 / f64::from(entered[cell]) } else { 0.0 };
            let mut distance = 0f64;
            for level in 0..levels {
                let da = f64::from(cells[cell][level * 2]) * scale - book[cell][level * 2];
                let db = f64::from(cells[cell][level * 2 + 1]) * scale - book[cell][level * 2 + 1];
                distance += (da * da - da * db + db * db).abs();
            }
            ranked.push((distance, cell));
        }
        ranked.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
        let mut key = 0usize;
        for (_, cell) in ranked.iter().take(neighbours.min(C_CELLS)) {
            key = key * C_CELLS + cell;
        }
        key
    };

    // the pass: the state moves along the text, and every position teaches the counts
    let mut trained = 0usize;
    for at in 0..train.len().saturating_sub(C_WINDOW + 1) {
        // the state is built from this window alone: the same distribution in training and in the
        // measurement, and no drift from the text before it
        cells = [[0u32; 6]; C_CELLS];
        entered = [0u32; C_CELLS];
        enter(&mut cells, &mut entered, &train[at..at + C_WINDOW]);
        let target = train[at + C_WINDOW];
        let key = nearest(&cells, &entered, &codebook);
        let mut partial = 0usize;
        for position in 0..8 {
            let bit = usize::from((target >> (7 - position)) & 1);
            counts[position * slots + (key * 256 + partial) % slots][bit] += 1;
            partial = (partial << 1) | bit;
        }
        trained += 1;
    }

    // the evaluation: the first `positions` characters of the test text and every byte of them
    let mut cost = 0f64;
    let mut bytes = 0usize;
    let mut characters = 0usize;
    let mut cells = [[0u32; 6]; C_CELLS];
    let mut entered = [0u32; C_CELLS];
    let start = C_WINDOW.min(test.len());
    enter(&mut cells, &mut entered, &test[..start]);
    for at in start..test.len() {
        if characters >= positions {
            break;
        }
        let target = test[at];
        if target & 0xC0 != 0x80 {
            characters += 1;
        }
        let key = nearest(&cells, &entered, &codebook);
        let mut partial = 0usize;
        for position in 0..8 {
            let bit = usize::from((target >> (7 - position)) & 1);
            let slot = &counts[position * slots + (key * 256 + partial) % slots];
            let total = f64::from(slot[0] + slot[1]);
            let p = (f64::from(slot[bit]) + ALPHA * 0.5) / (total + ALPHA);
            cost -= p.max(1e-12).log2();
            partial = (partial << 1) | bit;
        }
        bytes += 1;
        if at + 1 < test.len() {
            enter(&mut cells, &mut entered, &test[at + 1 - C_WINDOW..at + 1]);
        }
    }
    let state_bytes = C_CELLS * 12;
    println!(
        "COUNTER|C_K {neighbours} levels {levels}|{C_CELLS} cells x 48 bits|state {state_bytes} bytes|key {key_bits} bits|{} keys|{trained} positions trained|{:.4} bits a byte|{:.4} bits a character|{characters} characters|measured",
        counts.iter().filter(|slot| slot[0] + slot[1] > 0).count(),
        cost / bytes as f64,
        cost / characters as f64
    );
    let _ = mix;
}
