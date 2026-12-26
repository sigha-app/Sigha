//! The hex stack: four floors of seven hexagonal cells, one column straight through them.
//!
//! The shape is the user's, not the arithmetic's: four floors, each a hex flower of seven cells -
//! one in the centre and six around it - and cell `i` in floor `k` sits directly above cell `i` in
//! floor `k-1`. No offset, no rotation, no coarsening. Inside a floor a cell is next to its six
//! neighbours, which in a flower of seven means every cell is next to every other cell, so the
//! softmax a cell takes over the floor beneath it is over all seven of them.
//!
//! It is here, beside `model.rs` and not inside it: this is a different topology and it has to be
//! measured against the same corpus, the same window and the same step budget before anything is
//! decided about it.

use sigha_base::cell::{plan, CellRow, Segment};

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
/// Seven cells a floor: one centre and six around it.
pub const CELLS: usize = 7;
/// The symbols one window holds: one a cell, the newest in the centre.
pub const WINDOW: usize = CELLS;
/// How many floors a stack has by default: forty nine, the shape the user asked for - seven cells a
/// floor, forty nine floors - with the block count on top of that a separate number. Every floor
/// carries its own three projection matrices; they are not shared, so depth costs the square of the
/// width per floor and not only the cell parameters.
pub const FLOORS: usize = 49;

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
    /// One learned temperature a floor: it divides the scores before the softmax, which is what
    /// lets a floor pick a cell instead of averaging the seven.
    pub temp: usize,
    pub total: usize,
}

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
        let temp = bias + learned * 3;
        let total = temp + learned;
        Layout { embed, head, cell, wq, wk, wv, bias, temp, total }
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
    /// Whether the forward pass also records what its scores looked like before the softmax.
    pub collect: bool,
    pub stats: Vec<ScoreStat>,
    /// Whether a cell adds the cell beneath it. Off, the softmax is the only route to the loss.
    pub residual: bool,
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
    pub fn new(seed: u64, d: usize, v: usize, floors: usize) -> Hex {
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
        for value in p[layout.temp..layout.total].iter_mut() {
            *value = 1.0;
        }
        // the two tables the score is made of - and only those two: wv sits between wk and the bias
        // and scaling it too would multiply every floor's output by seventy, which over forty nine
        // floors is an overflow and not a wider score
        for value in p[layout.wq..layout.wv].iter_mut() {
            let draw = next();
            *value = draw / 0.04 * SCORE_INIT;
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
        let learned = floors - 1;
        Hex { d, floors, v, layout, rows, edges, segments, g: vec![0f32; total], m: vec![0f32; total], s: vec![0f32; total], p, steps: 0, collect: false, stats: vec![ScoreStat::default(); learned], residual: true }
    }

    /// The symbols as the bottom floor: the newest in the centre, the six before it around it.
    fn floor_zero(&self, symbols: &[u8]) -> Vec<f32> {
        let d = self.d;
        let mut a = vec![0f32; CELLS * d];
        for cell in 0..CELLS {
            let symbol = usize::from(symbols[cell]);
            a[cell * d..cell * d + d].copy_from_slice(&self.p[self.layout.embed + symbol * d..][..d]);
        }
        a
    }

    /// One window through the stack: the loss of the symbol after it, in bits, and the mean entropy
    /// of the softmax each cell takes over the floor beneath it, in bits.
    pub fn loss_and_grad(&mut self, symbols: &[u8], target: u8) -> (f64, Vec<f64>) {
        let d = self.d;
        let v = self.v;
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
            let temperature = self.p[self.layout.temp + k].max(1e-2);
            let mut keys = vec![0f32; CELLS * d];
            let mut values = vec![0f32; CELLS * d];
            for j in 0..CELLS {
                for out in 0..d {
                    let mut sum = 0f32;
                    for (inp, value) in below[j * d..j * d + d].iter().enumerate() {
                        sum += self.p[wk + out * d + inp] * value;
                    }
                    keys[j * d + out] = sum;
                    let mut sum = 0f32;
                    for (inp, value) in below[j * d..j * d + d].iter().enumerate() {
                        sum += self.p[wv + out * d + inp] * value;
                    }
                    values[j * d + out] = sum;
                }
            }
            let mut queries = vec![0f32; CELLS * d];
            for i in 0..CELLS {
                for out in 0..d {
                    let mut sum = 0f32;
                    for (inp, value) in below[i * d..i * d + d].iter().enumerate() {
                        sum += self.p[wq + out * d + inp] * value;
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
                    scores[slot] = dot / root / temperature + self.p[bias + apart];
                }
                if self.collect {
                    let mut lo = f32::INFINITY;
                    let mut hi = f32::NEG_INFINITY;
                    let mut sum = 0f32;
                    for slot in 0..stencil.len() {
                        let value = scores[slot];
                        lo = lo.min(value);
                        hi = hi.max(value);
                        sum += value;
                    }
                    let stat = &mut self.stats[k];
                    stat.min += f64::from(lo);
                    stat.max += f64::from(hi);
                    stat.mean += f64::from(sum / stencil.len() as f32);
                    stat.spread += f64::from(hi - lo);
                    stat.count += 1.0;
                }
                let top = scores.iter().fold(f32::NEG_INFINITY, |a, b| a.max(*b));
                let mut total = 0f32;
                for score in scores.iter_mut() {
                    *score = (*score - top).exp();
                    total += *score;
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
        // the readout: the centre cell of the top floor, the column that ran straight through
        let top = &trace.a[self.floors - 1];
        let mut logits = vec![0f32; v];
        for symbol in 0..v {
            let mut sum = 0f32;
            for lane in 0..d {
                sum += self.p[self.layout.head + lane * v + symbol] * top[lane];
            }
            logits[symbol] = sum;
        }
        let peak = logits.iter().fold(f32::NEG_INFINITY, |a, b| a.max(*b));
        let mut total = 0f32;
        for logit in logits.iter_mut() {
            *logit = (*logit - peak).exp();
            total += *logit;
        }
        for logit in logits.iter_mut() {
            *logit /= total;
        }
        let loss = -f64::from(logits[usize::from(target)].max(1e-12)).log2();
        // the backward pass, in the same order the forward went
        let mut d_logits = logits.clone();
        d_logits[usize::from(target)] -= 1.0;
        let scale = 1.0 / std::f64::consts::LN_2;
        for value in d_logits.iter_mut() {
            *value = (f64::from(*value) * scale) as f32;
        }
        let mut d_top = vec![0f32; d];
        for symbol in 0..v {
            let grad = d_logits[symbol];
            for lane in 0..d {
                self.g[self.layout.head + lane * v + symbol] += grad * top[lane];
                d_top[lane] += self.p[self.layout.head + lane * v + symbol] * grad;
            }
        }
        let mut d_a = vec![vec![0f32; CELLS * d]; self.floors];
        d_a[self.floors - 1][..d].copy_from_slice(&d_top);
        for k in (0..learned).rev() {
            let wq = self.layout.wq + k * d * d;
            let wk = self.layout.wk + k * d * d;
            let wv = self.layout.wv + k * d * d;
            let bias = self.layout.bias + k * 3;
            let temperature = self.p[self.layout.temp + k].max(1e-2);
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
                    let mut dot = 0f32;
                    for lane in 0..d {
                        dot += queries[i * d + lane] * keys[j * d + lane];
                    }
                    // the temperature sits under the score, so its gradient is minus the score
                    // over itself: d(score)/d(temp) = -(dot/root)/temp^2
                    if self.p[self.layout.temp + k] > 1e-2 {
                        self.g[self.layout.temp + k] += d_score * (-dot / root / (temperature * temperature));
                    }
                    for lane in 0..d {
                        d_queries[i * d + lane] += d_score * keys[j * d + lane] / root / temperature;
                        d_keys[j * d + lane] += d_score * queries[i * d + lane] / root / temperature;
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
        // the bottom floor's gradient lands on the embedding of the symbol each cell holds
        for cell in 0..CELLS {
            let symbol = usize::from(symbols[cell]);
            for lane in 0..d {
                self.g[self.layout.embed + symbol * d + lane] += d_a[0][cell * d + lane];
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
            "floors {}|embed {}|head {}|cell {}|wq {}|wk {}|wv {}|bias {}|temp {}|total {}",
            self.floors,
            v * d,
            d * v,
            learned * CELLS * d,
            learned * d * d,
            learned * d * d,
            learned * d * d,
            learned * 3,
            learned,
            self.p.len()
        )
    }
}
