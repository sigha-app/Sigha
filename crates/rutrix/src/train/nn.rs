//! MLP on top of the autograd tape, plus function-preserving widening
//! (Net2WiderNet-style neuron splitting).

use crate::gemm;

/// One row of attention statistics, collected only when `ATTN_CAPTURE` is set:
/// `(max score - median score in nats, largest weight / the row's total weight)`.
pub fn attn_rows() -> &'static std::sync::Mutex<Vec<(f64, f64)>> {
    static ROWS: std::sync::OnceLock<std::sync::Mutex<Vec<(f64, f64)>>> =
        std::sync::OnceLock::new();
    ROWS.get_or_init(|| std::sync::Mutex::new(Vec::new()))
}
use crate::train::graph::{Tape, V};
use crate::train::rng::Rng;

#[derive(Clone)]
pub struct Linear {
    pub fan_in: usize,
    pub fan_out: usize,
    pub w: Vec<f32>, // fan_in x fan_out, row-major
    pub b: Vec<f32>, // fan_out
    // Adam state
    pub mw: Vec<f32>,
    pub vw: Vec<f32>,
    pub mb: Vec<f32>,
    pub vb: Vec<f32>,
}

impl Linear {
    pub fn new(rng: &mut Rng, fan_in: usize, fan_out: usize) -> Self {
        let std = (2.0 / fan_in as f32).sqrt(); // He init
        let w = (0..fan_in * fan_out).map(|_| rng.normal() * std).collect();
        let b = vec![0.0; fan_out];
        Linear {
            fan_in,
            fan_out,
            mw: vec![0.0; fan_in * fan_out],
            vw: vec![0.0; fan_in * fan_out],
            mb: vec![0.0; fan_out],
            vb: vec![0.0; fan_out],
            w,
            b,
        }
    }

    /// Zero the Adam moments (a spawned child starts with a cold optimizer).
    pub fn reset_optimizer_state(&mut self) {
        self.reset_state();
    }

    fn reset_state(&mut self) {
        self.mw = vec![0.0; self.fan_in * self.fan_out];
        self.vw = vec![0.0; self.fan_in * self.fan_out];
        self.mb = vec![0.0; self.fan_out];
        self.vb = vec![0.0; self.fan_out];
    }

    /// Double this layer's output width by splitting every neuron j into two
    /// copies whose outgoing weights are c_j * w and (1 - c_j) * w with
    /// c_j ~ U(0.4, 0.6). With `noise == 0.0` the map from inputs to next-layer
    /// pre-activations is preserved exactly (up to float reassociation); a
    /// small `noise` adds N(0, noise/sqrt(fan_in)) to one copy's incoming
    /// weights so the copies do not track each other forever. `next` must be
    /// the layer consuming this layer's output.
    pub fn widen_split(&mut self, next: &mut Linear, rng: &mut Rng, noise: f32) {
        assert_eq!(self.fan_out, next.fan_in);
        let h = self.fan_out;
        let sig = noise / (self.fan_in as f32).sqrt();
        // this layer: fan_in x h -> fan_in x 2h (interleaved copies)
        let mut w = vec![0.0; self.fan_in * 2 * h];
        for i in 0..self.fan_in {
            for j in 0..h {
                let v = self.w[i * h + j];
                w[i * 2 * h + 2 * j] = v;
                w[i * 2 * h + 2 * j + 1] = v + sig * rng.normal();
            }
        }
        let mut b = vec![0.0; 2 * h];
        for j in 0..h {
            b[2 * j] = self.b[j];
            b[2 * j + 1] = self.b[j];
        }
        // next layer: h x out -> 2h x out with the split factor
        let out = next.fan_out;
        let mut nw = vec![0.0; 2 * h * out];
        for j in 0..h {
            let c = rng.uniform(0.4, 0.6);
            for o in 0..out {
                nw[2 * j * out + o] = c * next.w[j * out + o];
                nw[(2 * j + 1) * out + o] = (1.0 - c) * next.w[j * out + o];
            }
        }
        self.w = w;
        self.b = b;
        self.fan_out = 2 * h;
        next.w = nw;
        next.fan_in = 2 * h;
        // Adam moments for the resized tensors start cold (standard practice).
        self.reset_state();
        next.reset_state();
    }
}

#[derive(Clone)]
pub struct Mlp {
    pub layers: Vec<Linear>,
}

impl Mlp {
    /// dims = [in, hidden..., out]; ReLU between layers, linear logits out.
    pub fn new(rng: &mut Rng, dims: &[usize]) -> Self {
        assert!(dims.len() >= 2);
        let layers = dims
            .windows(2)
            .map(|d| Linear::new(rng, d[0], d[1]))
            .collect();
        Mlp { layers }
    }

    pub fn n_params(&self) -> usize {
        self.layers
            .iter()
            .map(|l| l.fan_in * l.fan_out + l.fan_out)
            .sum()
    }

    /// Register parameters as tape leaves and build the forward graph.
    /// Returns logits; `param_nodes` gets one (w, b) pair per layer, in order.
    pub fn forward(&self, t: &mut Tape, x: V, param_nodes: &mut Vec<(V, V)>) -> V {
        let mut h = x;
        for (i, l) in self.layers.iter().enumerate() {
            let wv = t.leaf(l.w.clone(), l.fan_in, l.fan_out);
            let bv = t.leaf(l.b.clone(), 1, l.fan_out);
            param_nodes.push((wv, bv));
            let z = t.matmul(h, wv);
            h = t.add_bias(z, bv);
            if i + 1 < self.layers.len() {
                h = t.relu(h);
            }
        }
        h
    }

    /// Forward without a tape (for evaluation). x is batch x dims[0].
    pub fn forward_raw(&self, x: &[f32], batch: usize, threads: usize) -> Vec<f32> {
        let mut cur = x.to_vec();
        let mut m = batch;
        for (i, l) in self.layers.iter().enumerate() {
            let mut out = vec![0.0; m * l.fan_out];
            let mm = if gemm::avx2_available() {
                gemm::sgemm_blocked_avx2
            } else {
                gemm::sgemm_blocked_scalar
            };
            mm(&cur, &l.w, &mut out, m, l.fan_in, l.fan_out, threads);
            for r in 0..m {
                for j in 0..l.fan_out {
                    let mut v = out[r * l.fan_out + j] + l.b[j];
                    if i + 1 < self.layers.len() {
                        v = v.max(0.0);
                    }
                    out[r * l.fan_out + j] = v;
                }
            }
            cur = out;
            m = batch;
        }
        cur
    }

    /// Double the width of hidden layer `layer` (0-indexed over layers;
    /// layer+1 must exist).
    pub fn widen_hidden(&mut self, layer: usize, rng: &mut Rng, noise: f32) {
        assert!(layer + 1 < self.layers.len(), "can only widen a hidden layer");
        let (lo, hi) = self.layers.split_at_mut(layer + 1);
        lo[layer].widen_split(&mut hi[0], rng, noise);
    }

    /// Checkpoint: magic, layer count, then (fan_in, fan_out, w, b) per layer.
    pub fn save(&self, path: &str) -> std::io::Result<()> {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"RTMLP1\0\0");
        buf.extend_from_slice(&(self.layers.len() as u32).to_le_bytes());
        for l in &self.layers {
            buf.extend_from_slice(&(l.fan_in as u32).to_le_bytes());
            buf.extend_from_slice(&(l.fan_out as u32).to_le_bytes());
            for v in l.w.iter().chain(l.b.iter()) {
                buf.extend_from_slice(&v.to_le_bytes());
            }
        }
        std::fs::write(path, buf)
    }
}

/// One causal self-attention block: QKV projections, a mask, a row softmax and the
/// output projection, all on the tape.
///
/// The heads are columns of the same `d`-wide tensor: head `h` reads
/// `[h*head_dim, (h+1)*head_dim)` from Q, K and V and writes its result back into the
/// same place, which is what `slice_cols` and `concat_cols` are for.
pub struct Attention {
    pub heads: usize,
    pub d: usize,
    /// Rotary tables, `ctx * (head_dim / 2)` of each, when the block rotates instead of
    /// adding a position. `None` is the learned-positional model.
    pub rope: Option<(Vec<f32>, Vec<f32>)>,
    /// `false` leaves the scaled scores unnormalized, so the layer has no softmax and
    /// no division by a sum. Only the experiment `ATTN=raw` turns it off.
    pub normalize: bool,
    pub wq: Linear,
    pub wk: Linear,
    pub wv: Linear,
    pub wo: Linear,
}

impl Attention {
    pub fn new(rng: &mut Rng, d: usize, heads: usize) -> Self {
        assert!(heads > 0 && d % heads == 0, "d must split into heads");
        Attention {
            heads,
            d,
            rope: None,
            normalize: true,
            wq: Linear::new(rng, d, d),
            wk: Linear::new(rng, d, d),
            wv: Linear::new(rng, d, d),
            wo: Linear::new(rng, d, d),
        }
    }

    /// The same block with rotary tables for `ctx` positions, so the angle is a table
    /// and the rest of the block does not know how it was made.
    pub fn with_rope(mut self, ctx: usize, base: f32) -> Self {
        let head_dim = self.d / self.heads;
        let pairs = head_dim / 2;
        let mut sin = vec![0.0f32; ctx * pairs];
        let mut cos = vec![0.0f32; ctx * pairs];
        for pos in 0..ctx {
            for j in 0..pairs {
                let angle = pos as f32 / base.powf(2.0 * j as f32 / head_dim as f32);
                sin[pos * pairs + j] = angle.sin();
                cos[pos * pairs + j] = angle.cos();
            }
        }
        self.rope = Some((sin, cos));
        self
    }

    pub fn n_params(&self) -> usize {
        [&self.wq, &self.wk, &self.wv, &self.wo]
            .iter()
            .map(|l| l.fan_in * l.fan_out + l.fan_out)
            .sum()
    }

    /// `x` is `ctx x d`. Returns `ctx x d`, and appends one `(w, b)` per projection.
    pub fn forward(&self, t: &mut Tape, x: V, nodes: &mut Vec<(V, V)>) -> V {
        let project = |t: &mut Tape, l: &Linear, nodes: &mut Vec<(V, V)>| {
            let w = t.leaf(l.w.clone(), l.fan_in, l.fan_out);
            let b = t.leaf(l.b.clone(), 1, l.fan_out);
            nodes.push((w, b));
            let z = t.matmul(x, w);
            t.add_bias(z, b)
        };
        let q = project(t, &self.wq, nodes);
        let k = project(t, &self.wk, nodes);
        let v = project(t, &self.wv, nodes);
        let hd = self.d / self.heads;
        let scale = 1.0 / (hd as f32).sqrt();
        let mut heads: Vec<V> = Vec::with_capacity(self.heads);
        for head in 0..self.heads {
            let base = head * hd;
            let qh = t.slice_cols(q, base, hd);
            let kh = t.slice_cols(k, base, hd);
            let vh = t.slice_cols(v, base, hd);
            let scores = t.matmul_tb(qh, kh);
            let scores = t.scale(scores, scale);
            let weights = if self.normalize { t.causal_softmax(scores) } else { scores };
            if std::env::var("ATTN_CAPTURE").is_ok() {
                let sv = t.value(scores).to_vec();
                let wv = t.value(weights).to_vec();
                let r = t.shape(scores).0;
                let mut acc = attn_rows().lock().unwrap();
                for i in 0..r {
                    let mut row: Vec<f32> = sv[i * r..i * r + i + 1].to_vec();
                    row.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
                    let med = row[row.len() / 2] as f64;
                    let max = *row.last().unwrap() as f64;
                    // Scores are signed, so a ratio of them is not a sharpness; the gap in
                    // nats is, and `exp(gap)` is the factor the softmax actually applies.
                    let ratio = max - med;
                    let wrow = &wv[i * r..i * r + i + 1];
                    let total: f64 = wrow.iter().map(|v| *v as f64).sum();
                    let top = if total.abs() > 1e-12 {
                        wrow.iter().cloned().fold(f32::MIN, f32::max) as f64 / total
                    } else {
                        f64::NAN
                    };
                    acc.push((ratio, top));
                }
            }
            heads.push(t.matmul(weights, vh));
        }
        let joined = t.concat_cols(&heads);
        let w = t.leaf(self.wo.w.clone(), self.wo.fan_in, self.wo.fan_out);
        let b = t.leaf(self.wo.b.clone(), 1, self.wo.fan_out);
        nodes.push((w, b));
        let z = t.matmul(joined, w);
        t.add_bias(z, b)
    }
}

impl Attention {
    /// The same forward as [`Attention::forward`], with the leaves already made: `at`
    /// is the index of this block's first attention leaf inside `params`, and the
    /// eight it spends are `wq.w, wq.b, wk.w, wk.b, wv.w, wv.b, wo.w, wo.b`.
    pub fn forward_with(&self, t: &mut Tape, x: V, params: &[V], at: usize, nodes: &mut Vec<(V, V)>) -> V {
        let project = |t: &mut Tape, params: &[V], at: usize, nodes: &mut Vec<(V, V)>| {
            let (w, b) = (params[at], params[at + 1]);
            nodes.push((w, b));
            let z = t.matmul(x, w);
            t.add_bias(z, b)
        };
        let mut q = project(t, params, at, nodes);
        let mut k = project(t, params, at + 2, nodes);
        let v = project(t, params, at + 4, nodes);
        let hd = self.d / self.heads;
        if let Some((sin, cos)) = &self.rope {
            let pairs = hd / 2;
            let rows = t.shape(q).0;
            // The tables are `ctx` long; a window shorter than that takes the head of
            // them, which is the same positions from zero.
            let take = rows * pairs;
            let (s, c) = (sin[..take].to_vec(), cos[..take].to_vec());
            q = t.rope(q, s, c, pairs);
            let (s, c) = (sin[..take].to_vec(), cos[..take].to_vec());
            k = t.rope(k, s, c, pairs);
        }
        let scale = 1.0 / (hd as f32).sqrt();
        let mut heads: Vec<V> = Vec::with_capacity(self.heads);
        for head in 0..self.heads {
            let base = head * hd;
            let qh = t.slice_cols(q, base, hd);
            let kh = t.slice_cols(k, base, hd);
            let vh = t.slice_cols(v, base, hd);
            let scores = t.matmul_tb(qh, kh);
            let scores = t.scale(scores, scale);
            let weights = if self.normalize { t.causal_softmax(scores) } else { scores };
            if std::env::var("ATTN_CAPTURE").is_ok() {
                let sv = t.value(scores).to_vec();
                let wv = t.value(weights).to_vec();
                let r = t.shape(scores).0;
                let mut acc = attn_rows().lock().unwrap();
                for i in 0..r {
                    let mut row: Vec<f32> = sv[i * r..i * r + i + 1].to_vec();
                    row.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
                    let med = row[row.len() / 2] as f64;
                    let max = *row.last().unwrap() as f64;
                    // Scores are signed, so a ratio of them is not a sharpness; the gap in
                    // nats is, and `exp(gap)` is the factor the softmax actually applies.
                    let ratio = max - med;
                    let wrow = &wv[i * r..i * r + i + 1];
                    let total: f64 = wrow.iter().map(|v| *v as f64).sum();
                    let top = if total.abs() > 1e-12 {
                        wrow.iter().cloned().fold(f32::MIN, f32::max) as f64 / total
                    } else {
                        f64::NAN
                    };
                    acc.push((ratio, top));
                }
            }
            heads.push(t.matmul(weights, vh));
        }
        let joined = t.concat_cols(&heads);
        // The output projection sees the joined heads, not `x`, so it is written here
        // rather than through the closure above.
        let (w, b) = (params[at + 6], params[at + 7]);
        nodes.push((w, b));
        let z = t.matmul(joined, w);
        t.add_bias(z, b)
    }
}

impl Mlp {
    /// [`Mlp::forward`] with the leaves already made, starting at `params[at]`.
    pub fn forward_with(&self, t: &mut Tape, x: V, params: &[V], at: usize, nodes: &mut Vec<(V, V)>) -> V {
        let mut h = x;
        let mut cursor = at;
        for (i, _) in self.layers.iter().enumerate() {
            let (w, b) = (params[cursor], params[cursor + 1]);
            cursor += 2;
            nodes.push((w, b));
            let z = t.matmul(h, w);
            h = t.add_bias(z, b);
            if i + 1 < self.layers.len() {
                h = t.relu(h);
            }
        }
        h
    }
}

#[cfg(test)]
mod seeded_init_tests {
    use super::*;

    /// The same seed gives the same weights, and the same weights give the same forward pass on
    /// any number of threads. This is the property that lets a test measure the forward pass
    /// without a model file: a seed is the whole input, and there is nothing to download, nothing
    /// to train, and nothing that can drift between two runs of the same tree.
    #[test]
    fn the_same_seed_gives_the_same_weights_and_the_same_forward() {
        let build = || {
            let mut rng = Rng::new(7);
            Mlp::new(&mut rng, &[8, 16, 4])
        };
        let a = build();
        let b = build();
        assert_eq!(a.layers[0].w, b.layers[0].w, "the same seed has to give the same weights");
        let x: Vec<f32> = (0..8).map(|i| i as f32 * 0.25 - 0.5).collect();
        let one = a.forward_raw(&x, 1, 1);
        let four = a.forward_raw(&x, 1, 4);
        assert_eq!(one, four, "the forward pass has to be the same on 1 and on 4 threads");
        let again = b.forward_raw(&x, 1, 1);
        assert_eq!(one, again, "the same weights have to give the same forward pass");
        println!("determinism: first {one:?}");
    }
}
