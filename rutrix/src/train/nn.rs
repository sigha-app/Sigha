//! MLP on top of the autograd tape, plus function-preserving widening
//! (Net2WiderNet-style neuron splitting).

use crate::gemm;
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
