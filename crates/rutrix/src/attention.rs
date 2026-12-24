//! Attention over the same context: one head, weights instead of counters.

/// The bytes the model reads and writes.
pub const VOCAB: usize = 256;

/// One head of attention over a context of bytes, and a projection to the next byte.
pub struct Attention {
    d: usize,
    embedding: Vec<f32>,
    wq: Vec<f32>,
    wk: Vec<f32>,
    wv: Vec<f32>,
    wo: Vec<f32>,
    bo: Vec<f32>,
}

/// What a forward pass keeps for the backward one.
struct Cache {
    e: Vec<Vec<f32>>,
    q: Vec<f32>,
    k: Vec<Vec<f32>>,
    v: Vec<Vec<f32>>,
    alpha: Vec<f32>,
    h: Vec<f32>,
    logits: Vec<f32>,
}

fn rand(seed: &mut u64) -> f32 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*seed >> 33) as f32 / (1u64 << 31) as f32) - 0.5
}

impl Attention {
    /// A model with `d` numbers a byte and every weight drawn small.
    pub fn new(d: usize, seed: u64) -> Self {
        let mut seed = seed;
        let scale = 0.08;
        let mut fill = |n: usize| -> Vec<f32> { (0..n).map(|_| rand(&mut seed) * scale).collect() };
        Self {
            d,
            embedding: fill(VOCAB * d),
            wq: fill(d * d),
            wk: fill(d * d),
            wv: fill(d * d),
            wo: fill(VOCAB * d),
            bo: vec![0.0; VOCAB],
        }
    }

    fn forward(&self, context: &[u8]) -> Cache {
        let d = self.d;
        let n = context.len();
        let e: Vec<Vec<f32>> = context.iter().map(|byte| self.embedding[usize::from(*byte) * d..][..d].to_vec()).collect();
        let project = |w: &[f32], x: &[f32]| -> Vec<f32> {
            (0..d).map(|row| (0..d).map(|col| w[row * d + col] * x[col]).sum()).collect()
        };
        let q = project(&self.wq, &e[n - 1]);
        let k: Vec<Vec<f32>> = e.iter().map(|x| project(&self.wk, x)).collect();
        let v: Vec<Vec<f32>> = e.iter().map(|x| project(&self.wv, x)).collect();
        let scale = (d as f32).sqrt();
        let scores: Vec<f32> = (0..n).map(|i| (0..d).map(|j| q[j] * k[i][j]).sum::<f32>() / scale).collect();
        let top = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exp: Vec<f32> = scores.iter().map(|s| (s - top).exp()).collect();
        let total: f32 = exp.iter().sum();
        let alpha: Vec<f32> = exp.iter().map(|x| x / total).collect();
        let h: Vec<f32> = (0..d).map(|j| (0..n).map(|i| alpha[i] * v[i][j]).sum()).collect();
        let logits: Vec<f32> = (0..VOCAB).map(|byte| self.bo[byte] + (0..d).map(|j| self.wo[byte * d + j] * h[j]).sum::<f32>()).collect();
        Cache { e, q, k, v, alpha, h, logits }
    }

    /// The byte the model expects after the context.
    pub fn predict(&self, context: &[u8]) -> u8 {
        let cache = self.forward(context);
        let mut best = (f32::NEG_INFINITY, 0u8);
        for (byte, value) in cache.logits.iter().enumerate() {
            if *value > best.0 {
                best = (*value, byte as u8);
            }
        }
        best.1
    }

    /// The loss of one window and the gradient of every weight.
    pub fn loss_and_grad(&self, context: &[u8], target: u8) -> (f32, Vec<f32>) {
        let d = self.d;
        let n = context.len();
        let cache = self.forward(context);
        let top = cache.logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exp: Vec<f32> = cache.logits.iter().map(|x| (x - top).exp()).collect();
        let total: f32 = exp.iter().sum();
        let prob: Vec<f32> = exp.iter().map(|x| x / total).collect();
        let loss = -(prob[usize::from(target)].max(1e-9)).ln();
        let mut dlogits = prob.clone();
        dlogits[usize::from(target)] -= 1.0;

        let mut grad = vec![0f32; self.parameters()];
        let (g_embed, rest) = grad.split_at_mut(self.embedding.len());
        let (g_wq, rest) = rest.split_at_mut(self.wq.len());
        let (g_wk, rest) = rest.split_at_mut(self.wk.len());
        let (g_wv, rest) = rest.split_at_mut(self.wv.len());
        let (g_wo, g_bo) = rest.split_at_mut(self.wo.len());

        for byte in 0..VOCAB {
            g_bo[byte] += dlogits[byte];
            for j in 0..d {
                g_wo[byte * d + j] += dlogits[byte] * cache.h[j];
            }
        }
        let mut dh = vec![0f32; d];
        for j in 0..d {
            dh[j] = (0..VOCAB).map(|byte| dlogits[byte] * self.wo[byte * d + j]).sum();
        }
        let mut dalpha = vec![0f32; n];
        for i in 0..n {
            dalpha[i] = (0..d).map(|j| dh[j] * cache.v[i][j]).sum();
        }
        let weighted: f32 = (0..n).map(|i| cache.alpha[i] * dalpha[i]).sum();
        let scale = (d as f32).sqrt();
        let mut dscores = vec![0f32; n];
        for i in 0..n {
            dscores[i] = cache.alpha[i] * (dalpha[i] - weighted) / scale;
        }
        let mut dq = vec![0f32; d];
        let mut dk = vec![vec![0f32; d]; n];
        let mut dv = vec![vec![0f32; d]; n];
        for i in 0..n {
            for j in 0..d {
                dq[j] += dscores[i] * cache.k[i][j];
                dk[i][j] = dscores[i] * cache.q[j];
                dv[i][j] = cache.alpha[i] * dh[j];
            }
        }
        let mut de = vec![vec![0f32; d]; n];
        for row in 0..d {
            for col in 0..d {
                g_wq[row * d + col] += dq[row] * cache.e[n - 1][col];
            }
        }
        for col in 0..d {
            de[n - 1][col] += (0..d).map(|row| self.wq[row * d + col] * dq[row]).sum::<f32>();
        }
        for i in 0..n {
            for row in 0..d {
                for col in 0..d {
                    g_wk[row * d + col] += dk[i][row] * cache.e[i][col];
                    g_wv[row * d + col] += dv[i][row] * cache.e[i][col];
                }
            }
            for col in 0..d {
                let back_k: f32 = (0..d).map(|row| self.wk[row * d + col] * dk[i][row]).sum();
                let back_v: f32 = (0..d).map(|row| self.wv[row * d + col] * dv[i][row]).sum();
                de[i][col] += back_k + back_v;
            }
        }
        for i in 0..n {
            let base = usize::from(context[i]) * d;
            for col in 0..d {
                g_embed[base + col] += de[i][col];
            }
        }
        (loss, grad)
    }

    /// One step of Adam on a batch of windows.
    pub fn step(&mut self, batch: &[(&[u8], u8)], lr: f32, state: &mut Adam) {
        let mut grad = vec![0f32; self.parameters()];
        let mut loss = 0f32;
        for (context, target) in batch {
            let (one, g) = self.loss_and_grad(context, *target);
            loss += one;
            for (slot, value) in grad.iter_mut().zip(g.iter()) {
                *slot += value / batch.len() as f32;
            }
        }
        let mut at = 0usize;
        for part in [&mut self.embedding, &mut self.wq, &mut self.wk, &mut self.wv, &mut self.wo, &mut self.bo] {
            for weight in part.iter_mut() {
                state.t += 1;
                let g = grad[at];
                state.m = 0.9 * state.m + 0.1 * g;
                state.v = 0.999 * state.v + 0.001 * g * g;
                let m = state.m / (1.0 - 0.9f32.powf(state.t as f32));
                let v = state.v / (1.0 - 0.999f32.powf(state.t as f32));
                *weight -= lr * m / (v.sqrt() + 1e-8);
                at += 1;
            }
        }
        std::hint::black_box(loss);
    }

    /// How many weights the model carries.
    pub fn parameters(&self) -> usize {
        self.embedding.len() + self.wq.len() + self.wk.len() + self.wv.len() + self.wo.len() + self.bo.len()
    }
}

/// Adam's running averages, one a weight.
pub struct Adam {
    m: f32,
    v: f32,
    t: u32,
}

impl Default for Adam {
    fn default() -> Self {
        Self { m: 0.0, v: 0.0, t: 0 }
    }
}
