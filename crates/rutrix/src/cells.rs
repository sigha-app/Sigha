//! Attention over the table's own cells: the keys are the pass's keys, and a cell carries a small
//! value vector that the gradient learns.

use crate::pattern::Table;

/// The cells, their keys, and the weights that read them.
pub struct Cells {
    d: usize,
    keys: Vec<u64>,
    buckets: Vec<u32>,
    value: Vec<f32>,
    wq: Vec<f32>,
    wk: Vec<f32>,
    wo: Vec<f32>,
    bo: Vec<f32>,
}

fn rand(seed: &mut u64) -> f32 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*seed >> 33) as f32 / (1u64 << 31) as f32) - 0.5
}

/// A key as seventy-two numbers: a bit set, and a bit clear.
fn bits(key: u64, out: &mut [f32; 72]) {
    for bit in 0..36 {
        let on = (key >> bit) & 1 == 1;
        out[bit * 2] = if on { 1.0 } else { 0.0 };
        out[bit * 2 + 1] = if on { 0.0 } else { 1.0 };
    }
}

fn project(w: &[f32], x: &[f32; 72], d: usize) -> Vec<f32> {
    (0..d).map(|row| (0..72).map(|col| w[row * 72 + col] * x[col]).sum()).collect()
}

impl Cells {
    /// Take a table's keys and give every cell a value vector.
    pub fn from_table(table: &Table, d: usize, seed: u64) -> Self {
        let mut seed = seed;
        let scale = 0.08;
        let mut fill = |n: usize| -> Vec<f32> { (0..n).map(|_| rand(&mut seed) * scale).collect() };
        let keys = table.keys().to_vec();
        // a cell's value starts as the bytes it carries, scaled: the counters are what the cell
        // knows, and a random start throws that away
        let mut value = fill(keys.len() * d);
        for at in 0..keys.len() {
            for (slot, counter) in table.counters_at(at).iter().take(d).enumerate() {
                let byte = f32::from(*counter & 0xff) / 255.0;
                let count = f32::from(*counter >> 8) / 255.0;
                value[at * d + slot] = byte * count;
            }
        }
        Self {
            d,
            keys,
            buckets: table.buckets().to_vec(),
            value,
            wq: fill(72 * d),
            wk: fill(72 * d),
            wo: fill(256 * d),
            bo: vec![0.0; 256],
        }
    }

    /// The nearest `k` cells in the key's bucket, by the bits they share.
    pub fn candidates(&self, key: u64, k: usize) -> Vec<usize> {
        let bucket = usize::try_from(key >> 24).expect("fits").min(self.buckets.len() - 2);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let mut found: Vec<(u32, usize)> = (start..end)
            .map(|at| (36 - (key ^ self.keys[at]).count_ones().min(36), at))
            .collect();
        found.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        found.truncate(k);
        found.into_iter().map(|(_, at)| at).collect()
    }

    /// The attended read: the byte the candidates expect, and the cells it read.
    pub fn forward(&self, key: u64, k: usize) -> (u8, Vec<usize>) {
        let d = self.d;
        let mut qbits = [0f32; 72];
        bits(key, &mut qbits);
        let q = project(&self.wq, &qbits, d);
        let picked = self.candidates(key, k);
        if picked.is_empty() {
            return (0, picked);
        }
        let scale = (d as f32).sqrt();
        let mut kb = [0f32; 72];
        let scores: Vec<f32> = picked
            .iter()
            .map(|at| {
                bits(self.keys[*at], &mut kb);
                let kk = project(&self.wk, &kb, d);
                (0..d).map(|j| q[j] * kk[j]).sum::<f32>() / scale
            })
            .collect();
        let top = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exp: Vec<f32> = scores.iter().map(|s| (s - top).exp()).collect();
        let total: f32 = exp.iter().sum();
        let alpha: Vec<f32> = exp.iter().map(|x| x / total).collect();
        let h: Vec<f32> = (0..d)
            .map(|j| picked.iter().enumerate().map(|(i, at)| alpha[i] * self.value[at * d + j]).sum())
            .collect();
        let mut best = (f32::NEG_INFINITY, 0u8);
        for byte in 0..256 {
            let logit = self.bo[byte] + (0..d).map(|j| self.wo[byte * d + j] * h[j]).sum::<f32>();
            if logit > best.0 {
                best = (logit, byte as u8);
            }
        }
        (best.1, picked)
    }

    /// The byte the attended cells expect.
    pub fn predict(&self, key: u64, k: usize) -> u8 {
        self.forward(key, k).0
    }

    /// One step of the gradient on one window.
    pub fn train(&mut self, key: u64, target: u8, k: usize, lr: f32, state: &mut Adam) {
        let d = self.d;
        let mut qbits = [0f32; 72];
        bits(key, &mut qbits);
        let q = project(&self.wq, &qbits, d);
        let picked = self.candidates(key, k);
        if picked.is_empty() {
            return;
        }
        let scale = (d as f32).sqrt();
        let mut kb = [0f32; 72];
        let keys: Vec<Vec<f32>> = picked
            .iter()
            .map(|at| {
                bits(self.keys[*at], &mut kb);
                project(&self.wk, &kb, d)
            })
            .collect();
        let scores: Vec<f32> = keys.iter().map(|kk| (0..d).map(|j| q[j] * kk[j]).sum::<f32>() / scale).collect();
        let top = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exp: Vec<f32> = scores.iter().map(|s| (s - top).exp()).collect();
        let total: f32 = exp.iter().sum();
        let alpha: Vec<f32> = exp.iter().map(|x| x / total).collect();
        let h: Vec<f32> = (0..d)
            .map(|j| picked.iter().enumerate().map(|(i, at)| alpha[i] * self.value[at * d + j]).sum())
            .collect();
        let mut logits = [0f32; 256];
        for byte in 0..256 {
            logits[byte] = self.bo[byte] + (0..d).map(|j| self.wo[byte * d + j] * h[j]).sum::<f32>();
        }
        let top = logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exp: Vec<f32> = logits.iter().map(|x| (x - top).exp()).collect();
        let sum: f32 = exp.iter().sum();
        let mut dlogits: Vec<f32> = exp.iter().map(|x| x / sum).collect();
        dlogits[usize::from(target)] -= 1.0;

        let mut dh = vec![0f32; d];
        for j in 0..d {
            dh[j] = (0..256).map(|byte| dlogits[byte] * self.wo[byte * d + j]).sum();
        }
        for byte in 0..256 {
            state.update(&mut self.bo[byte], dlogits[byte], lr);
            for j in 0..d {
                let g = dlogits[byte] * h[j];
                state.update(&mut self.wo[byte * d + j], g, lr);
            }
        }
        let mut dalpha = vec![0f32; picked.len()];
        for (i, at) in picked.iter().enumerate() {
            for j in 0..d {
                let g = alpha[i] * dh[j];
                dalpha[i] += dh[j] * self.value[at * d + j];
                state.update(&mut self.value[at * d + j], g, lr);
            }
        }
        let weighted: f32 = (0..picked.len()).map(|i| alpha[i] * dalpha[i]).sum();
        let mut dq = vec![0f32; d];
        let mut cell_bits = [0f32; 72];
        for i in 0..picked.len() {
            let ds = alpha[i] * (dalpha[i] - weighted) / scale;
            for j in 0..d {
                dq[j] += ds * keys[i][j];
            }
            bits(self.keys[picked[i]], &mut cell_bits);
            for row in 0..d {
                for col in 0..72 {
                    if cell_bits[col] != 0.0 {
                        let g = ds * q[row] * cell_bits[col];
                        state.update(&mut self.wk[row * 72 + col], g, lr);
                    }
                }
            }
        }
        for row in 0..d {
            for col in 0..72 {
                if qbits[col] != 0.0 {
                    let g = dq[row] * qbits[col];
                    state.update(&mut self.wq[row * 72 + col], g, lr);
                }
            }
        }
    }

    /// How many numbers the model carries.
    pub fn parameters(&self) -> usize {
        self.value.len() + self.wq.len() + self.wk.len() + self.wo.len() + self.bo.len()
    }
}

/// The step: plain gradient descent, one weight at a time.
#[derive(Default)]
pub struct Adam {
    steps: u32,
}

impl Adam {
    fn update(&mut self, weight: &mut f32, grad: f32, lr: f32) {
        self.steps += 1;
        *weight -= lr * grad;
    }
}
