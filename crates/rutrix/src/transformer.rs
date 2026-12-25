//! A byte-level decoder: pre-norm layers, several heads, and a key-value cache that only grows.

/// What the model is.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub d: usize,
    pub layers: usize,
    pub heads: usize,
    pub context: usize,
    pub vocab: usize,
}

/// What turns a score into a weight.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Weight {
    /// The softmax of the scaled score.
    Softmax,
    /// Refuse, do not weigh: keep the keys whose Gram determinant with the query is small,
    /// which is the keys near parallel to it, and take their values evenly.
    DetFilter,
    /// Prune before weighing: drop the keys far from parallel to the query, then softmax what
    /// is left. The weight is still a softmax, only over fewer keys.
    Prune,
    /// The score comes from a table of symbol pairs, read rather than learned, and a softmax
    /// follows it. The softmax is what makes this not a linear operation.
    Table,
    /// Three coordinates, none of them negative: a share for the keys the query agrees with, a
    /// share for the keys it disagrees with, and a neutral share. The three sum to one, so the
    /// sum is positive and nothing is ever divided by zero.
    Signed,
}

/// One block: two norms, an attention and a feed-forward.
pub struct Layer {
    pub norm1: Vec<f32>,
    pub wq: Vec<f32>,
    pub wk: Vec<f32>,
    pub wv: Vec<f32>,
    pub wo: Vec<f32>,
    pub norm2: Vec<f32>,
    pub w1: Vec<f32>,
    pub b1: Vec<f32>,
    pub w2: Vec<f32>,
    pub b2: Vec<f32>,
}

/// Every weight of one layer, and its gradient.
pub struct LayerGrad {
    pub norm1: Vec<f32>,
    pub wq: Vec<f32>,
    pub wk: Vec<f32>,
    pub wv: Vec<f32>,
    pub wo: Vec<f32>,
    pub norm2: Vec<f32>,
    pub w1: Vec<f32>,
    pub b1: Vec<f32>,
    pub w2: Vec<f32>,
    pub b2: Vec<f32>,
}

/// The model.
pub struct Transformer {
    pub config: Config,
    pub embed: Vec<f32>,
    pub layers: Vec<Layer>,
    pub norm: Vec<f32>,
    /// How a score becomes a weight.
    pub weight: Weight,
    /// The largest Gram determinant the filter keeps.
    pub epsilon: f32,
    /// How many keys a row keeps, nearest first. Zero means the threshold decides instead.
    pub keep: usize,
    /// Zero for a plain feed-forward, three to add a fixed quadratic image of its cells.
    pub coupling: usize,
    /// For Weight::Table, a score a pair of symbols: read, not learned.
    pub table: Vec<f32>,
    /// The score a pair that the table never saw.
    pub fallback: f32,
}

fn rand(seed: &mut u64) -> f32 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*seed >> 33) as f32 / (1u64 << 31) as f32) - 0.5
}

fn fill(seed: &mut u64, n: usize, scale: f32) -> Vec<f32> {
    (0..n).map(|_| rand(seed) * scale).collect()
}

fn zeros(n: usize) -> Vec<f32> {
    vec![0.0; n]
}

/// A row of a matrix times a vector: `y = w x`.
fn mat_vec(w: &[f32], x: &[f32], rows: usize, cols: usize) -> Vec<f32> {
    let mut y = zeros(rows);
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma") {
            // SAFETY: the two checks above established that this machine has AVX2 and FMA, and
            // every load and store below stays inside the slices it is given.
            unsafe { mat_vec_avx2(w, x, rows, cols, &mut y) };
            return y;
        }
    }
    for row in 0..rows {
        let mut sum = 0f32;
        for col in 0..cols {
            sum += w[row * cols + col] * x[col];
        }
        y[row] = sum;
    }
    y
}

/// The same product, eight lanes at a time.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma")]
unsafe fn mat_vec_avx2(w: &[f32], x: &[f32], rows: usize, cols: usize, y: &mut [f32]) {
    use std::arch::x86_64::{_mm256_add_ps, _mm256_fmadd_ps, _mm256_loadu_ps, _mm256_setzero_ps, _mm256_storeu_ps};
    let lanes = cols / 8;
    for row in 0..rows {
        let base = row * cols;
        let mut acc = _mm256_setzero_ps();
        for lane in 0..lanes {
            // SAFETY: the caller guarantees rows * cols words in `w` and cols words in `x`, and
            // lane * 8 + 8 never passes cols because lanes is cols / 8.
            let wv = unsafe { _mm256_loadu_ps(w.as_ptr().add(base + lane * 8)) };
            let xv = unsafe { _mm256_loadu_ps(x.as_ptr().add(lane * 8)) };
            acc = _mm256_fmadd_ps(wv, xv, acc);
        }
        let mut lanes_out = [0f32; 8];
        // SAFETY: the array below is eight floats, the width the store writes.
        unsafe { _mm256_storeu_ps(lanes_out.as_mut_ptr(), acc) };
        let mut sum = 0f32;
        for value in lanes_out {
            sum += value;
        }
        for col in lanes * 8..cols {
            // SAFETY: col is inside cols, and the caller guarantees the row holds cols words.
            sum = unsafe { sum + *w.get_unchecked(base + col) * *x.get_unchecked(col) };
        }
        // SAFETY: row is inside rows, which the caller guarantees.
        unsafe { *y.get_unchecked_mut(row) = sum };
        let _ = _mm256_add_ps;
    }
}

/// `y += a * x`, eight lanes at a time where the machine allows it.
fn axpy(a: f32, x: &[f32], y: &mut [f32]) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma") {
            // SAFETY: the check above established AVX2 and FMA, and the helper walks only the
            // length both slices share.
            unsafe { axpy_avx2(a, x, y) };
            return;
        }
    }
    for (slot, value) in x.iter().enumerate().take(y.len()) {
        y[slot] += a * value;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma")]
unsafe fn axpy_avx2(a: f32, x: &[f32], y: &mut [f32]) {
    use std::arch::x86_64::{_mm256_fmadd_ps, _mm256_loadu_ps, _mm256_set1_ps, _mm256_storeu_ps};
    let n = x.len().min(y.len());
    let lanes = n / 8;
    let broadcast = _mm256_set1_ps(a);
    for lane in 0..lanes {
        // SAFETY: lane * 8 + 8 never passes n, and both slices hold at least n words.
        let xv = unsafe { _mm256_loadu_ps(x.as_ptr().add(lane * 8)) };
        let yv = unsafe { _mm256_loadu_ps(y.as_ptr().add(lane * 8)) };
        let out = _mm256_fmadd_ps(broadcast, xv, yv);
        // SAFETY: the same bound as the loads above.
        unsafe { _mm256_storeu_ps(y.as_mut_ptr().add(lane * 8), out) };
    }
    for slot in lanes * 8..n {
        // SAFETY: slot is inside n, which both slices hold.
        unsafe { *y.get_unchecked_mut(slot) += a * *x.get_unchecked(slot) };
    }
}

/// One row of the feed-forward, eight lanes along its width.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,fma")]
unsafe fn row_avx2(w: &[f32], b: &[f32], x: &[f32], units: usize, cols: usize, out: &mut [f32]) {
    use std::arch::x86_64::{_mm256_fmadd_ps, _mm256_loadu_ps, _mm256_setzero_ps, _mm256_storeu_ps};
    for unit in 0..units {
        let base = unit * cols;
        let lanes = cols / 8;
        let mut acc = _mm256_setzero_ps();
        for lane in 0..lanes {
            // SAFETY: the caller guarantees `units * cols` words in `w` and `cols` in `x`, and
            // lane * 8 + 8 never passes cols because lanes is cols / 8.
            let wv = unsafe { _mm256_loadu_ps(w.as_ptr().add(base + lane * 8)) };
            let xv = unsafe { _mm256_loadu_ps(x.as_ptr().add(lane * 8)) };
            acc = _mm256_fmadd_ps(wv, xv, acc);
        }
        let mut partial = [0f32; 8];
        // SAFETY: the array is eight floats, the width of the store.
        unsafe { _mm256_storeu_ps(partial.as_mut_ptr(), acc) };
        let mut sum = b[unit];
        for value in partial {
            sum += value;
        }
        for col in lanes * 8..cols {
            // SAFETY: col is inside cols, and the caller guarantees the row holds cols words.
            sum += unsafe { *w.get_unchecked(base + col) * *x.get_unchecked(col) };
        }
        out[unit] = sum;
    }
}

/// The layer norm of one vector: the result, the normalized value before the gain, and the inverse deviation.
fn norm_of(x: &[f32], gain: &[f32]) -> (Vec<f32>, Vec<f32>, f32) {
    let d = x.len();
    let mean = x.iter().sum::<f32>() / d as f32;
    let var = x.iter().map(|v| (v - mean) * (v - mean)).sum::<f32>() / d as f32;
    let inv = 1.0 / (var + 1e-5).sqrt();
    let zhat: Vec<f32> = (0..d).map(|i| (x[i] - mean) * inv).collect();
    let out = (0..d).map(|i| zhat[i] * gain[i] + gain[d + i]).collect();
    (out, zhat, inv)
}

/// What one forward pass keeps for the backward pass: the logits, the blocks, and three rows the
/// attention and the cells leave behind.
type Forward = (Vec<f32>, Vec<Block>, Vec<f32>, Vec<f32>, Vec<f32>);

impl Transformer {
    /// A model drawn small, with the norms at one and zero.
    pub fn new(config: Config, seed: u64) -> Self {
        let mut seed = seed;
        let d = config.d;
        let mut norm = zeros(2 * d);
        for value in norm.iter_mut().take(d) {
            *value = 1.0;
        }
        let layers = (0..config.layers)
            .map(|_| {
                let mut norm1 = zeros(2 * d);
                let mut norm2 = zeros(2 * d);
                for slot in 0..d {
                    norm1[slot] = 1.0;
                    norm2[slot] = 1.0;
                }
                Layer {
                    norm1,
                    wq: fill(&mut seed, d * d, 1.0 / (d as f32).sqrt()),
                    wk: fill(&mut seed, d * d, 1.0 / (d as f32).sqrt()),
                    wv: fill(&mut seed, d * d, 1.0 / (d as f32).sqrt()),
                    wo: fill(&mut seed, d * d, 1.0 / (d as f32).sqrt()),
                    norm2,
                    w1: fill(&mut seed, 4 * d * d, 1.0 / (d as f32).sqrt()),
                    b1: zeros(4 * d),
                    w2: fill(&mut seed, 4 * d * d, 1.0 / (4 * d) as f32),
                    b2: zeros(d),
                }
            })
            .collect();
        Self { config, embed: fill(&mut seed, config.vocab * d, 0.02), layers, norm, weight: Weight::Softmax, epsilon: f32::INFINITY, keep: 0, coupling: 0, table: Vec::new(), fallback: -6.0 }
    }

    /// How many weights the model carries.
    pub fn parameters(&self) -> usize {
        let d = self.config.d;
        let mut total = self.embed.len() + self.norm.len();
        for layer in &self.layers {
            total += layer.norm1.len() + layer.norm2.len() + 4 * d * d + 4 * d * d + 4 * d * d + 4 * d + d;
        }
        total
    }

    /// The loss of a window and the gradient of every weight.
    ///
    /// The window is `tokens`, the target is the byte after each position: position `i` is
    /// trained to name `tokens[i + 1]`, and the last position is trained on `last`.
    /// The size of the quadratic image against the size of the cells it is added to: mean of the
    /// absolute value of each, over the last block of a window.
    pub fn coupling_stats(&self, tokens: &[u8]) -> (f64, f64) {
        let (_, blocks, _, _, _) = self.forward(tokens);
        let Some(block) = blocks.last() else { return (0.0, 0.0) };
        let (mut base, mut extra, mut count) = (0f64, 0f64, 0usize);
        for slot in 0..block.hidden.len() {
            let v = block.hidden[slot];
            let cell = 0.5 * v * (1.0 + ((0.797_884_6 * (v + 0.044_715 * v * v * v)).tanh()));
            base += f64::from(cell.abs());
            extra += f64::from((block.activated[slot] - cell).abs());
            count += 1;
        }
        (base / count as f64, extra / count as f64)
    }

    /// How many keys the attention kept: the mean, the share of rows with one, the share with none.
    pub fn attention_stats(&self, tokens: &[u8]) -> (f64, f64, f64) {
        let t = tokens.len();
        let (_, blocks, _, _, _) = self.forward(tokens);
        let (mut kept, mut alone, mut empty) = (0f64, 0f64, 0f64);
        for block in &blocks {
            for pos in 0..t {
                let mut count = 0usize;
                for other in 0..=pos {
                    if block.weights[pos * t + other] > 0.0 {
                        count += 1;
                    }
                }
                kept += count as f64;
                if count == 1 {
                    alone += 1.0;
                }
                if count == 0 {
                    empty += 1.0;
                }
            }
        }
        let rows = (blocks.len() * t) as f64;
        (kept / rows, alone / rows, empty / rows)
    }

    /// The logits for every position of a window.
    pub fn logits(&self, tokens: &[u8]) -> Vec<f32> {
        self.forward(tokens).0
    }

    fn forward(&self, tokens: &[u8]) -> Forward {
        let cfg = self.config;
        let (d, heads, t) = (cfg.d, cfg.heads, tokens.len());
        let head_dim = d / heads;
        let scale = 1.0 / (head_dim as f32).sqrt();
        // forward, keeping what the backward needs
        let mut x: Vec<f32> = tokens.iter().flat_map(|token| self.embed[usize::from(*token) * d..][..d].to_vec()).collect();
        // The position, as a fixed wave added to the symbol's row. Without it the pass reads a
        // window as a bag of the symbols in it, and a reply with the right words in the wrong
        // order is what a bag can hold: the one-pair run in `examples/chat.rs` wrote the pair's
        // own words and repeated them, which is a statement about order and not about learning.
        // The wave is fixed, so there is nothing here to learn; the backward needs no term for it
        // because a constant added to a row leaves the row's gradient unchanged.
        for pos in 0..t {
            for slot in 0..d {
                let angle = pos as f32 / 10000f32.powf(2.0 * (slot / 2) as f32 / d as f32);
                x[pos * d + slot] += if slot % 2 == 0 { angle.sin() } else { angle.cos() };
            }
        }
        let mut blocks = Vec::with_capacity(cfg.layers);
        for layer in &self.layers {
            let mut normed = Vec::with_capacity(t * d);
            let mut zhat1 = Vec::with_capacity(t * d);
            let mut invs = Vec::with_capacity(t);
            for pos in 0..t {
                let (out, zhat, inv) = norm_of(&x[pos * d..][..d], &layer.norm1);
                normed.extend_from_slice(&out);
                zhat1.extend_from_slice(&zhat);
                invs.push(inv);
            }
            let mut q = vec![0f32; t * d];
            let mut k = vec![0f32; t * d];
            let mut v = vec![0f32; t * d];
            for pos in 0..t {
                let row = &normed[pos * d..][..d];
                q[pos * d..][..d].copy_from_slice(&mat_vec(&layer.wq, row, d, d));
                k[pos * d..][..d].copy_from_slice(&mat_vec(&layer.wk, row, d, d));
                v[pos * d..][..d].copy_from_slice(&mat_vec(&layer.wv, row, d, d));
            }
            let mut attn = vec![0f32; t * d];
            let mut weights = vec![0f32; t * t];
            let mut all_scores = vec![0f32; t * t];
            let mut all_positive = vec![0f32; t];
            let mut all_negative = vec![0f32; t];
            for head in 0..heads {
                for pos in 0..t {
                    let mut scores = vec![0f32; pos + 1];
                    let mut determinants = vec![0f32; pos + 1];
                    let mut own = 0f32;
                    for slot in 0..head_dim {
                        let value = q[pos * d + head * head_dim + slot];
                        own += value * value;
                    }
                    for other in 0..=pos {
                        let mut dot = 0f32;
                        let mut theirs = 0f32;
                        for slot in 0..head_dim {
                            let left = q[pos * d + head * head_dim + slot];
                            let right = k[other * d + head * head_dim + slot];
                            dot += left * right;
                            theirs += right * right;
                        }
                        scores[other] = dot * scale;
                        determinants[other] = own * theirs - dot * dot;
                    }
                    for (other, score) in scores.iter().enumerate().take(pos + 1) {
                        all_scores[pos * t + other] = *score;
                    }
                    let mut agrees = 0f32;
                    let mut disagrees = 0f32;
                    for score in scores.iter().take(pos + 1) {
                        let score = *score;
                        if score > 0.0 {
                            agrees += score * score * score;
                        } else {
                            disagrees += (-score) * (-score) * (-score);
                        }
                    }
                    all_positive[pos] = agrees;
                    all_negative[pos] = disagrees;
                    if self.weight == Weight::Table {
                        let mut admissible = 0usize;
                        for other in 0..=pos {
                            let pair = usize::from(tokens[pos]) * 256 + usize::from(tokens[other]);
                            scores[other] = self.table.get(pair).copied().unwrap_or(self.fallback);
                            if scores[other].is_finite() {
                                admissible += 1;
                            }
                        }
                        // a row with nothing admissible keeps every key rather than none
                        if admissible == 0 {
                            for score in scores.iter_mut().take(pos + 1) {
                                *score = 0.0;
                            }
                        }
                    }
                    let alpha: Vec<f32> = match self.weight {
                        Weight::Softmax => {
                            let top = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                            let exp: Vec<f32> = scores.iter().map(|s| (s - top).exp()).collect();
                            let total: f32 = exp.iter().sum();
                            exp.iter().map(|e| e / total).collect()
                        }
                        Weight::Signed => {
                            let count = (pos + 1) as f32;
                            let neutral = 1.0 / count;
                            (0..=pos)
                                .map(|other| {
                                    let score = scores[other];
                                    let with = if score > 0.0 && agrees > 0.0 { score * score * score / agrees } else { 0.0 };
                                    let against = if score < 0.0 && disagrees > 0.0 { (-score) * (-score) * (-score) / disagrees } else { 0.0 };
                                    (with + against + neutral) / 3.0
                                })
                                .collect()
                        }
                        Weight::Table => {
                            let top = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                            let exp: Vec<f32> = scores.iter().map(|s| (s - top).exp()).collect();
                            let total: f32 = exp.iter().sum();
                            exp.iter().map(|e| e / total).collect()
                        }
                        Weight::Prune => {
                            let mut kept = 0usize;
                            let mut nearest = 0usize;
                            let mut least = f32::INFINITY;
                            for (other, determinant) in determinants.iter().enumerate().take(pos + 1) {
                                if *determinant < least {
                                    least = *determinant;
                                    nearest = other;
                                }
                                if *determinant <= self.epsilon {
                                    kept += 1;
                                }
                            }
                            let mut masked = scores.clone();
                            if self.keep > 0 {
                                // keep the nearest so many, so the count is the count and not a
                                // threshold the projections can drift away from
                                let mut order: Vec<usize> = (0..=pos).collect();
                                order.sort_by(|left, right| determinants[*left].partial_cmp(&determinants[*right]).unwrap_or(std::cmp::Ordering::Equal));
                                let edge = determinants[order[self.keep.min(order.len()) - 1]];
                                for other in 0..=pos {
                                    if determinants[other] > edge {
                                        masked[other] = f32::NEG_INFINITY;
                                    }
                                }
                            } else if kept > 0 {
                                for (other, slot) in masked.iter_mut().enumerate().take(pos + 1) {
                                    if determinants[other] > self.epsilon {
                                        *slot = f32::NEG_INFINITY;
                                    }
                                }
                            } else {
                                for (other, slot) in masked.iter_mut().enumerate().take(pos + 1) {
                                    if other != nearest {
                                        *slot = f32::NEG_INFINITY;
                                    }
                                }
                            }
                            let top = masked.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                            let exp: Vec<f32> = masked.iter().map(|s| (s - top).exp()).collect();
                            let total: f32 = exp.iter().sum();
                            exp.iter().map(|e| e / total).collect()
                        }
                        Weight::DetFilter => {
                            let mut kept = 0usize;
                            let mut nearest = 0usize;
                            let mut least = f32::INFINITY;
                            for (other, determinant) in determinants.iter().enumerate().take(pos + 1) {
                                if *determinant < least {
                                    least = *determinant;
                                    nearest = other;
                                }
                                if *determinant <= self.epsilon {
                                    kept += 1;
                                }
                            }
                            let mut out = vec![0f32; pos + 1];
                            if kept > 0 {
                                for other in 0..=pos {
                                    if determinants[other] <= self.epsilon {
                                        out[other] = 1.0 / kept as f32;
                                    }
                                }
                            } else {
                                // nothing near parallel: keep the nearest, so the row is never empty
                                out[nearest] = 1.0;
                            }
                            out
                        }
                    };
                    for other in 0..=pos {
                        let a = alpha[other];
                        weights[pos * t + other] = a;
                        for slot in 0..head_dim {
                            attn[pos * d + head * head_dim + slot] += a * v[other * d + head * head_dim + slot];
                        }
                    }
                }
            }
            let mut projected = vec![0f32; t * d];
            for pos in 0..t {
                projected[pos * d..][..d].copy_from_slice(&mat_vec(&layer.wo, &attn[pos * d..][..d], d, d));
            }
            for slot in 0..t * d {
                x[slot] += projected[slot];
            }
            // the feed-forward
            let mut normed2 = Vec::with_capacity(t * d);
            let mut zhat2 = Vec::with_capacity(t * d);
            let mut invs2 = Vec::with_capacity(t);
            for pos in 0..t {
                let (out, zhat, inv) = norm_of(&x[pos * d..][..d], &layer.norm2);
                normed2.extend_from_slice(&out);
                zhat2.extend_from_slice(&zhat);
                invs2.push(inv);
            }
            let mut hidden = vec![0f32; t * 4 * d];
            for pos in 0..t {
                let row = &normed2[pos * d..][..d];
                let mut into = vec![0f32; 4 * d];
                #[cfg(target_arch = "x86_64")]
                {
                    if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma") {
                        // SAFETY: the two checks above established AVX2 and FMA, and the row of
                        // the feed-forward holds 4 * d units of d weights each.
                        unsafe { row_avx2(&layer.w1, &layer.b1, row, 4 * d, d, &mut into) };
                    } else {
                        for unit in 0..4 * d {
                            let mut sum = layer.b1[unit];
                            for col in 0..d {
                                sum += layer.w1[unit * d + col] * row[col];
                            }
                            into[unit] = sum;
                        }
                    }
                }
                #[cfg(not(target_arch = "x86_64"))]
                {
                    for unit in 0..4 * d {
                        let mut sum = layer.b1[unit];
                        for col in 0..d {
                            sum += layer.w1[unit * d + col] * row[col];
                        }
                        into[unit] = sum;
                    }
                }
                hidden[pos * 4 * d..][..4 * d].copy_from_slice(&into);
            }
            let mut activated = hidden.clone();
            for value in activated.iter_mut() {
                // gelu, tanh form
                let v = *value;
                *value = 0.5 * v * (1.0 + ((0.797_884_6 * (v + 0.044_715 * v * v * v)).tanh()));
            }
            if self.coupling >= 3 {
                // a fixed quadratic image of the cells: each one takes the product of two others.
                // Coupling 4 keeps the image alone, with no linear cell under it.
                let cells = activated.clone();
                for (cell, slot) in activated.iter_mut().enumerate().take(4 * d) {
                    let mut extra = 0f32;
                    for which in 0..4usize {
                        let first = (cell + [1usize, 7, 17, 31][which]) % (4 * d);
                        let second = (cell + [1usize, 7, 17, 31][(which + 1) % 4]) % (4 * d);
                        let weight = (((cell * 31 + which * 17) % 7) as f32 / 7.0) - 0.5;
                        extra += weight * cells[first] * cells[second];
                    }
                    *slot = if self.coupling == 4 { extra } else { *slot + extra };
                }
            }
            let mut out2 = vec![0f32; t * d];
            for pos in 0..t {
                let row = &activated[pos * 4 * d..][..4 * d];
                out2[pos * d..][..d].copy_from_slice(&mat_vec(&layer.w2, row, d, 4 * d));
            }
            for slot in 0..t * d {
                x[slot] += out2[slot];
            }
            blocks.push(Block { normed, zhat1, invs, q, k, v, attn, weights, normed2, zhat2, invs2, hidden, activated, scores: all_scores, positive: all_positive, negative: all_negative });
        }
        let mut normed_final = Vec::with_capacity(t * d);
        let mut zhat_final = Vec::with_capacity(t * d);
        let mut invs_final = Vec::with_capacity(t);
        for pos in 0..t {
            let (out, zhat, inv) = norm_of(&x[pos * d..][..d], &self.norm);
            normed_final.extend_from_slice(&out);
            zhat_final.extend_from_slice(&zhat);
            invs_final.push(inv);
        }
        let mut logits = vec![0f32; t * cfg.vocab];
        for pos in 0..t {
            let row = &normed_final[pos * d..][..d];
            logits[pos * cfg.vocab..][..cfg.vocab].copy_from_slice(&mat_vec(&self.embed, row, cfg.vocab, d));
        }
        (logits, blocks, normed_final, zhat_final, invs_final)
    }

    pub fn loss_and_grad(&self, tokens: &[u8], last: u8) -> (f32, TransformerGrad) {
        let cfg = self.config;
        let (d, heads, t) = (cfg.d, cfg.heads, tokens.len());
        let head_dim = d / heads;
        let scale = 1.0 / (head_dim as f32).sqrt();
        let targets: Vec<u8> = tokens[1..].iter().copied().chain(std::iter::once(last)).collect();

        let (logits, blocks, normed_final, zhat_final, invs_final) = self.forward(tokens);

        // the loss and the gradient of the logits
        let mut loss = 0f32;
        let mut dlogits = vec![0f32; t * cfg.vocab];
        for pos in 0..t {
            let row = &logits[pos * cfg.vocab..][..cfg.vocab];
            let top = row.iter().copied().fold(f32::NEG_INFINITY, f32::max);
            let exp: Vec<f32> = row.iter().map(|v| (v - top).exp()).collect();
            let total: f32 = exp.iter().sum();
            let target = usize::from(targets[pos]);
            loss -= (exp[target] / total).max(1e-9).ln();
            for byte in 0..cfg.vocab {
                dlogits[pos * cfg.vocab + byte] = exp[byte] / total;
            }
            dlogits[pos * cfg.vocab + target] -= 1.0;
        }
        loss /= t as f32;
        for value in dlogits.iter_mut() {
            *value /= t as f32;
        }

        // backward
        let mut grad = TransformerGrad {
            embed: zeros(self.embed.len()),
            layers: self
                .layers
                .iter()
                .map(|layer| LayerGrad {
                    norm1: zeros(layer.norm1.len()),
                    wq: zeros(layer.wq.len()),
                    wk: zeros(layer.wk.len()),
                    wv: zeros(layer.wv.len()),
                    wo: zeros(layer.wo.len()),
                    norm2: zeros(layer.norm2.len()),
                    w1: zeros(layer.w1.len()),
                    b1: zeros(layer.b1.len()),
                    w2: zeros(layer.w2.len()),
                    b2: zeros(layer.b2.len()),
                })
                .collect(),
            norm: zeros(self.norm.len()),
        };
        let mut dnormed_final = vec![0f32; t * d];
        for pos in 0..t {
            for row in 0..d {
                let mut sum = 0f32;
                for byte in 0..cfg.vocab {
                    let g = dlogits[pos * cfg.vocab + byte];
                    sum += g * self.embed[byte * d + row];
                    grad.embed[byte * d + row] += g * normed_final[pos * d + row];
                }
                dnormed_final[pos * d + row] = sum;
            }
        }
        let mut dx = self.norm_back(&zhat_final, &invs_final, &dnormed_final, &self.norm, &mut grad.norm, t);
        for (index, layer) in self.layers.iter().enumerate().rev() {
            let block = &blocks[index];
            let lg = &mut grad.layers[index];
            // the feed-forward branch
            let mut dactivated = vec![0f32; t * 4 * d];
            for pos in 0..t {
                let row: &[f32] = &block.activated[pos * 4 * d..][..4 * d];
                let mut sum = vec![0f32; 4 * d];
                for out in 0..d {
                    let g = dx[pos * d + out];
                    axpy(g, row, &mut lg.w2[out * 4 * d..][..4 * d]);
                    axpy(g, &layer.w2[out * 4 * d..][..4 * d], &mut sum);
                    lg.b2[out] += g;
                }
                dactivated[pos * 4 * d..][..4 * d].copy_from_slice(&sum);
            }
            if self.coupling >= 3 {
                // back through the quadratic image: a cell's product moves both of its factors
                let mut carried = vec![0f32; dactivated.len()];
                for position in 0..t {
                    let base = position * 4 * d;
                    for cell in 0..4 * d {
                        for which in 0..4usize {
                            let first = (cell + [1usize, 7, 17, 31][which]) % (4 * d);
                            let second = (cell + [1usize, 7, 17, 31][(which + 1) % 4]) % (4 * d);
                            let weight = (((cell * 31 + which * 17) % 7) as f32 / 7.0) - 0.5;
                            let g = dactivated[base + cell] * weight;
                            carried[base + first] += g * block.activated[base + second];
                            if second != first {
                                carried[base + second] += g * block.activated[base + first];
                            }
                        }
                    }
                }
                for slot in 0..dactivated.len() {
                    if self.coupling == 4 {
                        dactivated[slot] = carried[slot];
                    } else {
                        dactivated[slot] += carried[slot];
                    }
                }
            }
            let mut dhidden = dactivated.clone();
            for (slot, value) in dactivated.iter().enumerate() {
                let v = block.hidden[slot];
                // the derivative of the tanh gelu
                let inner = 0.797_884_6 * (v + 0.044_715 * v * v * v);
                let th = inner.tanh();
                let dgelu = 0.5 * (1.0 + th) + 0.5 * v * (1.0 - th * th) * 0.797_884_6 * (1.0 + 3.0 * 0.044_715 * v * v);
                dhidden[slot] = value * dgelu;
            }
            let mut dnormed2 = vec![0f32; t * d];
            for pos in 0..t {
                let row: &[f32] = &block.normed2[pos * d..][..d];
                let mut sum = vec![0f32; d];
                for unit in 0..4 * d {
                    let g = dhidden[pos * 4 * d + unit];
                    lg.b1[unit] += g;
                    axpy(g, row, &mut lg.w1[unit * d..][..d]);
                    axpy(g, &layer.w1[unit * d..][..d], &mut sum);
                }
                dnormed2[pos * d..][..d].copy_from_slice(&sum);
            }
            let dff = self.norm_back(&block.zhat2, &block.invs2, &dnormed2, &layer.norm2, &mut lg.norm2, t);
            for slot in 0..t * d {
                dx[slot] += dff[slot];
            }
            // the attention branch
            let mut dattn = vec![0f32; t * d];
            for pos in 0..t {
                let attn: &[f32] = &block.attn[pos * d..][..d];
                let mut sum = vec![0f32; d];
                for out in 0..d {
                    let g = dx[pos * d + out];
                    axpy(g, attn, &mut lg.wo[out * d..][..d]);
                    axpy(g, &layer.wo[out * d..][..d], &mut sum);
                }
                dattn[pos * d..][..d].copy_from_slice(&sum);
            }
            let mut dq = vec![0f32; t * d];
            let mut dk = vec![0f32; t * d];
            let mut dv = vec![0f32; t * d];
            for head in 0..heads {
                for pos in 0..t {
                    let mut dweights = vec![0f32; pos + 1];
                    for other in 0..=pos {
                        let mut sum = 0f32;
                        for slot in 0..head_dim {
                            sum += dattn[pos * d + head * head_dim + slot] * block.v[other * d + head * head_dim + slot];
                        }
                        dweights[other] = sum;
                    }
                    let weighted: f32 = (0..=pos).map(|other| block.weights[pos * t + other] * dweights[other]).sum();
                    for other in 0..=pos {
                        let a = block.weights[pos * t + other];
                        let ds = if self.weight == Weight::Signed {
                            // the three coordinates: a share for the keys the query agrees with,
                            // one for the keys it disagrees with, and a neutral share, summing to
                            // one. A share's derivative is 3s^2 over its own sum, and the divisor
                            // is the constant three.
                            let score = block.scores[pos * t + other];
                            let own = if score > 0.0 { block.positive[pos] } else { block.negative[pos] };
                            let slope = if own > 0.0 { 3.0 * score * score / own } else { 0.0 };
                            (slope / 3.0) * (dweights[other] - weighted) * scale
                        } else {
                            a * (dweights[other] - weighted) * scale
                        };
                        for slot in 0..head_dim {
                            dq[pos * d + head * head_dim + slot] += ds * block.k[other * d + head * head_dim + slot];
                            dk[other * d + head * head_dim + slot] += ds * block.q[pos * d + head * head_dim + slot];
                            dv[other * d + head * head_dim + slot] += a * dattn[pos * d + head * head_dim + slot];
                        }
                    }
                }
            }
            let mut dnormed = vec![0f32; t * d];
            for pos in 0..t {
                let row: &[f32] = &block.normed[pos * d..][..d];
                let mut sum = vec![0f32; d];
                for out in 0..d {
                    let (gq, gk, gv) = (dq[pos * d + out], dk[pos * d + out], dv[pos * d + out]);
                    axpy(gq, row, &mut lg.wq[out * d..][..d]);
                    axpy(gk, row, &mut lg.wk[out * d..][..d]);
                    axpy(gv, row, &mut lg.wv[out * d..][..d]);
                    axpy(gq, &layer.wq[out * d..][..d], &mut sum);
                    axpy(gk, &layer.wk[out * d..][..d], &mut sum);
                    axpy(gv, &layer.wv[out * d..][..d], &mut sum);
                }
                dnormed[pos * d..][..d].copy_from_slice(&sum);
            }
            let datt = self.norm_back(&block.zhat1, &block.invs, &dnormed, &layer.norm1, &mut lg.norm1, t);
            for slot in 0..t * d {
                dx[slot] += datt[slot];
            }
        }
        for pos in 0..t {
            let token = usize::from(tokens[pos]);
            for row in 0..d {
                grad.embed[token * d + row] += dx[pos * d + row];
            }
        }
        (loss, grad)
    }

    /// The same, but the last position is trained on a whole distribution rather than one byte:
    /// the teacher's probabilities. The other positions keep the text's own next byte.
    pub fn loss_and_grad_soft(&self, tokens: &[u8], soft: &[f32]) -> (f32, TransformerGrad) {
        let cfg = self.config;
        let (d, heads, t) = (cfg.d, cfg.heads, tokens.len());
        let head_dim = d / heads;
        let scale = 1.0 / (head_dim as f32).sqrt();
        let targets: Vec<u8> = tokens[1..].iter().copied().chain(std::iter::once(0)).collect();

        let (logits, blocks, normed_final, zhat_final, invs_final) = self.forward(tokens);

        // the loss and the gradient of the logits
        let mut loss = 0f32;
        let mut dlogits = vec![0f32; t * cfg.vocab];
        for pos in 0..t {
            let row = &logits[pos * cfg.vocab..][..cfg.vocab];
            let top = row.iter().copied().fold(f32::NEG_INFINITY, f32::max);
            let exp: Vec<f32> = row.iter().map(|v| (v - top).exp()).collect();
            let total: f32 = exp.iter().sum();
            if pos + 1 == t {
                // the teacher speaks at the last position
                for byte in 0..cfg.vocab {
                    let share = soft[byte];
                    if share > 0.0 {
                        loss -= share * (exp[byte] / total).max(1e-9).ln();
                    }
                    dlogits[pos * cfg.vocab + byte] = exp[byte] / total - share;
                }
            } else {
                let target = usize::from(targets[pos]);
                loss -= (exp[target] / total).max(1e-9).ln();
                for byte in 0..cfg.vocab {
                    dlogits[pos * cfg.vocab + byte] = exp[byte] / total;
                }
                dlogits[pos * cfg.vocab + target] -= 1.0;
            }
        }
        loss /= t as f32;
        for value in dlogits.iter_mut() {
            *value /= t as f32;
        }

        // backward
        let mut grad = TransformerGrad {
            embed: zeros(self.embed.len()),
            layers: self
                .layers
                .iter()
                .map(|layer| LayerGrad {
                    norm1: zeros(layer.norm1.len()),
                    wq: zeros(layer.wq.len()),
                    wk: zeros(layer.wk.len()),
                    wv: zeros(layer.wv.len()),
                    wo: zeros(layer.wo.len()),
                    norm2: zeros(layer.norm2.len()),
                    w1: zeros(layer.w1.len()),
                    b1: zeros(layer.b1.len()),
                    w2: zeros(layer.w2.len()),
                    b2: zeros(layer.b2.len()),
                })
                .collect(),
            norm: zeros(self.norm.len()),
        };
        let mut dnormed_final = vec![0f32; t * d];
        for pos in 0..t {
            for row in 0..d {
                let mut sum = 0f32;
                for byte in 0..cfg.vocab {
                    let g = dlogits[pos * cfg.vocab + byte];
                    sum += g * self.embed[byte * d + row];
                    grad.embed[byte * d + row] += g * normed_final[pos * d + row];
                }
                dnormed_final[pos * d + row] = sum;
            }
        }
        let mut dx = self.norm_back(&zhat_final, &invs_final, &dnormed_final, &self.norm, &mut grad.norm, t);
        for (index, layer) in self.layers.iter().enumerate().rev() {
            let block = &blocks[index];
            let lg = &mut grad.layers[index];
            // the feed-forward branch
            let mut dactivated = vec![0f32; t * 4 * d];
            for pos in 0..t {
                let row: &[f32] = &block.activated[pos * 4 * d..][..4 * d];
                let mut sum = vec![0f32; 4 * d];
                for out in 0..d {
                    let g = dx[pos * d + out];
                    axpy(g, row, &mut lg.w2[out * 4 * d..][..4 * d]);
                    axpy(g, &layer.w2[out * 4 * d..][..4 * d], &mut sum);
                    lg.b2[out] += g;
                }
                dactivated[pos * 4 * d..][..4 * d].copy_from_slice(&sum);
            }
            let mut dhidden = dactivated.clone();
            for (slot, value) in dactivated.iter().enumerate() {
                let v = block.hidden[slot];
                // the derivative of the tanh gelu
                let inner = 0.797_884_6 * (v + 0.044_715 * v * v * v);
                let th = inner.tanh();
                let dgelu = 0.5 * (1.0 + th) + 0.5 * v * (1.0 - th * th) * 0.797_884_6 * (1.0 + 3.0 * 0.044_715 * v * v);
                dhidden[slot] = value * dgelu;
            }
            let mut dnormed2 = vec![0f32; t * d];
            for pos in 0..t {
                let row: &[f32] = &block.normed2[pos * d..][..d];
                let mut sum = vec![0f32; d];
                for unit in 0..4 * d {
                    let g = dhidden[pos * 4 * d + unit];
                    lg.b1[unit] += g;
                    axpy(g, row, &mut lg.w1[unit * d..][..d]);
                    axpy(g, &layer.w1[unit * d..][..d], &mut sum);
                }
                dnormed2[pos * d..][..d].copy_from_slice(&sum);
            }
            let dff = self.norm_back(&block.zhat2, &block.invs2, &dnormed2, &layer.norm2, &mut lg.norm2, t);
            for slot in 0..t * d {
                dx[slot] += dff[slot];
            }
            // the attention branch
            let mut dattn = vec![0f32; t * d];
            for pos in 0..t {
                let attn: &[f32] = &block.attn[pos * d..][..d];
                let mut sum = vec![0f32; d];
                for out in 0..d {
                    let g = dx[pos * d + out];
                    axpy(g, attn, &mut lg.wo[out * d..][..d]);
                    axpy(g, &layer.wo[out * d..][..d], &mut sum);
                }
                dattn[pos * d..][..d].copy_from_slice(&sum);
            }
            let mut dq = vec![0f32; t * d];
            let mut dk = vec![0f32; t * d];
            let mut dv = vec![0f32; t * d];
            for head in 0..heads {
                for pos in 0..t {
                    let mut dweights = vec![0f32; pos + 1];
                    for other in 0..=pos {
                        let mut sum = 0f32;
                        for slot in 0..head_dim {
                            sum += dattn[pos * d + head * head_dim + slot] * block.v[other * d + head * head_dim + slot];
                        }
                        dweights[other] = sum;
                    }
                    let weighted: f32 = (0..=pos).map(|other| block.weights[pos * t + other] * dweights[other]).sum();
                    for other in 0..=pos {
                        let a = block.weights[pos * t + other];
                        let ds = if self.weight == Weight::Signed {
                            // the three coordinates: a share for the keys the query agrees with,
                            // one for the keys it disagrees with, and a neutral share, summing to
                            // one. A share's derivative is 3s^2 over its own sum, and the divisor
                            // is the constant three.
                            let score = block.scores[pos * t + other];
                            let own = if score > 0.0 { block.positive[pos] } else { block.negative[pos] };
                            let slope = if own > 0.0 { 3.0 * score * score / own } else { 0.0 };
                            (slope / 3.0) * (dweights[other] - weighted) * scale
                        } else {
                            a * (dweights[other] - weighted) * scale
                        };
                        for slot in 0..head_dim {
                            dq[pos * d + head * head_dim + slot] += ds * block.k[other * d + head * head_dim + slot];
                            dk[other * d + head * head_dim + slot] += ds * block.q[pos * d + head * head_dim + slot];
                            dv[other * d + head * head_dim + slot] += a * dattn[pos * d + head * head_dim + slot];
                        }
                    }
                }
            }
            let mut dnormed = vec![0f32; t * d];
            for pos in 0..t {
                let row: &[f32] = &block.normed[pos * d..][..d];
                let mut sum = vec![0f32; d];
                for out in 0..d {
                    let (gq, gk, gv) = (dq[pos * d + out], dk[pos * d + out], dv[pos * d + out]);
                    axpy(gq, row, &mut lg.wq[out * d..][..d]);
                    axpy(gk, row, &mut lg.wk[out * d..][..d]);
                    axpy(gv, row, &mut lg.wv[out * d..][..d]);
                    axpy(gq, &layer.wq[out * d..][..d], &mut sum);
                    axpy(gk, &layer.wk[out * d..][..d], &mut sum);
                    axpy(gv, &layer.wv[out * d..][..d], &mut sum);
                }
                dnormed[pos * d..][..d].copy_from_slice(&sum);
            }
            let datt = self.norm_back(&block.zhat1, &block.invs, &dnormed, &layer.norm1, &mut lg.norm1, t);
            for slot in 0..t * d {
                dx[slot] += datt[slot];
            }
        }
        for pos in 0..t {
            let token = usize::from(tokens[pos]);
            for row in 0..d {
                grad.embed[token * d + row] += dx[pos * d + row];
            }
        }
        (loss, grad)
    }

    /// The backward of a layer norm, over every position.
    fn norm_back(&self, zhat: &[f32], invs: &[f32], dnormed: &[f32], gain: &[f32], gain_grad: &mut [f32], t: usize) -> Vec<f32> {
        let d = self.config.d;
        let mut dx = vec![0f32; t * d];
        for pos in 0..t {
            let inv = invs[pos];
            let mut sum_g = 0f32;
            let mut sum_gy = 0f32;
            for i in 0..d {
                let g = dnormed[pos * d + i] * gain[i];
                sum_g += g;
                sum_gy += g * zhat[pos * d + i];
                gain_grad[i] += dnormed[pos * d + i] * zhat[pos * d + i];
                gain_grad[d + i] += dnormed[pos * d + i];
            }
            for i in 0..d {
                let g = dnormed[pos * d + i] * gain[i];
                dx[pos * d + i] = inv * (g - sum_g / d as f32 - zhat[pos * d + i] * sum_gy / d as f32);
            }
        }
        dx
    }
}

/// What the backward keeps of one block.
struct Block {
    normed: Vec<f32>,
    zhat1: Vec<f32>,
    invs: Vec<f32>,
    q: Vec<f32>,
    k: Vec<f32>,
    v: Vec<f32>,
    attn: Vec<f32>,
    weights: Vec<f32>,
    normed2: Vec<f32>,
    zhat2: Vec<f32>,
    invs2: Vec<f32>,
    hidden: Vec<f32>,
    activated: Vec<f32>,
    scores: Vec<f32>,
    positive: Vec<f32>,
    negative: Vec<f32>,
}

/// Every gradient of the model.
pub struct TransformerGrad {
    pub embed: Vec<f32>,
    pub layers: Vec<LayerGrad>,
    pub norm: Vec<f32>,
}
