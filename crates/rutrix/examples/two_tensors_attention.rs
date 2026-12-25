//! Two sides, each with its own attention over its own half, closed by the identity between them.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

fn rand(seed: &mut u64) -> f32 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*seed >> 33) as f32 / (1u64 << 31) as f32) - 0.5
}

fn fill(seed: &mut u64, n: usize, scale: f32) -> Vec<f32> {
    (0..n).map(|_| rand(seed) * scale).collect()
}

fn softmax(values: &[f32]) -> Vec<f32> {
    let top = values.iter().copied().fold(f32::NEG_INFINITY, f32::max);
    let exp: Vec<f32> = values.iter().map(|v| (v - top).exp()).collect();
    let total: f32 = exp.iter().sum();
    exp.iter().map(|e| e / total).collect()
}

fn mat(matrix: &[f32], vector: &[f32], d: usize) -> Vec<f32> {
    let mut out = vec![0f32; d];
    for row in 0..d {
        let mut sum = 0f32;
        for col in 0..d {
            sum += matrix[row * d + col] * vector[col];
        }
        out[row] = sum;
    }
    out
}

struct Side {
    stack: Vec<Vec<f32>>,
    wk: Vec<f32>,
    wv: Vec<f32>,
    query: Vec<f32>,
}

struct SideCache {
    embeddings: Vec<Vec<f32>>,
    keys: Vec<Vec<f32>>,
    values: Vec<Vec<f32>>,
    weights: Vec<f32>,
    levels: Vec<Vec<f32>>,
    state: Vec<f32>,
}

struct Model {
    embed: Vec<f32>,
    left: Side,
    right: Side,
    out: Vec<f32>,
    out_b: Vec<f32>,
    bias: Vec<f32>,
}

impl Side {
    fn new(d: usize, depth: usize, seed: &mut u64) -> Self {
        Self {
            stack: (0..depth).map(|_| fill(seed, d * d, 0.08)).collect(),
            wk: fill(seed, d * d, 0.08),
            wv: fill(seed, d * d, 0.08),
            query: fill(seed, d, 0.08),
        }
    }

    fn read(&self, embed: &[f32], tokens: &[u8], d: usize) -> SideCache {
        let embeddings: Vec<Vec<f32>> = tokens
            .iter()
            .map(|token| {
                (0..d)
                    .map(|slot| {
                        let value = embed[usize::from(*token) * d + slot];
                        if value > 0.0 { value } else { 0.0 }
                    })
                    .collect()
            })
            .collect();
        let keys: Vec<Vec<f32>> = embeddings.iter().map(|e| mat(&self.wk, e, d)).collect();
        let values: Vec<Vec<f32>> = embeddings.iter().map(|e| mat(&self.wv, e, d)).collect();
        let scale = 1.0 / (d as f32).sqrt();
        let scores: Vec<f32> = keys
            .iter()
            .map(|k| k.iter().zip(self.query.iter()).map(|(a, b)| a * b).sum::<f32>() * scale)
            .collect();
        let weights = softmax(&scores);
        let mut state = vec![0f32; d];
        for (slot, weight) in weights.iter().enumerate() {
            for row in 0..d {
                state[row] += weight * values[slot][row];
            }
        }
        let mut levels: Vec<Vec<f32>> = Vec::new();
        for matrix in &self.stack {
            levels.push(state.clone());
            let next = mat(matrix, &state, d);
            state = next.iter().map(|v| if *v > 0.0 { *v } else { 0.0 }).collect();
        }
        SideCache { embeddings, keys, values, weights, levels, state }
    }
}

impl Model {
    fn forward(&self, window: &[u8], gap: usize, d: usize) -> (SideCache, SideCache, Vec<f32>, Vec<f32>) {
        let left = self.left.read(&self.embed, &window[..gap], d);
        let mut reversed: Vec<u8> = window[gap + 1..].to_vec();
        reversed.reverse();
        let right = self.right.read(&self.embed, &reversed, d);
        let mut logits_a = self.bias.clone();
        let mut logits_b = self.bias.clone();
        for token in 0..256 {
            let mut sum_a = 0f32;
            let mut sum_b = 0f32;
            for slot in 0..d {
                sum_a += self.out[token * d + slot] * left.state[slot];
                sum_b += self.out_b[token * d + slot] * (-right.state[slot]);
            }
            logits_a[token] += sum_a;
            logits_b[token] += sum_b;
        }
        (left, right, logits_a, logits_b)
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let depth: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(1);
    let d: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(32);
    let steps: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let lambda: f32 = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(1.0);
    let gap = 8usize;
    let width = 16usize;

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);

    let mut seed = 12345u64;
    let left = Side::new(d, depth, &mut seed);
    let right = Side::new(d, depth, &mut seed);
    let mut model = Model {
        embed: fill(&mut seed, 256 * d, 0.08),
        left,
        right,
        out: fill(&mut seed, 256 * d, 0.08),
        out_b: fill(&mut seed, 256 * d, 0.08),
        bias: vec![0f32; 256],
    };

    // every tensor, in one list, so the update is one loop
    fn slots(model: &mut Model) -> Vec<&mut Vec<f32>> {
        let mut all: Vec<&mut Vec<f32>> = vec![&mut model.embed];
        for side in [&mut model.left, &mut model.right] {
            for matrix in side.stack.iter_mut() {
                all.push(matrix);
            }
            all.push(&mut side.wk);
            all.push(&mut side.wv);
            all.push(&mut side.query);
        }
        all.push(&mut model.out);
        all.push(&mut model.out_b);
        all.push(&mut model.bias);
        all
    }
    let sizes: Vec<usize> = slots(&mut model).iter().map(|t| t.len()).collect();
    let mut momentum: Vec<Vec<f32>> = sizes.iter().map(|s| vec![0f32; *s]).collect();
    let mut velocity: Vec<Vec<f32>> = sizes.iter().map(|s| vec![0f32; *s]).collect();

    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let batch = 16usize;
    let started = std::time::Instant::now();
    for step in 1..=steps {
        let warmup = 100.0f32;
        let lr = 3e-3 * if (step as f32) < warmup { step as f32 / warmup } else { 0.5 * (1.0 + ((step as f32 - warmup) / (steps as f32) * std::f32::consts::PI).cos()) }.max(0.05);
        let mut grads: Vec<Vec<f32>> = sizes.iter().map(|s| vec![0f32; *s]).collect();
        for _ in 0..batch {
            let start = (next() as usize) % (train.len() - width - 1);
            let window = &train[start..start + width];
            let target = usize::from(window[gap]);
            let (left, right, logits_a, logits_b) = model.forward(window, gap, d);
            let prob_a = softmax(&logits_a);
            let prob_b = softmax(&logits_b);
            let scale = 1.0 / batch as f32;
            let mut da = vec![0f32; d];
            let mut db = vec![0f32; d];
            for slot in 0..d {
                let residual = 2.0 * lambda * (left.state[slot] + right.state[slot]) * scale;
                da[slot] += residual;
                db[slot] += residual;
            }
            let mut dlogits_a = prob_a;
            dlogits_a[target] -= 1.0;
            let mut dlogits_b = prob_b;
            dlogits_b[target] -= 1.0;
            // the output matrices, then the state each side gives them
            let embed_len = grads[0].len();
            let out_at = grads.len() - 3;
            for token in 0..256 {
                let g = dlogits_a[token] * scale;
                grads[out_at + 2][token] += g;
                for slot in 0..d {
                    grads[out_at][token * d + slot] += g * left.state[slot];
                    da[slot] += g * model.out[token * d + slot];
                }
                let g = dlogits_b[token] * scale;
                grads[out_at + 2][token] += g;
                for slot in 0..d {
                    grads[out_at + 1][token * d + slot] += g * (-right.state[slot]);
                    db[slot] -= g * model.out_b[token * d + slot];
                }
            }
            let _ = embed_len;
            for (side_at, gradient, cache, tokens) in [
                (1usize, &da, &left, window[..gap].to_vec()),
                (1 + 3 + depth, &db, &right, {
                    let mut reversed: Vec<u8> = window[gap + 1..].to_vec();
                    reversed.reverse();
                    reversed
                }),
            ] {
                // back through the stack
                let mut carried = gradient.clone();
                for level in (0..depth).rev() {
                    let input = &cache.levels[level];
                    let output = if level + 1 < depth { &cache.levels[level + 1] } else { &cache.state };
                    let mut before = vec![0f32; d];
                    for row in 0..d {
                        let g = if output[row] > 0.0 { carried[row] } else { 0.0 };
                        if g == 0.0 {
                            continue;
                        }
                        for col in 0..d {
                            grads[side_at + level][row * d + col] += g * input[col];
                            before[col] += g * model.side_matrix(side_at, level, row, col, d);
                        }
                    }
                    carried = before;
                }
                // back through the attention
                let scale_attention = 1.0 / (d as f32).sqrt();
                let mut dvalues: Vec<Vec<f32>> = cache.values.iter().map(|_| vec![0f32; d]).collect();
                let mut dweights = vec![0f32; cache.weights.len()];
                for (slot, weight) in cache.weights.iter().enumerate() {
                    for row in 0..d {
                        dvalues[slot][row] += weight * carried[row];
                        dweights[slot] += carried[row] * cache.values[slot][row];
                    }
                }
                let weighted: f32 = cache.weights.iter().zip(dweights.iter()).map(|(a, b)| a * b).sum();
                let dquery_at = side_at + depth + 2;
                for slot in 0..cache.weights.len() {
                    let ds = cache.weights[slot] * (dweights[slot] - weighted) * scale_attention;
                    for (row, key) in cache.keys[slot].iter().enumerate().take(d) {
                        grads[dquery_at][row] += ds * key;
                    }
                    let mut dkey = vec![0f32; d];
                    for (row, slot_value) in dkey.iter_mut().enumerate() {
                        *slot_value = ds * model.side_query(side_at, depth, row);
                    }
                    let mut dembedding = vec![0f32; d];
                    for row in 0..d {
                        let gv = dvalues[slot][row];
                        let gk = dkey[row];
                        for col in 0..d {
                            grads[side_at + depth][row * d + col] += gv * cache.embeddings[slot][col];
                            dembedding[col] += gv * model.side_wv(side_at, depth, row, col, d);
                            grads[side_at + depth + 1][row * d + col] += gk * cache.embeddings[slot][col];
                            dembedding[col] += gk * model.side_wk(side_at, depth, row, col, d);
                        }
                    }
                    let token = usize::from(tokens[slot]);
                    for col in 0..d {
                        if model.embed[token * d + col] > 0.0 {
                            grads[0][token * d + col] += dembedding[col];
                        }
                    }
                }
            }
        }
        let (b1, b2, eps) = (0.9f32, 0.999f32, 1e-8f32);
        let c1 = 1.0 - b1.powi(step as i32);
        let c2 = 1.0 - b2.powi(step as i32);
        for (slot, tensor) in slots(&mut model).iter_mut().enumerate() {
            for i in 0..tensor.len() {
                momentum[slot][i] = b1 * momentum[slot][i] + (1.0 - b1) * grads[slot][i];
                velocity[slot][i] = b2 * velocity[slot][i] + (1.0 - b2) * grads[slot][i] * grads[slot][i];
                tensor[i] -= lr * (momentum[slot][i] / c1) / ((velocity[slot][i] / c2).sqrt() + eps);
            }
        }
    }
    let trained = started.elapsed().as_secs_f64();

    let mut right_a = 0usize;
    let mut right_b = 0usize;
    let mut agree = 0usize;
    let mut asked = 0usize;
    let mut right_closed = 0usize;
    let mut closed_live = 0usize;
    let mut closed_live_wrong = 0usize;
    let mut residual = 0f64;
    let mut spread_a = 0f64;
    let mut spread_b = 0f64;
    for start in 0..test.len().saturating_sub(width + 1) {
        let window = &test[start..start + width];
        let target = usize::from(window[gap]);
        let (left, right, logits_a, logits_b) = model.forward(window, gap, d);
        let prob_a = softmax(&logits_a);
        let prob_b = softmax(&logits_b);
        let mut best_a = 0usize;
        let mut best_b = 0usize;
        for token in 1..256 {
            if prob_a[token] > prob_a[best_a] {
                best_a = token;
            }
            if prob_b[token] > prob_b[best_b] {
                best_b = token;
            }
        }
        if best_a == target {
            right_a += 1;
        }
        if best_b == target {
            right_b += 1;
        }
        if best_a == best_b {
            agree += 1;
        }
        // the identity applied at inference: the two sides are added and the relation is read
        // from their sum, so a side that disagrees pulls the answer back
        let mut best_closed = 0usize;
        for token in 1..256 {
            if prob_a[token] + prob_b[token] > prob_a[best_closed] + prob_b[best_closed] {
                best_closed = token;
            }
        }
        if best_closed == target {
            right_closed += 1;
        }
        residual += left.state.iter().zip(right.state.iter()).map(|(x, y)| f64::from(x + y) * f64::from(x + y)).sum::<f64>();
        let mean_a: f32 = left.state.iter().sum::<f32>() / d as f32;
        let mean_b: f32 = right.state.iter().sum::<f32>() / d as f32;
        let here_a = f64::from(left.state.iter().map(|v| (v - mean_a) * (v - mean_a)).sum::<f32>() / d as f32);
        let here_b = f64::from(right.state.iter().map(|v| (v - mean_b) * (v - mean_b)).sum::<f32>() / d as f32);
        spread_a += here_a;
        spread_b += here_b;
        let here = left.state.iter().zip(right.state.iter()).map(|(x, y)| f64::from(x + y) * f64::from(x + y)).sum::<f64>();
        if here < 1.0 && here_a.min(here_b) > 0.1 {
            closed_live += 1;
            if best_closed != target {
                closed_live_wrong += 1;
            }
        }
        asked += 1;
    }
    println!("RESULT|attention|depth {depth}|d {d}|{steps} steps|lambda {lambda}|left {:.2}%|right {:.2}%|closed {:.2}%|agree {:.2}%|residual {:.4}|spread {:.4}/{:.4}|closed live {:.2}%|of them wrong {:.2}%|{trained:.0}s",
        100.0 * right_a as f64 / asked as f64,
        100.0 * right_b as f64 / asked as f64,
        100.0 * right_closed as f64 / asked as f64,
        100.0 * agree as f64 / asked as f64,
        residual / asked as f64,
        spread_a / asked as f64,
        spread_b / asked as f64,
        100.0 * closed_live as f64 / asked as f64,
        100.0 * closed_live_wrong as f64 / closed_live.max(1) as f64);
}

impl Model {
    fn side_matrix(&self, at: usize, level: usize, row: usize, col: usize, d: usize) -> f32 {
        let side = if at == 1 { &self.left } else { &self.right };
        side.stack[level][row * d + col]
    }
    fn side_wk(&self, at: usize, depth: usize, row: usize, col: usize, d: usize) -> f32 {
        let side = if at == 1 { &self.left } else { &self.right };
        let _ = depth;
        side.wk[row * d + col]
    }
    fn side_wv(&self, at: usize, depth: usize, row: usize, col: usize, d: usize) -> f32 {
        let side = if at == 1 { &self.left } else { &self.right };
        let _ = depth;
        side.wv[row * d + col]
    }
    fn side_query(&self, at: usize, depth: usize, row: usize) -> f32 {
        let side = if at == 1 { &self.left } else { &self.right };
        let _ = depth;
        side.query[row]
    }
}
