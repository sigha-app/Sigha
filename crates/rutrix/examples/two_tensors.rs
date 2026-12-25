//! Two tensors, one a side: the left contracts the text before the gap, the right the text after
//! it, and the identity says the two must be each other's negative.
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

struct Model {
    embed: Vec<f32>,
    left: Vec<Vec<f32>>,
    right: Vec<Vec<f32>>,
    out: Vec<f32>,
    out_b: Vec<f32>,
    bias: Vec<f32>,
}

struct Cache {
    left_steps: Vec<Vec<f32>>,
    right_steps: Vec<Vec<f32>>,
    a: Vec<f32>,
    b: Vec<f32>,
    prob_a: Vec<f32>,
    prob_b: Vec<f32>,
}

fn softmax(logits: &[f32]) -> Vec<f32> {
    let top = logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
    let exp: Vec<f32> = logits.iter().map(|v| (v - top).exp()).collect();
    let total: f32 = exp.iter().sum();
    exp.iter().map(|e| e / total).collect()
}

impl Model {
    fn new(d: usize, depth: usize, seed: u64) -> Self {
        let mut seed = seed;
        let scale = 0.08f32;
        let left = (0..depth).map(|_| fill(&mut seed, d * d, scale)).collect();
        let right = (0..depth).map(|_| fill(&mut seed, d * d, scale)).collect();
        Self {
            embed: fill(&mut seed, 256 * d, 0.08),
            left,
            right,
            out: fill(&mut seed, 256 * d, scale),
            out_b: fill(&mut seed, 256 * d, scale),
            bias: vec![0f32; 256],
        }
    }

    /// Sum one side of the gap into a state, then carry it through its stack.
    fn side(&self, stack: &[Vec<f32>], tokens: &[u8], d: usize, steps: &mut Vec<Vec<f32>>) -> Vec<f32> {
        let mut state = vec![0f32; d];
        for token in tokens {
            for slot in 0..d {
                let value = self.embed[usize::from(*token) * d + slot];
                state[slot] += if value > 0.0 { value } else { 0.0 };
            }
        }
        steps.clear();
        for matrix in stack {
            let mut next = vec![0f32; d];
            for row in 0..d {
                let mut sum = 0f32;
                for col in 0..d {
                    sum += matrix[row * d + col] * state[col];
                }
                next[row] = if sum > 0.0 { sum } else { 0.0 };
            }
            steps.push(state.clone());
            state = next;
        }
        state
    }

    fn forward(&self, window: &[u8], gap: usize, d: usize) -> Cache {
        let mut left_steps = Vec::new();
        let mut right_steps = Vec::new();
        let a = self.side(&self.left, &window[..gap], d, &mut left_steps);
        let b = self.side(&self.right, &window[gap + 1..], d, &mut right_steps);
        let mut logits_a = self.bias.clone();
        let mut logits_b = self.bias.clone();
        for token in 0..256 {
            let mut sum_a = 0f32;
            let mut sum_b = 0f32;
            for slot in 0..d {
                sum_a += self.out[token * d + slot] * a[slot];
                sum_b += self.out_b[token * d + slot] * (-b[slot]);
            }
            logits_a[token] += sum_a;
            logits_b[token] += sum_b;
        }
        Cache { left_steps, right_steps, a, b, prob_a: softmax(&logits_a), prob_b: softmax(&logits_b) }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let depth: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(1);
    let d: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(32);
    let steps: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let lambda: f32 = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(1.0);
    let mu: f32 = args.get(5).and_then(|a| a.parse().ok()).unwrap_or(0.0);
    let floor = 0.5f32;
    let gap = 8usize;
    let width = 16usize;

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);

    let mut model = Model::new(d, depth, 12345);
    let mut momentum: Vec<Vec<f32>> = Vec::new();
    let mut velocity: Vec<Vec<f32>> = Vec::new();
    let sizes: Vec<usize> = std::iter::once(model.embed.len())
        .chain(model.left.iter().map(|m| m.len()))
        .chain(model.right.iter().map(|m| m.len()))
        .chain(std::iter::once(model.out.len()))
        .chain(std::iter::once(model.out_b.len()))
        .chain(std::iter::once(model.bias.len()))
        .collect();
    for size in &sizes {
        momentum.push(vec![0f32; *size]);
        velocity.push(vec![0f32; *size]);
    }
    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let started = std::time::Instant::now();
    let batch = 16usize;
    for step in 1..=steps {
        let warmup = 100.0f32;
        let lr = 3e-3 * if (step as f32) < warmup { step as f32 / warmup } else { 0.5 * (1.0 + ((step as f32 - warmup) / (steps as f32) * std::f32::consts::PI).cos()) }.max(0.05);
        let mut g_embed = vec![0f32; model.embed.len()];
        let mut g_left: Vec<Vec<f32>> = model.left.iter().map(|m| vec![0f32; m.len()]).collect();
        let mut g_right: Vec<Vec<f32>> = model.right.iter().map(|m| vec![0f32; m.len()]).collect();
        let mut g_out = vec![0f32; model.out.len()];
        let mut g_out_b = vec![0f32; model.out_b.len()];
        let mut g_bias = vec![0f32; 256];
        for _ in 0..batch {
            let start = (next() as usize) % (train.len() - width - 1);
            let window = &train[start..start + width];
            let target = usize::from(window[gap]);
            let cache = model.forward(window, gap, d);
            let scale = 1.0 / batch as f32;
            // the two answer losses, and the identity between the sides
            let mut da = vec![0f32; d];
            let mut db = vec![0f32; d];
            for slot in 0..d {
                let residual = 2.0 * lambda * (cache.a[slot] + cache.b[slot]);
                da[slot] += residual * scale;
                db[slot] += residual * scale;
            }
            // a floor under the spread of each side, so a constant side is not a solution
            for (state_of, gradient) in [(&cache.a, &mut da), (&cache.b, &mut db)] {
                let mean: f32 = state_of.iter().sum::<f32>() / d as f32;
                let spread: f32 = state_of.iter().map(|v| (v - mean) * (v - mean)).sum::<f32>() / d as f32;
                if spread < floor {
                    let push = -2.0 * mu * (floor - spread) * scale;
                    for slot in 0..d {
                        gradient[slot] += push * 2.0 * (state_of[slot] - mean) / d as f32;
                    }
                }
            }
            let mut dlogits_a = cache.prob_a.clone();
            dlogits_a[target] -= 1.0;
            let mut dlogits_b = cache.prob_b.clone();
            dlogits_b[target] -= 1.0;
            for token in 0..256 {
                let g = dlogits_a[token] * scale;
                g_bias[token] += g;
                for slot in 0..d {
                    g_out[token * d + slot] += g * cache.a[slot];
                    da[slot] += g * model.out[token * d + slot];
                }
                let g = dlogits_b[token] * scale;
                g_bias[token] += g;
                for slot in 0..d {
                    g_out_b[token * d + slot] += g * (-cache.b[slot]);
                    db[slot] -= g * model.out_b[token * d + slot];
                }
            }
            for (side, gradient, steps_of, stack) in [
                (0usize, &da, &cache.left_steps, &model.left),
                (1usize, &db, &cache.right_steps, &model.right),
            ] {
                let final_state: &Vec<f32> = if side == 0 { &cache.a } else { &cache.b };
                let mut carried = gradient.clone();
                for level in (0..stack.len()).rev() {
                    let input = &steps_of[level];
                    let mut before = vec![0f32; d];
                    for row in 0..d {
                        // the relu at this level, read from that level's own output
                        let active = if level + 1 < stack.len() {
                            if steps_of[level + 1][row] > 0.0 { 1.0 } else { 0.0 }
                        } else if final_state[row] > 0.0 {
                            1.0
                        } else {
                            0.0
                        };
                        let g = carried[row] * active;
                        if g == 0.0 {
                            continue;
                        }
                        let target_stack = if side == 0 { &mut g_left } else { &mut g_right };
                        for col in 0..d {
                            target_stack[level][row * d + col] += g * input[col];
                            before[col] += g * stack[level][row * d + col];
                        }
                    }
                    carried = before;
                }
                let tokens: &[u8] = if side == 0 { &window[..gap] } else { &window[gap + 1..] };
                for slot in 0..d {
                    if carried[slot] == 0.0 {
                        continue;
                    }
                    for token in tokens {
                        // the relu is on each embedding, not on their sum
                        let value = model.embed[usize::from(*token) * d + slot];
                        if value > 0.0 {
                            g_embed[usize::from(*token) * d + slot] += carried[slot];
                        }
                    }
                }
            }
        }
        let mut tensors: Vec<(&mut Vec<f32>, &Vec<f32>)> = vec![(&mut model.embed, &g_embed)];
        for (index, matrix) in model.left.iter_mut().enumerate() {
            tensors.push((matrix, &g_left[index]));
        }
        for (index, matrix) in model.right.iter_mut().enumerate() {
            tensors.push((matrix, &g_right[index]));
        }
        tensors.push((&mut model.out, &g_out));
        tensors.push((&mut model.out_b, &g_out_b));
        tensors.push((&mut model.bias, &g_bias));
        let (b1, b2, eps) = (0.9f32, 0.999f32, 1e-8f32);
        let c1 = 1.0 - b1.powi(step as i32);
        let c2 = 1.0 - b2.powi(step as i32);
        for (slot, (tensor, gradient)) in tensors.iter_mut().enumerate() {
            for i in 0..tensor.len() {
                momentum[slot][i] = b1 * momentum[slot][i] + (1.0 - b1) * gradient[i];
                velocity[slot][i] = b2 * velocity[slot][i] + (1.0 - b2) * gradient[i] * gradient[i];
                tensor[i] -= lr * (momentum[slot][i] / c1) / ((velocity[slot][i] / c2).sqrt() + eps);
            }
        }
    }
    let trained = started.elapsed().as_secs_f64();

    // unseen text: the two sides, their agreement, and the residual between them
    let mut right_a = 0usize;
    let mut right_b = 0usize;
    let mut agree = 0usize;
    let mut asked = 0usize;
    let mut residual = 0f64;
    let mut spread_a = 0f64;
    let mut spread_b = 0f64;
    for start in 0..test.len().saturating_sub(width + 1) {
        let window = &test[start..start + width];
        let target = usize::from(window[gap]);
        let cache = model.forward(window, gap, d);
        let mut best_a = 0usize;
        let mut best_b = 0usize;
        for token in 1..256 {
            if cache.prob_a[token] > cache.prob_a[best_a] {
                best_a = token;
            }
            if cache.prob_b[token] > cache.prob_b[best_b] {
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
        residual += cache.a.iter().zip(cache.b.iter()).map(|(x, y)| f64::from(x + y) * f64::from(x + y)).sum::<f64>();
        let mean_a: f32 = cache.a.iter().sum::<f32>() / d as f32;
        let mean_b: f32 = cache.b.iter().sum::<f32>() / d as f32;
        spread_a += f64::from(cache.a.iter().map(|v| (v - mean_a) * (v - mean_a)).sum::<f32>() / d as f32);
        spread_b += f64::from(cache.b.iter().map(|v| (v - mean_b) * (v - mean_b)).sum::<f32>() / d as f32);
        asked += 1;
    }
    println!("RESULT|depth {depth}|d {d}|{steps} steps|lambda {lambda}|mu {mu}|left {:.2}%|right {:.2}%|agree {:.2}%|residual {:.4}|spread {:.4}/{:.4}|{trained:.0}s",
        100.0 * right_a as f64 / asked as f64,
        100.0 * right_b as f64 / asked as f64,
        100.0 * agree as f64 / asked as f64,
        residual / asked as f64,
        spread_a / asked as f64,
        spread_b / asked as f64);
}
