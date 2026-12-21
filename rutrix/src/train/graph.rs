//! Reverse-mode autograd over a per-step tape. Row-major 2D tensors only.
//!
//! One `Tape` is built per training step: leaf nodes wrap clones of the current
//! parameter values, ops append nodes in topological order, `backward` walks the
//! tape in reverse, and the tape is then dropped. Peak memory is one step's
//! activations. Matmuls go through rutrix's blocked kernels (AVX2 when present).

use crate::gemm;

pub type V = usize;

enum Op {
    Leaf,
    MatMul { a: V, b: V },
    AddBias { x: V, b: V },
    Relu { x: V },
    Add { a: V, b: V },
    SoftmaxCe { logits: V, targets: Vec<u32> },
    SoftmaxRows { x: V },
}

pub struct Tape {
    vals: Vec<Vec<f32>>,
    rows: Vec<usize>,
    cols: Vec<usize>,
    grads: Vec<Option<Vec<f32>>>,
    ops: Vec<Op>,
    threads: usize,
}

fn matmul(a: &[f32], b: &[f32], c: &mut [f32], m: usize, k: usize, n: usize, threads: usize) {
    if gemm::avx2_available() {
        gemm::sgemm_blocked_avx2(a, b, c, m, k, n, threads);
    } else {
        gemm::sgemm_blocked_scalar(a, b, c, m, k, n, threads);
    }
}

fn transpose(x: &[f32], r: usize, c: usize) -> Vec<f32> {
    let mut t = vec![0.0; r * c];
    for i in 0..r {
        for j in 0..c {
            t[j * r + i] = x[i * c + j];
        }
    }
    t
}

impl Tape {
    pub fn new(threads: usize) -> Self {
        Tape { vals: vec![], rows: vec![], cols: vec![], grads: vec![], ops: vec![], threads }
    }

    fn push(&mut self, val: Vec<f32>, rows: usize, cols: usize, op: Op) -> V {
        assert_eq!(val.len(), rows * cols);
        let id = self.vals.len();
        self.vals.push(val);
        self.rows.push(rows);
        self.cols.push(cols);
        self.grads.push(None);
        self.ops.push(op);
        id
    }

    pub fn leaf(&mut self, val: Vec<f32>, rows: usize, cols: usize) -> V {
        self.push(val, rows, cols, Op::Leaf)
    }

    /// C[m x n] = A[m x k] * B[k x n]
    pub fn matmul(&mut self, a: V, b: V) -> V {
        let (m, k) = (self.rows[a], self.cols[a]);
        assert_eq!(self.rows[b], k, "matmul inner dims");
        let n = self.cols[b];
        let mut c = vec![0.0; m * n];
        matmul(&self.vals[a], &self.vals[b], &mut c, m, k, n, self.threads);
        self.push(c, m, n, Op::MatMul { a, b })
    }

    /// x[r x c] + b[1 x c] broadcast over rows.
    pub fn add_bias(&mut self, x: V, b: V) -> V {
        let (r, c) = (self.rows[x], self.cols[x]);
        assert_eq!((self.rows[b], self.cols[b]), (1, c));
        let xv = &self.vals[x];
        let bv = &self.vals[b];
        let mut out = vec![0.0; r * c];
        for i in 0..r {
            for j in 0..c {
                out[i * c + j] = xv[i * c + j] + bv[j];
            }
        }
        self.push(out, r, c, Op::AddBias { x, b })
    }

    pub fn relu(&mut self, x: V) -> V {
        let out: Vec<f32> = self.vals[x].iter().map(|&v| v.max(0.0)).collect();
        let (r, c) = (self.rows[x], self.cols[x]);
        self.push(out, r, c, Op::Relu { x })
    }

    pub fn add(&mut self, a: V, b: V) -> V {
        assert_eq!((self.rows[a], self.cols[a]), (self.rows[b], self.cols[b]));
        let out: Vec<f32> = self.vals[a].iter().zip(&self.vals[b]).map(|(x, y)| x + y).collect();
        let (r, c) = (self.rows[a], self.cols[a]);
        self.push(out, r, c, Op::Add { a, b })
    }

    /// Mean softmax cross-entropy over a batch of rows. targets[r] in [0, cols).
    pub fn softmax_ce(&mut self, logits: V, targets: &[u32]) -> V {
        let (bsz, cnum) = (self.rows[logits], self.cols[logits]);
        assert!(bsz > 0 && cnum > 0, "softmax_ce needs a non-empty batch (got {bsz}x{cnum})");
        assert_eq!(targets.len(), bsz);
        let lv = &self.vals[logits];
        let mut loss = 0.0f64;
        for r in 0..bsz {
            let row = &lv[r * cnum..(r + 1) * cnum];
            let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let mut sum = 0.0f32;
            for &v in row {
                sum += (v - mx).exp();
            }
            let t = targets[r] as usize;
            assert!(t < cnum);
            loss += (sum.ln() - (row[t] - mx)) as f64;
        }
        let loss = (loss / bsz as f64) as f32;
        self.push(vec![loss], 1, 1, Op::SoftmaxCe { logits, targets: targets.to_vec() })
    }

    /// Row-wise softmax over the columns of a `r x c` tensor: each row sums to 1.
    /// Used for a mixture-of-experts gate.
    pub fn softmax_rows(&mut self, x: V) -> V {
        let (r, c) = (self.rows[x], self.cols[x]);
        assert!(r > 0 && c > 0, "softmax_rows needs a non-empty batch (got {r}x{c})");
        let xv = &self.vals[x];
        let mut out = vec![0.0; r * c];
        for i in 0..r {
            let row = &xv[i * c..(i + 1) * c];
            let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let mut sum = 0.0f32;
            for &v in row {
                sum += (v - mx).exp();
            }
            for j in 0..c {
                out[i * c + j] = (row[j] - mx).exp() / sum;
            }
        }
        self.push(out, r, c, Op::SoftmaxRows { x })
    }

    pub fn value(&self, v: V) -> &[f32] {
        &self.vals[v]
    }

    pub fn shape(&self, v: V) -> (usize, usize) {
        (self.rows[v], self.cols[v])
    }

    fn add_grad(&mut self, v: V, g: Vec<f32>) {
        match &mut self.grads[v] {
            Some(acc) => acc.iter_mut().zip(g).for_each(|(a, b)| *a += b),
            none @ None => *none = Some(g),
        }
    }

    /// Gradients of `loss` (must be 1x1) w.r.t. every earlier node.
    pub fn backward(&mut self, loss: V) {
        self.backward_with(loss, 1.0);
    }

    /// [`Tape::backward`] seeded with `dL/dloss = g0`. Every call site passes 1.0
    /// (`backward`), but the seed is what makes a scaled loss scale the parameter
    /// gradients, so it is threaded through instead of being assumed.
    ///
    /// Idempotent: the gradient slots are cleared first, so calling it twice gives
    /// the same gradients instead of doubling them.
    pub fn backward_with(&mut self, loss: V, g0: f32) {
        assert_eq!(self.vals[loss].len(), 1, "backward from a scalar");
        for g in self.grads.iter_mut() {
            *g = None;
        }
        self.grads[loss] = Some(vec![g0]);
        for v in (0..=loss).rev() {
            let g = match self.grads[v].take() {
                Some(g) => g,
                None => continue,
            };
            // Compute this op's input gradients with only immutable borrows,
            // then accumulate them after the match.
            let mut outs: Vec<(V, Vec<f32>)> = Vec::new();
            match &self.ops[v] {
                Op::Leaf => {}
                Op::MatMul { a, b } => {
                    let (a, b) = (*a, *b);
                    let (m, k) = (self.rows[a], self.cols[a]);
                    let n = self.cols[b];
                    // dA = dC @ B^T
                    let bt = transpose(&self.vals[b], k, n);
                    let mut da = vec![0.0; m * k];
                    matmul(&g, &bt, &mut da, m, n, k, self.threads);
                    outs.push((a, da));
                    // dB = A^T @ dC
                    let at = transpose(&self.vals[a], m, k);
                    let mut db = vec![0.0; k * n];
                    matmul(&at, &g, &mut db, k, m, n, self.threads);
                    outs.push((b, db));
                }
                Op::AddBias { x, b } => {
                    let (x, b) = (*x, *b);
                    let (r, c) = (self.rows[x], self.cols[x]);
                    let mut gb = vec![0.0; c];
                    for i in 0..r {
                        for j in 0..c {
                            gb[j] += g[i * c + j];
                        }
                    }
                    outs.push((x, g.clone()));
                    outs.push((b, gb));
                }
                Op::Relu { x } => {
                    let x = *x;
                    let gx: Vec<f32> = g
                        .iter()
                        .zip(&self.vals[x])
                        .map(|(gg, xx)| if *xx > 0.0 { *gg } else { 0.0 })
                        .collect();
                    outs.push((x, gx));
                }
                Op::Add { a, b } => {
                    let (a, b) = (*a, *b);
                    outs.push((a, g.clone()));
                    outs.push((b, g.clone()));
                }
                Op::SoftmaxCe { logits, targets } => {
                    let logits = *logits;
                    let (bsz, cnum) = (self.rows[logits], self.cols[logits]);
                    let lv = &self.vals[logits];
                    // dL/dlogits = g0 * (softmax - onehot) / bsz: the seed matters,
                    // without it a scaled loss left every parameter gradient unscaled.
                    let g0 = g[0];
                    let mut dl = vec![0.0; bsz * cnum];
                    for r in 0..bsz {
                        let row = &lv[r * cnum..(r + 1) * cnum];
                        let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
                        let mut sum = 0.0f32;
                        for &v in row {
                            sum += (v - mx).exp();
                        }
                        for c in 0..cnum {
                            let mut d = (row[c] - mx).exp() / sum;
                            if c == targets[r] as usize {
                                d -= 1.0;
                            }
                            dl[r * cnum + c] = g0 * d / bsz as f32;
                        }
                    }
                    outs.push((logits, dl));
                }
                Op::SoftmaxRows { x } => {
                    let x = *x;
                    let (r, c) = (self.rows[x], self.cols[x]);
                    let sv = &self.vals[v]; // this op's own value is the softmax output
                    let mut dx = vec![0.0; r * c];
                    for i in 0..r {
                        let mut dot = 0.0;
                        for j in 0..c {
                            dot += g[i * c + j] * sv[i * c + j];
                        }
                        for j in 0..c {
                            dx[i * c + j] = sv[i * c + j] * (g[i * c + j] - dot);
                        }
                    }
                    outs.push((x, dx));
                }
            }
            for (dst, gg) in outs {
                self.add_grad(dst, gg);
            }
            // Keep this node's grad readable via grad() after backward():
            // take() above consumed the slot, so put the value back. (ops only
            // reference earlier nodes, so this slot is never accumulated into.)
            self.grads[v] = Some(g);
        }
    }

    /// Gradient accumulated at node `v`. Panics if `backward` has not run or
    /// `v` does not affect the loss.
    pub fn grad(&self, v: V) -> &[f32] {
        self.grads[v].as_deref().expect("no grad at node")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One matmul + softmax-CE step over 2 rows, returning the tape and the loss node.
    fn tiny_step() -> (Tape, V, V) {
        let mut t = Tape::new(1);
        let x = t.leaf(vec![1.0, 2.0, -1.0, 0.5], 2, 2);
        let w = t.leaf(vec![0.5, -0.5, 0.25, 1.0], 2, 2);
        let z = t.matmul(x, w);
        let loss = t.softmax_ce(z, &[0, 1]);
        (t, loss, w)
    }

    #[test]
    fn backward_is_idempotent() {
        let (mut t, loss, w) = tiny_step();
        t.backward(loss);
        let once: Vec<f32> = t.grad(w).to_vec();
        t.backward(loss);
        let twice: Vec<f32> = t.grad(w).to_vec();
        assert_eq!(once, twice, "a second backward() doubled the leaf gradients");
    }

    #[test]
    fn the_incoming_gradient_scales_every_parameter_gradient() {
        let (mut t, loss, w) = tiny_step();
        t.backward_with(loss, 1.0);
        let g1: Vec<f32> = t.grad(w).to_vec();
        let (mut t2, loss2, w2) = tiny_step();
        t2.backward_with(loss2, 3.0);
        let g3: Vec<f32> = t2.grad(w2).to_vec();
        for (a, b) in g1.iter().zip(&g3) {
            assert!((3.0 * a - b).abs() <= 1e-6 * b.abs().max(1.0), "{a} vs {b}");
        }
    }

    #[test]
    #[should_panic(expected = "non-empty batch")]
    fn empty_batch_is_refused() {
        let mut t = Tape::new(1);
        let z = t.leaf(Vec::new(), 0, 4);
        let _ = t.softmax_ce(z, &[]);
    }

    #[test]
    fn gradient_checks_still_hold() {
        // The g0 change must not move the ordinary gradient: compare against the
        // finite-difference gradient of the same scalar loss.
        let (mut t, loss, w) = tiny_step();
        let base = t.value(loss)[0];
        t.backward(loss);
        let gw: Vec<f32> = t.grad(w).to_vec();
        let eps = 1e-3f32;
        for i in 0..gw.len() {
            let mut hi = vec![0.5, -0.5, 0.25, 1.0];
            hi[i] += eps;
            let mut lo = vec![0.5, -0.5, 0.25, 1.0];
            lo[i] -= eps;
            let fd = (loss_with(&hi) - loss_with(&lo)) / (2.0 * eps);
            assert!(
                (gw[i] - fd).abs() <= 2e-2 * fd.abs().max(1.0),
                "d/dw[{i}]: analytic {} vs finite difference {fd} (loss {base})",
                gw[i]
            );
        }
    }

    fn loss_with(w: &[f32]) -> f32 {
        let mut t = Tape::new(1);
        let x = t.leaf(vec![1.0, 2.0, -1.0, 0.5], 2, 2);
        let wv = t.leaf(w.to_vec(), 2, 2);
        let z = t.matmul(x, wv);
        let loss = t.softmax_ce(z, &[0, 1]);
        t.value(loss)[0]
    }
}
