//! A small byte-level language model: embedding, causal blocks, a tied head.
//!
//! Every op here already existed - `embedding`, `rmsnorm`, the causal `Attention`,
//! `Mlp` and `matmul_tb` for the head - so this module is the order they go in, the
//! list of parameters in that same order, and the loop that trains them.

use crate::train::graph::{Tape, V};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

/// Where a forward pass spends its time, in nanoseconds, by phase: embedding, rmsnorm,
/// attention, mlp, head.
///
/// The training forward is **one** path - the f32 tape, walked backwards - so a counter here
/// cannot mix two paths the way the decode-stage counters did before they were split by
/// `int_dots`. There is no second implementation of these matmuls to attribute time to.
///
/// A clock read per phase per forward is the whole cost: `Instant::now()` twice per block plus
/// five at the ends. It touches neither the tape nor the RNG, which is why the checkpoint a
/// run writes is byte-identical with the counters running and without them - measured by
/// comparing a 40-step checkpoint against the same run on the tree before this change.
static T_EMB: AtomicU64 = AtomicU64::new(0);
static T_NORM: AtomicU64 = AtomicU64::new(0);
static T_ATTN: AtomicU64 = AtomicU64::new(0);
static T_MLP: AtomicU64 = AtomicU64::new(0);
static T_HEAD: AtomicU64 = AtomicU64::new(0);

fn phases() -> [&'static AtomicU64; 5] {
    [&T_EMB, &T_NORM, &T_ATTN, &T_MLP, &T_HEAD]
}

/// Zero the five counters, so a run reports its own forward and not the process's.
pub fn reset_phases() {
    for c in phases() {
        c.store(0, Ordering::Relaxed);
    }
}

/// The five counters as milliseconds: embedding, norm, attention, mlp, head.
pub fn phases_ms() -> [f64; 5] {
    phases().map(|c| c.load(Ordering::Relaxed) as f64 / 1e6)
}
use crate::train::nn::{Attention, Mlp};
use crate::train::optim::Adam;
use crate::train::rng::Rng;

/// One transformer block: attention and a two-layer MLP, each behind its own norm and
/// each added back to the stream.
pub struct Block {
    pub attn: Attention,
    pub norm1: Vec<f32>,
    pub mlp: Mlp,
    pub norm2: Vec<f32>,
}

/// A resume checkpoint, whole: the model, its Adam state, the step it stopped at, and the
/// tokens it read. Four fields with no names in the type, so the name is here.
pub type Loaded = (Lm, Vec<(Vec<f32>, Vec<f32>)>, usize, u64);

/// One training step's inputs: the token windows, their labels, how many of them, and how
/// the step is run. A record, not a choice, so it is a struct and not an enum.
pub struct Step<'a> {
    /// `batch` windows of `ctx` tokens each, laid end to end
    pub x: &'a [u32],
    /// the next token after every position of `x`
    pub y: &'a [u32],
    pub batch: usize,
    pub threads: usize,
    /// `Some(c)` clips the global gradient norm to `c`; `None` is the step as it was
    pub clip: Option<f32>,
}

pub struct Lm {
    pub vocab: usize,
    pub d: usize,
    pub ctx: usize,
    pub table: Vec<f32>,
    pub pos: Vec<f32>,
    pub blocks: Vec<Block>,
    pub norm_f: Vec<f32>,
    pub eps: f32,
}

impl Lm {
    pub fn new(rng: &mut Rng, vocab: usize, d: usize, heads: usize, ctx: usize, blocks: usize) -> Lm {
        Lm::with_position(rng, vocab, d, heads, ctx, blocks, false)
    }

    /// `rope` replaces the learned positional table with a rotation inside attention,
    /// so the only difference between the two models is where the position enters.
    pub fn with_position(
        rng: &mut Rng,
        vocab: usize,
        d: usize,
        heads: usize,
        ctx: usize,
        blocks: usize,
        rope: bool,
    ) -> Lm {
        let table: Vec<f32> = (0..vocab * d).map(|_| rng.normal() * 0.02).collect();
        let pos: Vec<f32> = (0..ctx * d).map(|_| rng.normal() * 0.01).collect();
        let block = |rng: &mut Rng| Block {
            attn: {
                let attn = Attention::new(rng, d, heads);
                if rope {
                    attn.with_rope(ctx, 10000.0)
                } else {
                    attn
                }
            },
            norm1: vec![1.0; d],
            mlp: Mlp::new(rng, &[d, d * 4, d]),
            norm2: vec![1.0; d],
        };
        let blocks = (0..blocks).map(|_| block(rng)).collect();
        let pos = if rope { Vec::new() } else { pos };
        Lm { vocab, d, ctx, table, pos, blocks, norm_f: vec![1.0; d], eps: 1e-5 }
    }

    pub fn n_params(&self) -> usize {
        let mut n = self.table.len() + self.pos.len() + self.norm_f.len();
        for b in &self.blocks {
            n += b.attn.n_params() + b.mlp.n_params() + b.norm1.len() + b.norm2.len();
        }
        n
    }

    /// The parameter leaves, once per step, in the order [`Lm::params_mut`] hands the
    /// parameters back: table, pos, then per block `norm1, attn(w,b)*4, mlp(w,b)*2,
    /// norm2`, and `norm_f` last.
    pub fn leaves(&self, t: &mut Tape) -> Vec<V> {
        let mut params = vec![t.leaf(self.table.clone(), self.vocab, self.d)];
        if !self.pos.is_empty() {
            params.push(t.leaf(self.pos.clone(), self.ctx, self.d));
        }
        for b in &self.blocks {
            // The order the forward spends them: norm1, the attention's eight,
            // norm2, then the MLP's four.
            params.push(t.leaf(b.norm1.clone(), 1, self.d));
            for layer in [&b.attn.wq, &b.attn.wk, &b.attn.wv, &b.attn.wo] {
                params.push(t.leaf(layer.w.clone(), layer.fan_in, layer.fan_out));
                params.push(t.leaf(layer.b.clone(), 1, layer.fan_out));
            }
            params.push(t.leaf(b.norm2.clone(), 1, self.d));
            for layer in &b.mlp.layers {
                params.push(t.leaf(layer.w.clone(), layer.fan_in, layer.fan_out));
                params.push(t.leaf(layer.b.clone(), 1, layer.fan_out));
            }
        }
        params.push(t.leaf(self.norm_f.clone(), 1, self.d));
        params
    }

    /// One window of `ctx` ids through the model. `params` is [`Lm::leaves`]'s list, so
    /// the leaves are made once per step and every window shares them.
    ///
    /// The attention attends inside a window and never across windows: passing the
    /// whole batch as one sequence would build a `batch*ctx` square scores matrix and
    /// let one window see another, which is both wrong and quadratic in the batch.
    pub fn forward_with(&self, t: &mut Tape, params: &[V], ids: &[u32]) -> V {
        let rows = ids.len();
        let table = params[0];
        let mark = Instant::now();
        let mut h = t.embedding(table, ids);
        T_EMB.fetch_add(mark.elapsed().as_nanos() as u64, Ordering::Relaxed);
        let mut at = 1;
        if !self.pos.is_empty() {
            let pos = params[1];
            at = 2;
            let pos_ids: Vec<u32> = (0..rows).map(|i| (i % self.ctx) as u32).collect();
            let p = t.embedding(pos, &pos_ids);
            h = t.add(h, p);
        }
        for b in &self.blocks {
            let n1 = params[at];
            at += 1;
            let mark = Instant::now();
            let normed = t.rmsnorm(h, n1, self.eps);
            T_NORM.fetch_add(mark.elapsed().as_nanos() as u64, Ordering::Relaxed);
            let mut nodes: Vec<(V, V)> = Vec::new();
            let mark = Instant::now();
            let a = b.attn.forward_with(t, normed, params, at, &mut nodes);
            T_ATTN.fetch_add(mark.elapsed().as_nanos() as u64, Ordering::Relaxed);
            at += nodes.len() * 2;
            h = t.add(h, a);
            let n2 = params[at];
            at += 1;
            let mark = Instant::now();
            let normed = t.rmsnorm(h, n2, self.eps);
            T_NORM.fetch_add(mark.elapsed().as_nanos() as u64, Ordering::Relaxed);
            let mut nodes: Vec<(V, V)> = Vec::new();
            let mark = Instant::now();
            let m = b.mlp.forward_with(t, normed, params, at, &mut nodes);
            T_MLP.fetch_add(mark.elapsed().as_nanos() as u64, Ordering::Relaxed);
            at += nodes.len() * 2;
            h = t.add(h, m);
        }
        let nf = params[at];
        let mark = Instant::now();
        let h = t.rmsnorm(h, nf, self.eps);
        T_NORM.fetch_add(mark.elapsed().as_nanos() as u64, Ordering::Relaxed);
        let mark = Instant::now();
        let out = t.matmul_tb(h, table);
        T_HEAD.fetch_add(mark.elapsed().as_nanos() as u64, Ordering::Relaxed);
        out
    }

    /// The parameters in the order [`Lm::forward`] pushes them.
    pub fn params_mut(&mut self) -> Vec<&mut Vec<f32>> {
        let rope = self.pos.is_empty();
        let mut out: Vec<&mut Vec<f32>> = vec![&mut self.table];
        if !rope {
            out.push(&mut self.pos);
        }
        for b in self.blocks.iter_mut() {
            out.push(&mut b.norm1);
            for layer in [&mut b.attn.wq, &mut b.attn.wk, &mut b.attn.wv, &mut b.attn.wo] {
                out.push(&mut layer.w);
                out.push(&mut layer.b);
            }
            out.push(&mut b.norm2);
            for layer in b.mlp.layers.iter_mut() {
                out.push(&mut layer.w);
                out.push(&mut layer.b);
            }
        }
        out.push(&mut self.norm_f);
        out
    }

    /// One training step: leaves once, one cross-entropy per window, the mean of them,
    /// one backward, one Adam update. Returns the loss.
    pub fn step(
        &mut self,
        adam: &mut Adam,
        state: &mut [(Vec<f32>, Vec<f32>)],
        x: &[u32],
        y: &[u32],
        batch: usize,
        threads: usize,
    ) -> f64 {
        self.step_clipped(adam, state, Step { x, y, batch, threads, clip: None }).0
    }

    /// The same step, with the global gradient norm clipped before the update.
    ///
    /// The norm is the L2 over every gradient in the model, and it is returned as it was
    /// *before* any clipping: a run that clips has to be able to say what it clipped, or
    /// the number that made it clip is the one thing nobody wrote down. `clip` of `None`
    /// is the path this model trained on before the option existed, unchanged.
    pub fn step_clipped(
        &mut self,
        adam: &mut Adam,
        state: &mut [(Vec<f32>, Vec<f32>)],
        s: Step<'_>,
    ) -> (f64, f32) {
        let Step { x, y, batch, threads, clip } = s;
        let mut t = Tape::new(threads);
        let params = self.leaves(&mut t);
        let mut total: Option<V> = None;
        for w in 0..batch {
            let xs = &x[w * self.ctx..(w + 1) * self.ctx];
            let ys = &y[w * self.ctx..(w + 1) * self.ctx];
            let logits = self.forward_with(&mut t, &params, xs);
            let one = t.softmax_ce(logits, ys);
            total = Some(match total {
                Some(acc) => t.add(acc, one),
                None => one,
            });
        }
        let sum = total.expect("a batch of at least one window");
        let loss = t.scale(sum, 1.0 / batch as f32);
        t.backward(loss);
        adam.step();
        let grads: Vec<Vec<f32>> = params.iter().map(|&p| t.grad(p).to_vec()).collect();
        let norm = grads
            .iter()
            .flat_map(|g| g.iter())
            .map(|g| (*g as f64) * (*g as f64))
            .sum::<f64>()
            .sqrt() as f32;
        let scale = match clip {
            Some(c) if c > 0.0 && norm > c => c / norm,
            _ => 1.0,
        };
        if scale == 1.0 {
            for ((p, g), (m, v)) in self.params_mut().into_iter().zip(&grads).zip(state.iter_mut()) {
                adam.update(p, g, m, v);
            }
        } else {
            for ((p, g), (m, v)) in self.params_mut().into_iter().zip(&grads).zip(state.iter_mut()) {
                let clipped: Vec<f32> = g.iter().map(|g| g * scale).collect();
                adam.update(p, &clipped, m, v);
            }
        }
        (t.value(loss)[0] as f64, norm)
    }

    /// The loss with no gradient and no update, for the validation number.
    pub fn eval(&self, x: &[u32], y: &[u32], batch: usize, threads: usize) -> f64 {
        let mut t = Tape::new(threads);
        let params = self.leaves(&mut t);
        let mut sum = 0.0f64;
        for w in 0..batch {
            let xs = &x[w * self.ctx..(w + 1) * self.ctx];
            let ys = &y[w * self.ctx..(w + 1) * self.ctx];
            let logits = self.forward_with(&mut t, &params, xs);
            let loss = t.softmax_ce(logits, ys);
            sum += t.value(loss)[0] as f64;
        }
        sum / batch as f64
    }

    /// The logits at one position of a window, in the vocabulary's order.
    ///
    /// `ids` is the whole window the caller has; `pos` is the position it wants the
    /// distribution for, and the window is the last `ctx` ids ending at `pos`. The tape
    /// is the reference path on purpose: this is the function a measurement reads, and a
    /// measurement that reads the fast path is measuring the fast path.
    pub fn logits_at(&self, ids: &[u32], pos: usize) -> Vec<f32> {
        assert!(!ids.is_empty(), "logits_at: no ids");
        assert!(pos < ids.len(), "logits_at: position {pos} is outside the window");
        let start = (pos + 1).saturating_sub(self.ctx);
        let window = &ids[start..=pos];
        let at = pos - start;
        let mut t = Tape::new(1);
        let params = self.leaves(&mut t);
        let logits = self.forward_with(&mut t, &params, window);
        let row = t.value(logits);
        row[at * self.vocab..(at + 1) * self.vocab].to_vec()
    }

    /// `ln p(y | ids[..=pos])` - the number a likelihood is built out of.
    ///
    /// Without this the lane measured a proxy - the length of the shared prefix of two
    /// tactic names - which stays at zero for a model that emits bytes at 350 steps, and
    /// a proxy that cannot move is not a measurement. The log-softmax is written here
    /// rather than taken from a crate so the number is one subtraction and one sum from
    /// the row [`Lm::logits_at`] returns.
    pub fn token_logprob(&self, ids: &[u32], y: u32, pos: usize) -> f32 {
        let row = self.logits_at(ids, pos);
        assert!(
            (y as usize) < row.len(),
            "token_logprob: id {y} is outside the vocabulary of {}",
            row.len()
        );
        let max = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
        let sum: f32 = row.iter().map(|v| (v - max).exp()).sum();
        row[y as usize] - max - sum.ln()
    }

    /// Greedy or temperature sampling from `prompt`, `n` tokens.
    ///
    /// The window slides: every step feeds the last `ctx` tokens and samples from the
    /// distribution the model puts on the next one. Ids come back as ids - this used to
    /// push `next as u8`, which turned id 2000 into 208 in a vocabulary of 2233 and fed
    /// the wrong token back into the next step, silently. A vocabulary is not a byte.
    pub fn generate(&self, prompt: &[u32], n: usize, temperature: f32, rng: &mut Rng) -> Vec<u32> {
        let mut window: Vec<u32> = prompt.to_vec();
        let mut out: Vec<u32> = prompt.to_vec();
        for _ in 0..n {
            let start = window.len().saturating_sub(self.ctx);
            let ids = &window[start..];
            let rows = ids.len();
            let mut t = Tape::new(1);
            let params = self.leaves(&mut t);
            let logits = self.forward_with(&mut t, &params, ids);
            let vocab = self.vocab;
            let last = &t.value(logits)[(rows - 1) * vocab..rows * vocab];
            let next = if temperature <= 0.0 {
                let mut best = 0usize;
                for (i, &v) in last.iter().enumerate() {
                    if v > last[best] {
                        best = i;
                    }
                }
                best
            } else {
                let mx = last.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
                let mut probs: Vec<f32> = last.iter().map(|&v| ((v - mx) / temperature).exp()).collect();
                let total: f32 = probs.iter().sum();
                for p in probs.iter_mut() {
                    *p /= total;
                }
                let mut u = rng.f32();
                let mut pick = vocab - 1;
                for (i, &p) in probs.iter().enumerate() {
                    if u < p {
                        pick = i;
                        break;
                    }
                    u -= p;
                }
                pick
            };
            out.push(next as u32);
            window.push(next as u32);
        }
        out
    }
}

/// A checkpoint whose shape has a zero in it is refused, not loaded.
///
/// `BLOCKS=0` used to train a model with nothing in it, print a loss and write a checkpoint
/// carrying `heads = 0`; a reader that loaded that file scored a model that is not a model.
/// The refusal is here, where the file is read, so every caller gets it and not only the one
/// command that happened to write it.
fn refuse_empty_shape(vocab: usize, d: usize, ctx: usize, blocks: usize, heads: usize) -> std::io::Result<()> {
    let empty = [("vocab", vocab), ("d", d), ("ctx", ctx), ("blocks", blocks), ("heads", heads)];
    for (name, value) in empty {
        if value == 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("this checkpoint has {name} = 0, which is not a model"),
            ));
        }
    }
    Ok(())
}

/// The on-disk form of a model: a magic word, the shape, then every parameter as a
/// little-endian `f32` in [`Lm::params_mut`]'s order.
///
/// A text format was the other option and it loses the exact bits: the acceptance test
/// is that a reloaded model gives the same loss on the same batch, and `f32` printed to
/// a few decimals does not.
const MAGIC: &[u8; 4] = b"RLM1";
/// The resume form: the same weights, plus Adam's moments and the step counts.
const MAGIC2: &[u8; 4] = b"RLM2";
/// The same two forms, with one byte in the header saying whether the model carries a learned
/// positional table or a RoPE rotation. The old words do not say, so a reader of an `RLM1` or
/// `RLM2` file still has to be told; a file that does not say what is inside it makes every
/// reader guess, and a wrong guess is a model that runs and scores something else.
const MAGIC3: &[u8; 4] = b"RLM3";
const MAGIC4: &[u8; 4] = b"RLM4";

impl Lm {
    /// The parameters in the order [`Lm::forward`] spends them, read-only.
    pub fn params(&self) -> Vec<&Vec<f32>> {
        let mut out: Vec<&Vec<f32>> = vec![&self.table];
        if !self.pos.is_empty() {
            out.push(&self.pos);
        }
        for b in &self.blocks {
            out.push(&b.norm1);
            for layer in [&b.attn.wq, &b.attn.wk, &b.attn.wv, &b.attn.wo] {
                out.push(&layer.w);
                out.push(&layer.b);
            }
            out.push(&b.norm2);
            for layer in &b.mlp.layers {
                out.push(&layer.w);
                out.push(&layer.b);
            }
        }
        out.push(&self.norm_f);
        out
    }

    /// A checkpoint of either form: the weights alone (`RLM1`) or the resume form
    /// (`RLM2`), which carries the optimizer state as well.
    ///
    /// The form is read from the magic word and not by trying one loader and falling back
    /// to the other: a fallback hides the first loader's reason, and a file whose shape was
    /// wrong was reported as "this is a resume checkpoint, read it with `load_full`" - the
    /// second loader's objection - instead of "this checkpoint has blocks = 0".
    pub fn load_any(path: &str, rope: bool) -> std::io::Result<Lm> {
        use std::io::Read;
        let mut magic = [0u8; 4];
        std::fs::File::open(path)?.read_exact(&mut magic)?;
        if &magic == MAGIC || &magic == MAGIC3 {
            return Lm::load_with(path, rope);
        }
        if &magic == MAGIC2 || &magic == MAGIC4 {
            return Lm::load_full(path, rope).map(|(model, _, _, _)| model);
        }
        Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "not a rutrix checkpoint: the first four bytes are neither RLM1, RLM2, RLM3 nor RLM4",
        ))
    }

    pub fn save(&self, path: &str) -> std::io::Result<()> {
        use std::io::Write;
        let mut out = std::io::BufWriter::new(std::fs::File::create(path)?);
        out.write_all(MAGIC3)?;
        let heads = self.blocks.first().map(|b| b.attn.heads).unwrap_or(0);
        let shape = [self.vocab, self.d, self.ctx, self.blocks.len(), heads];
        // The five words below are `u32`, and the dimensions are `usize` read from the
        // command line: a dimension past `u32::MAX` would truncate here and `load` would
        // rebuild a smaller model from a file that looks fine. Refuse instead of cutting.
        for value in shape {
            assert!(
                u32::try_from(value).is_ok(),
                "the checkpoint stores each dimension as a u32, and {value} does not fit one"
            );
        }
        for value in shape {
            out.write_all(&(value as u32).to_le_bytes())?;
        }
        out.write_all(&[u8::from(self.pos.is_empty())])?;
        for p in self.params() {
            for value in p.iter() {
                out.write_all(&value.to_le_bytes())?;
            }
        }
        out.flush()
    }

    /// The whole training state: weights, Adam's two moments per parameter, the step
    /// count and Adam's update count. A run resumed from this continues the trajectory
    /// it stopped on instead of restarting the optimizer at step zero.
    pub fn save_full(
        &self,
        path: &str,
        state: &[(Vec<f32>, Vec<f32>)],
        step: usize,
        adam_t: u64,
    ) -> std::io::Result<()> {
        use std::io::Write;
        let mut out = std::io::BufWriter::new(std::fs::File::create(path)?);
        out.write_all(MAGIC4)?;
        let heads = self.blocks.first().map(|b| b.attn.heads).unwrap_or(0);
        let shape = [self.vocab, self.d, self.ctx, self.blocks.len(), heads];
        // The same guard `save` carries: a dimension past `u32::MAX` would truncate in the
        // cast below and `load_full` would rebuild a smaller model from a file that looks
        // fine. Refuse instead of cutting.
        for value in shape {
            assert!(
                u32::try_from(value).is_ok(),
                "the checkpoint stores each dimension as a u32, and {value} does not fit one"
            );
        }
        for value in shape {
            out.write_all(&(value as u32).to_le_bytes())?;
        }
        out.write_all(&(step as u64).to_le_bytes())?;
        out.write_all(&adam_t.to_le_bytes())?;
        out.write_all(&[u8::from(self.pos.is_empty())])?;
        for p in self.params() {
            for value in p.iter() {
                out.write_all(&value.to_le_bytes())?;
            }
        }
        for (m, v) in state {
            for value in m.iter().chain(v.iter()) {
                out.write_all(&value.to_le_bytes())?;
            }
        }
        out.flush()
    }

    pub fn load_full(path: &str, rope: bool) -> std::io::Result<Loaded> {
        use std::io::Read;
        let mut bytes = Vec::new();
        // Reads the whole checkpoint. The largest this takes is a `d=128, 4 blocks` LM
        // checkpoint with its optimizer state - a few megabytes - so the file is held whole.
        std::fs::File::open(path)?.read_to_end(&mut bytes)?;
        let bad = |what: &str| std::io::Error::new(std::io::ErrorKind::InvalidData, what.to_string());
        if bytes.len() < 4 {
            return Err(bad("not a rutrix resume checkpoint"));
        }
        if &bytes[0..4] == MAGIC || &bytes[0..4] == MAGIC3 {
            return Err(bad(
                "this is a weights-only checkpoint (RLM1 or RLM3), which carries no optimizer state; a resume needs the RLM2 or RLM4 form",
            ));
        }
        let header_says_rope = if &bytes[0..4] == MAGIC4 { Some(false) } else { None };
        if &bytes[0..4] != MAGIC2 && &bytes[0..4] != MAGIC4 {
            return Err(bad("not a rutrix resume checkpoint"));
        }
        let mut at = 4usize;
        let word = |at: &mut usize| -> std::io::Result<u32> {
            let slice = bytes.get(*at..*at + 4).ok_or_else(|| bad("checkpoint is short"))?;
            *at += 4;
            Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
        };
        let vocab = word(&mut at)? as usize;
        let d = word(&mut at)? as usize;
        let ctx = word(&mut at)? as usize;
        let blocks = word(&mut at)? as usize;
        let heads = word(&mut at)? as usize;
        refuse_empty_shape(vocab, d, ctx, blocks, heads)?;
        let mut eight = [0u8; 8];
        eight.copy_from_slice(bytes.get(at..at + 8).ok_or_else(|| bad("checkpoint is short"))?);
        let step = usize::try_from(u64::from_le_bytes(eight))
            .map_err(|_| bad("the step count in this checkpoint does not fit a usize"))?;
        at += 8;
        eight.copy_from_slice(bytes.get(at..at + 8).ok_or_else(|| bad("checkpoint is short"))?);
        let adam_t = u64::from_le_bytes(eight);
        at += 8;
        let header_says_rope = match header_says_rope {
            Some(_) => {
                let flag = bytes.get(at).ok_or_else(|| bad("checkpoint is short"))?;
                at += 1;
                Some(*flag != 0)
            }
            None => None,
        };
        let rope = header_says_rope.unwrap_or(rope);
        let mut rng = Rng::new(0);
        let mut model = Lm::with_position(&mut rng, vocab, d, heads, ctx, blocks, rope);
        let mut cursor = at;
        let read_into = |slot: &mut f32, cursor: &mut usize| -> std::io::Result<()> {
            let slice = bytes.get(*cursor..*cursor + 4).ok_or_else(|| bad("checkpoint is short"))?;
            *slot = f32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]);
            *cursor += 4;
            Ok(())
        };
        for p in model.params_mut() {
            for slot in p.iter_mut() {
                read_into(slot, &mut cursor)?;
            }
        }
        let mut state = Vec::with_capacity(model.params().len());
        for p in model.params() {
            let mut m = vec![0.0f32; p.len()];
            let mut v = vec![0.0f32; p.len()];
            for slot in m.iter_mut() {
                read_into(slot, &mut cursor)?;
            }
            for slot in v.iter_mut() {
                read_into(slot, &mut cursor)?;
            }
            state.push((m, v));
        }
        if cursor != bytes.len() {
            return Err(bad(&format!(
                "this checkpoint is {} bytes longer than the model built for it: a rope model has no positional table, so this file was written with one - set POS=rope only for a rope checkpoint",
                bytes.len() - cursor
            )));
        }
        Ok((model, state, step, adam_t))
    }

    pub fn load(path: &str) -> std::io::Result<Lm> {
        Lm::load_with(path, false)
    }

    /// `rope` must match how the file was written. The five shape words are the same in
    /// both forms, so the shape cannot tell them apart: a rope model has no positional
    /// table and its file is 16,384 floats shorter, and a file read with the wrong flag
    /// would either run out early or leave floats behind. Both are refused below.
    pub fn load_with(path: &str, rope: bool) -> std::io::Result<Lm> {
        use std::io::Read;
        let mut bytes = Vec::new();
        // Reads the whole checkpoint. The largest this takes is a `d=128, 4 blocks` LM
        // checkpoint with its optimizer state - a few megabytes - so the file is held whole.
        std::fs::File::open(path)?.read_to_end(&mut bytes)?;
        let short = || std::io::Error::new(std::io::ErrorKind::InvalidData, "checkpoint is short");
        let mut at = 0usize;
        let take = |n: usize, at: &mut usize| -> std::io::Result<Vec<u8>> {
            let slice = bytes.get(*at..*at + n).ok_or_else(|| {
                std::io::Error::new(std::io::ErrorKind::InvalidData, "checkpoint is short")
            })?;
            *at += n;
            Ok(slice.to_vec())
        };
        if bytes.get(0..4) == Some(&MAGIC2[..]) || bytes.get(0..4) == Some(&MAGIC4[..]) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "this is a resume checkpoint (RLM2 or RLM4), whose header carries the step counts; read it with `Lm::load_full`",
            ));
        }
        let magic = take(4, &mut at)?;
        if magic != MAGIC && magic != MAGIC3 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "not a rutrix checkpoint",
            ));
        }
        let mut shape = [0u32; 5];
        for slot in shape.iter_mut() {
            let word = take(4, &mut at)?;
            *slot = u32::from_le_bytes([word[0], word[1], word[2], word[3]]);
        }
        // `RLM3` says in its header - after the shape, where `save` writes it - whether the
        // model carries a learned positional table or a rotation, so the caller's flag is only
        // read for the two forms that do not say.
        let rope = if magic == MAGIC3 { take(1, &mut at)?[0] != 0 } else { rope };
        let (vocab, d, ctx) = (shape[0] as usize, shape[1] as usize, shape[2] as usize);
        let (blocks, heads) = (shape[3] as usize, shape[4] as usize);
        refuse_empty_shape(vocab, d, ctx, blocks, heads)?;
        let mut rng = Rng::new(0);
        let mut model = Lm::with_position(&mut rng, vocab, d, heads, ctx, blocks, rope);
        let mut cursor = at;
        for p in model.params_mut() {
            for slot in p.iter_mut() {
                let word = bytes.get(cursor..cursor + 4).ok_or_else(short)?;
                *slot = f32::from_le_bytes([word[0], word[1], word[2], word[3]]);
                cursor += 4;
            }
        }
        if cursor != bytes.len() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!(
                    "this checkpoint is {} bytes longer than the model built for it: a rope model has no positional table, so this file was written with one - set POS=rope only for a rope checkpoint",
                    bytes.len() - cursor
                ),
            ));
        }
        Ok(model)
    }
}

// ---------------------------------------------------------------- cached generation

/// A key/value cache: one row of `d` per position, per block.
///
/// `k[b][pos * d .. (pos + 1) * d]` is the key the block wrote at that position, and the
/// same for `v`. Prefill writes it once; a decode step reads it and appends one row.
pub struct LmCache {
    k: Vec<Vec<f32>>,
    v: Vec<Vec<f32>>,
}

impl LmCache {
    pub fn new(blocks: usize, ctx: usize, d: usize) -> LmCache {
        LmCache { k: vec![vec![0.0; ctx * d]; blocks], v: vec![vec![0.0; ctx * d]; blocks] }
    }
}

/// `out = w · x + b`, with `w` row-major `fan_in x fan_out`.
///
/// The same `gemm` the tape calls, with one row: the arithmetic is the tape's, so the two
/// paths can be compared token for token instead of approximately.
fn row_linear(w: &[f32], b: &[f32], x: &[f32], out: &mut [f32], threads: usize) {
    let fan_in = x.len();
    let fan_out = out.len();
    assert_eq!(w.len(), fan_in * fan_out, "linear shape");
    // One vector, one row of weights: the gemv reads each weight once, and the blocked
    // gemm would pack the whole matrix to multiply one vector.
    let _ = threads;
    crate::gemm::sgemv_avx2(w, x, out, fan_in);
    for j in 0..fan_out {
        out[j] += b[j];
    }
}

/// The tape's `rmsnorm` on one row, in the same order and the same precision: the mean is
/// an f32 sum along the row, and the two paths have to agree to the bit for a comparison
/// of tokens to mean anything.
fn row_rmsnorm(x: &[f32], w: &[f32], eps: f32, out: &mut [f32]) {
    let c = x.len();
    let mean: f32 = x.iter().map(|v| v * v).sum::<f32>() / c as f32;
    let s = (mean + eps).sqrt();
    for j in 0..c {
        out[j] = x[j] / s * w[j];
    }
}

/// The tape's `rope`, on one row at one position.
fn row_rope(x: &mut [f32], sin: &[f32], cos: &[f32], pairs: usize) {
    let cols = x.len();
    let heads = cols / (2 * pairs);
    for h in 0..heads {
        for j in 0..pairs {
            let base = h * 2 * pairs + 2 * j;
            let (a, b) = (x[base], x[base + 1]);
            let (s, c) = (sin[j], cos[j]);
            x[base] = a * c - b * s;
            x[base + 1] = a * s + b * c;
        }
    }
}

impl Lm {
    /// One position through the network, reading and extending the cache.
    fn row_forward(&self, cache: &mut LmCache, token: u32, pos: usize, logits: &mut [f32]) {
        let d = self.d;
        let eps = self.eps;
        let mut x: Vec<f32> = self.table[token as usize * d..(token as usize + 1) * d].to_vec();
        let mut normed = vec![0.0f32; d];
        let mut q = vec![0.0f32; d];
        let mut k = vec![0.0f32; d];
        let mut v = vec![0.0f32; d];
        let mut joined = vec![0.0f32; d];
        let mut o = vec![0.0f32; d];
        for (bi, block) in self.blocks.iter().enumerate() {
            row_rmsnorm(&x, &block.norm1, eps, &mut normed);
            let a = &block.attn;
            row_linear(&a.wq.w, &a.wq.b, &normed, &mut q, 1);
            row_linear(&a.wk.w, &a.wk.b, &normed, &mut k, 1);
            row_linear(&a.wv.w, &a.wv.b, &normed, &mut v, 1);
            if let Some((sin, cos)) = &a.rope {
                let pairs = (d / a.heads) / 2;
                let at = pos * pairs;
                row_rope(&mut q, &sin[at..at + pairs], &cos[at..at + pairs], pairs);
                row_rope(&mut k, &sin[at..at + pairs], &cos[at..at + pairs], pairs);
            }
            cache.k[bi][pos * d..(pos + 1) * d].copy_from_slice(&k);
            cache.v[bi][pos * d..(pos + 1) * d].copy_from_slice(&v);
            let hd = d / a.heads;
            let scale = 1.0 / (hd as f32).sqrt();
            let mut scores = vec![0.0f32; pos + 1];
            for h in 0..a.heads {
                let base = h * hd;
                let qh = &q[base..base + hd];
                for t in 0..=pos {
                    let kh = &cache.k[bi][t * d + base..t * d + base + hd];
                    let mut dot = 0.0f32;
                    for i in 0..hd {
                        dot += qh[i] * kh[i];
                    }
                    scores[t] = dot * scale;
                }
                // The same row softmax the tape's `causal_softmax` writes.
                let mut mx = f32::NEG_INFINITY;
                for s in scores.iter() {
                    mx = mx.max(*s);
                }
                let mut sum = 0.0f32;
                for s in scores.iter_mut() {
                    *s = (*s - mx).exp();
                    sum += *s;
                }
                for j in 0..hd {
                    let mut acc = 0.0f32;
                    for t in 0..=pos {
                        acc += (scores[t] / sum) * cache.v[bi][t * d + base + j];
                    }
                    joined[base + j] = acc;
                }
            }
            row_linear(&a.wo.w, &a.wo.b, &joined, &mut o, 1);
            for j in 0..d {
                x[j] += o[j];
            }
            row_rmsnorm(&x, &block.norm2, eps, &mut normed);
            let mut h1 = vec![0.0f32; block.mlp.layers[0].fan_out];
            row_linear(&block.mlp.layers[0].w, &block.mlp.layers[0].b, &normed, &mut h1, 1);
            for value in h1.iter_mut() {
                *value = value.max(0.0);
            }
            let mut h2 = vec![0.0f32; block.mlp.layers[1].fan_out];
            row_linear(&block.mlp.layers[1].w, &block.mlp.layers[1].b, &h1, &mut h2, 1);
            for j in 0..d {
                x[j] += h2[j];
            }
        }
        row_rmsnorm(&x, &self.norm_f, eps, &mut normed);
        // The head: `x · table^T`, one dot per vocabulary row.
        for j in 0..self.vocab {
            let row = &self.table[j * d..(j + 1) * d];
            let mut dot = 0.0f32;
            for i in 0..d {
                dot += normed[i] * row[i];
            }
            logits[j] = dot;
        }
    }

    /// Greedy generation with a cache: prefill writes it once, each token reads one row.
    ///
    /// `generate` is the reference and stays: it feeds the whole window every token and
    /// recomputes what it already had. This one runs the prompt once, then one row per
    /// token over the cache, and there is no `ctx x ctx` anywhere in it.
    pub fn generate_cached(&self, prompt: &[u32], n: usize) -> Vec<u32> {
        let mut out: Vec<u32> = prompt.to_vec();
        // The rope model only. A learned position table would have to be added per
        // position here as well, and this row path does not read it - so it refuses
        // instead of quietly emitting a different token stream from `generate`.
        assert!(
            self.pos.is_empty(),
            "generate_cached is written for the rope model; this one carries a learned position table of {} rows",
            self.ctx
        );
        let ids: Vec<u32> = prompt.to_vec();
        let start = ids.len().saturating_sub(self.ctx);
        let ids = &ids[start..];
        if ids.is_empty() {
            return out;
        }
        // The cache holds the window and nothing beyond it: a run longer than the room
        // left in it used to come back short - eight tokens where eleven were asked for -
        // which is a different token stream from the reference, silently. `generate`
        // slides the window and is the one to call for a longer run.
        let room = self.ctx.saturating_sub(ids.len());
        assert!(
            n <= room,
            "generate_cached fills the window: {room} token(s) fit after a prompt of {} in a window of {}, and {n} were asked for; call `generate`, which slides the window",
            ids.len(),
            self.ctx
        );
        let mut cache = LmCache::new(self.blocks.len(), self.ctx, self.d);
        let mut logits = vec![0.0f32; self.vocab];
        for (pos, token) in ids.iter().enumerate() {
            self.row_forward(&mut cache, *token, pos, &mut logits);
        }
        for pos in ids.len()..ids.len() + n {
            let mut best = 0usize;
            for (i, &v) in logits.iter().enumerate() {
                if v > logits[best] {
                    best = i;
                }
            }
            if pos >= self.ctx {
                break;
            }
            out.push(best as u32);
            self.row_forward(&mut cache, best as u32, pos, &mut logits);
        }
        out
    }
}

#[cfg(test)]
mod phase_tests {
    use super::*;

    /// The counters count: after a forward they are non-zero, and `reset_phases` puts them
    /// back to zero. A counter that never moves would print a split of all zeros and look
    /// like a fast forward.
    #[test]
    fn the_phase_counters_move_and_reset() {
        reset_phases();
        assert_eq!(phases_ms(), [0.0; 5], "reset must zero all five");
        let mut rng = crate::train::rng::Rng::new(7);
        let lm = Lm::new(&mut rng, 256, 32, 2, 16, 1);
        let mut tape = Tape::new(1);
        let params = lm.leaves(&mut tape);
        let _ = lm.forward_with(&mut tape, &params, &[1u32, 2, 3]);
        let after = phases_ms();
        let counted: f64 = after.iter().sum();
        assert!(counted > 0.0, "a forward must move the counters: {after:?}");
        assert!(tape.nodes() > 0, "a training forward records a tape");
        reset_phases();
        assert_eq!(phases_ms(), [0.0; 5], "reset after a run must zero all five");
    }
}
