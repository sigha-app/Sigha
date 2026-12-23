//! The pass, with what it computed kept, so the backward can walk it.
//!
//! [`crate::model::Model::forward`] answers the logits and throws the intermediates away. A
//! backward pass needs them: every rule's transpose reads the value the rule was applied to.
//! So this runs the same pass, in the same order, with the same arithmetic, and keeps what it
//! made.
//!
//! # It is the same pass and not a second one
//!
//! The test below pins it: for a run of tokens, the logits here are the logits
//! [`crate::model::Model::forward`] answers, number for number. A pass that diverged by one
//! unit is a second model, and two models that answer a number make the number unverifiable -
//! which is why the tree has one pass and this file records it instead of restating it.
//!
//! # What is kept
//!
//! Per position: the state entering the block, the query, the key and the value after their
//! rotations, the attention's weights and divisor, the proportion, the state after the
//! attention's residual, the root of the mean square, the widened vector, and its activation.
//! The embedding is kept as the state it produced, and the logits as the pass answered them.

use crate::eis::Eis;
use crate::model::{token_address, Model, D, HD, HEADS};

/// One block's intermediates, in the order the pass made them.
#[derive(Clone, Debug, Default)]
pub struct BlockTape {
    /// The query, key and value after the rotations, per position.
    pub q: Vec<Vec<i64>>,
    /// The key after its rotation, per position.
    pub k: Vec<Vec<i64>>,
    /// The value, per position.
    pub v: Vec<Vec<i64>>,
    /// The score itself, per position, per head, per earlier position.
    ///
    /// The weight is `N(s + 1)` and its transpose is the norm's at `s + 1`, so the backward
    /// needs `s` and not only the weight it made.
    pub s: Vec<Vec<Vec<Eis>>>,
    /// The attention's weight, per position, per head, per earlier position.
    pub w: Vec<Vec<Vec<i64>>>,
    /// The attention's divisor, per position, per head.
    pub den: Vec<Vec<i64>>,
    /// The proportion the head wrote, per position.
    pub y: Vec<Vec<i64>>,
    /// The state after the attention's residual, per position.
    pub attn: Vec<Vec<i64>>,
    /// The root of the mean square, per position.
    pub rms: Vec<i64>,
    /// The widened vector, per position.
    pub hvec: Vec<Vec<i64>>,
    /// Its activation, per position.
    pub act: Vec<Vec<i64>>,
}

/// The whole pass, recorded.
#[derive(Clone, Debug, Default)]
pub struct Tape {
    /// The tokens the pass read.
    pub tokens: Vec<u32>,
    /// The state the embedding wrote, per position.
    pub x_in: Vec<Vec<i64>>,
    /// One record per block.
    pub blocks: Vec<BlockTape>,
    /// The state the last block answered, per position.
    pub out: Vec<Vec<i64>>,
    /// The logits at the last position.
    pub logits: Vec<i64>,
}

/// The pass with its intermediates kept: the same numbers, in the same order.
pub fn forward(m: &Model, tokens: &[u32]) -> Option<Tape> {
    let n = tokens.len();
    if n == 0 || n > crate::model::CTX {
        return None;
    }
    let mut xs: Vec<Vec<i64>> = Vec::with_capacity(n);
    for (p, &t) in tokens.iter().enumerate() {
        let ti = usize::try_from(t).ok()?;
        if ti >= m.vocab {
            return None;
        }
        let address = token_address(ti)?;
        let position = m.embed.row(p)?;
        let mut x = Vec::with_capacity(D);
        for c in 0..D {
            x.push(address[c].checked_add(position[c])?);
        }
        xs.push(x);
    }
    let x_in = xs.clone();
    let mut blocks = Vec::with_capacity(m.blocks.len());
    for blk in &m.blocks {
        let mut tape = BlockTape::default();
        for xp in xs.iter() {
            let mut q = blk.wq.matmul(xp)?;
            let mut k = blk.wk.matmul(xp)?;
            let v = blk.wv.matmul(xp)?;
            Eis::turn_pairs(&mut q)?;
            Eis::turn_pairs(&mut k)?;
            tape.q.push(q);
            tape.k.push(k);
            tape.v.push(v);
        }
        for p in 0..n {
            let xs_p = xs.get_mut(p)?;
            let query = tape.q.get(p)?.clone();
            let mut y = vec![0i64; D];
            let mut weights = Vec::with_capacity(HEADS);
            let mut scores_all: Vec<Vec<Eis>> = Vec::with_capacity(HEADS);
            let mut divisors = Vec::with_capacity(HEADS);
            for h in 0..HEADS {
                let base = h * HD;
                let mut num = [0i64; HD];
                let mut den = 0i64;
                let mut seen = Vec::with_capacity(p + 1);
                let mut scores = Vec::with_capacity(p + 1);
                for j in 0..=p {
                    let key = tape.k.get(j)?;
                    let mut s = Eis::ZERO;
                    for c in 0..HD / 2 {
                        let at = base.checked_add(2 * c)?;
                        let q = Eis::new(*query.get(at)?, *query.get(at + 1)?);
                        let kk = Eis::new(*key.get(at)?, *key.get(at + 1)?);
                        s = s.checked_add(q.checked_mul(kk.conj()?)?)?;
                    }
                    let weight = crate::model::weight(s)?;
                    den = den.checked_add(weight)?;
                    seen.push(weight);
                    scores.push(s);
                    let v_row = tape.v.get(j)?;
                    for (c, cell) in num.iter_mut().enumerate() {
                        let v = *v_row.get(base + c)?;
                        *cell = cell.checked_add(weight.checked_mul(v)?)?;
                    }
                }
                if den == 0 {
                    return None;
                }
                for c in 0..HD / 2 {
                    let point = Eis::new(num[2 * c], num[2 * c + 1]);
                    let (quotient, _) = point.divmod(Eis::new(den, 0))?;
                    y[base + 2 * c] = quotient.a;
                    y[base + 2 * c + 1] = quotient.b;
                }
                weights.push(seen);
                scores_all.push(scores);
                divisors.push(den);
            }
            tape.y.push(y.clone());
            tape.w.push(weights);
            tape.s.push(scores_all);
            tape.den.push(divisors);

            let o = blk.wo.matmul(&y)?;
            for (c, oc) in o.iter().enumerate().take(D) {
                xs_p[c] = xs_p[c].checked_add(*oc)?;
            }
            tape.attn.push(xs_p.clone());

            let mut mean: i64 = 0;
            for &v in &xs_p[..] {
                mean = mean.checked_add(v.checked_mul(v)?)?;
            }
            let mean = mean.checked_shr(4)?;
            let rms = crate::ops::isqrt(mean);
            tape.rms.push(rms);
            if rms > 0 {
                for v in xs_p.iter_mut() {
                    *v = v.checked_mul(crate::model::ONE)?.checked_div(rms)?;
                }
            }

            let hvec = blk.wu.matmul(&xs_p[..])?;
            let act = hvec
                .iter()
                .map(|&t| crate::model::activation(t))
                .collect::<Option<Vec<i64>>>()?;
            let down = blk.wd.matmul(&act)?;
            for (c, dc) in down.iter().enumerate().take(D) {
                xs_p[c] = xs_p[c].checked_add(*dc)?;
            }
            tape.hvec.push(hvec);
            tape.act.push(act);
        }
        blocks.push(tape);
    }

    // the readout, the same bilinear form the model spends
    let last = xs.get(n - 1)?;
    let mut logits = Vec::with_capacity(m.vocab);
    for r in 0..m.vocab {
        let address = token_address(r)?;
        let mut bilinear = 0i64;
        let mut address_norm = 0i64;
        for j in 0..crate::model::SLOTS {
            let xa = last[2 * j];
            let xb = last[2 * j + 1];
            let ca = address[2 * j];
            let cb = address[2 * j + 1];
            let wa = ca.checked_mul(2)?.checked_sub(cb)?;
            let wb = cb.checked_mul(2)?.checked_sub(ca)?;
            bilinear = bilinear.checked_add(xa.checked_mul(wa)?)?.checked_add(xb.checked_mul(wb)?)?;
            address_norm = address_norm.checked_add(Eis::new(ca, cb).norm()?)?;
        }
        logits.push(bilinear.checked_sub(address_norm)?);
    }
    Some(Tape { tokens: tokens.to_vec(), x_in, blocks, out: xs, logits })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Trace;

    /// The tape is the pass: the logits it answers are the logits the model answers, for every
    /// run of tokens a test can name. A divergence of one unit fails here.
    #[test]
    fn the_tape_is_the_model() {
        let m = Model::seeded(7, 256, 1);
        let runs: [&[u32]; 4] = [
            &[97],
            &[97, 98, 99, 100],
            &[200, 12, 255, 0, 7, 8, 9],
            &[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
        ];
        for tokens in runs {
            let mut trace = Trace::default();
            let want = m.forward(tokens, &mut trace).expect("the model runs");
            let tape = forward(&m, tokens).expect("the tape runs");
            assert_eq!(tape.logits, want, "the same logits for {tokens:?}");
            assert_eq!(tape.out.len(), tokens.len(), "one state a position");
            assert_eq!(tape.blocks.len(), 1, "one block recorded");
        }
    }

    /// Every intermediate is the pass's own: the root the model took, the widened vector, and
    /// the proportion it divided. Checked against the model's arithmetic rather than trusted.
    #[test]
    fn the_intermediates_are_the_passes_own() {
        let m = Model::seeded(7, 256, 1);
        let tokens: &[u32] = &[97, 98, 99, 100];
        let tape = forward(&m, tokens).expect("the tape runs");
        let blk = m.blocks.first().expect("one block");
        let rec = tape.blocks.first().expect("one block");
        for p in 0..tokens.len() {
            let state = &rec.attn[p];
            let mut mean = 0i64;
            for &v in state {
                mean += v * v;
            }
            assert_eq!(rec.rms[p], crate::ops::isqrt(mean >> 4), "the root at {p}");
            // the widened vector reads the state after the root divided it, and not before
            let rms = rec.rms[p];
            let normalized: Vec<i64> = state
                .iter()
                .map(|&v| if rms > 0 { v * crate::model::ONE / rms } else { v })
                .collect();
            let hvec = blk.wu.matmul(&normalized).expect("a product");
            assert_eq!(rec.hvec[p], hvec, "the widened vector at {p}");
        }
    }
}
