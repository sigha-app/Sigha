//! The model as the policy: the state goes in as tokens, the action comes out of the same head.
//!
//! No new head, no new network. The five state numbers are bucketed into five token ids, the
//! seven actions are seven token ids, and the choice is the argmax over those seven logits at the
//! last position of the state prompt. Every action is a call on a fixed engine, and each one is
//! scored by the validation loss it produced, so a trajectory is a list of
//! (state, action, measured delta) that a policy can be trained on.

use rutrix::train::data::Corpus;
use rutrix::train::lm::{Block, Lm};
use rutrix::train::nn::{Attention, Mlp};
use rutrix::train::optim::Adam;
use rutrix::train::policy::{choose, guard, state_tokens};
use rutrix::train::rng::Rng;

const ACTIONS: [&str; 7] = ["grow", "stop", "continue", "lr*2", "lr/2", "revert", "slice"];
const MAX_DECISIONS: usize = 12;

fn main() {
    let ckpt = std::env::args().nth(1).expect("usage: policy <checkpoint>");
    let stream = std::env::var("STREAM").unwrap_or_else(|_| "/workspace/ckpt/mixed-big.ids".to_string());
    let vocab: usize = std::env::var("VOCAB").ok().and_then(|v| v.parse().ok()).unwrap_or(2727);
    let (mut m, mut adam_state, step0, _tok) = Lm::load_full(&ckpt, true).expect("load");
    let c = Corpus::load_ids(&stream, 5, vocab).expect("stream");
    let batch = 4usize;
    let ctx = m.ctx;
    let val = c.val_windows(batch, ctx, 8, 0);
    let eval_all = |m: &Lm| -> f64 {
        let n = val.len() as f64;
        val.iter().map(|(x, y)| m.eval(x, y, batch, 1)).sum::<f64>() / n
    };

    // The action ids are the first seven of the vocabulary; the state ids are the next sixteen,
    // so the policy prompt never collides with the action range.
    let action_ids: Vec<u32> = (0..7u32).collect();

    let mut loss = eval_all(&m);
    let mut prev = loss;
    let mut lr = 3e-4f32;
    let mut adam = Adam::new(lr);
    adam.set_t(step0 as u64);
    let mut state: Vec<(Vec<f32>, Vec<f32>)> = adam_state
        .drain(..)
        .map(|(a, b)| (a, b))
        .collect();
    let mut start = 0usize;
    let mut grown = 0usize;
    let mut traj: Vec<(Vec<u32>, u32, f64)> = Vec::new();

    for decision in 0..MAX_DECISIONS {
        let slope = loss - prev;
        // The state and the choice are `train::policy`'s, which is where they are tested: an
        // example that spelled them again would be a second copy of the rule, and the test
        // would be checking the copy nobody runs.
        let prompt = state_tokens(
            loss,
            slope,
            m.blocks.len(),
            decision as f64 / MAX_DECISIONS as f64,
            lr as f64,
        );
        let logits = m.logits_at(&prompt, prompt.len() - 1);
        // The guard: growth is refused past two blocks, so the trajectory cannot spend itself
        // on one verb.
        let action = guard(choose(&logits), grown);
        prev = loss;
        match action {
            0 => {
                let d = m.d;
                let mut rng = Rng::new(11 + decision as u64);
                let mut attn = Attention::new(&mut rng, d, 4).with_rope(m.ctx, 10000.0);
                for v in attn.wo.w.iter_mut().chain(attn.wo.b.iter_mut()) {
                    *v = 0.0;
                }
                let mut mlp = Mlp::new(&mut rng, &[d, d * 4, d]);
                if let Some(last) = mlp.layers.last_mut() {
                    for v in last.w.iter_mut().chain(last.b.iter_mut()) {
                        *v = 0.0;
                    }
                }
                m.blocks.push(Block { attn, norm1: vec![1.0; d], mlp, norm2: vec![1.0; d] });
                // the optimizer state has to grow with the model
                let new_len = m.params_mut().len();
                let at = state.len().saturating_sub(1);
                while state.len() < new_len {
                    state.insert(at, (Vec::new(), Vec::new()));
                }
                grown += 1;
            }
            1 => {
                traj.push((prompt.to_vec(), action_ids[action], loss));
                println!("decision {decision}: stop at loss {loss:.6}");
                break;
            }
            3 => {
                lr *= 2.0;
                adam.set_lr(lr);
            }
            4 => {
                lr *= 0.5;
                adam.set_lr(lr);
            }
            5 => {
                if m.blocks.len() > 4 {
                    m.blocks.pop();
                    grown = grown.saturating_sub(1);
                }
            }
            _ => {}
        }
        // The action's effect: a fixed number of steps at the current state.
        for _ in 0..20 {
            if let Some((x, y)) = c.batch(start, batch, ctx) {
                let mut st: Vec<(Vec<f32>, Vec<f32>)> = m
                    .params_mut()
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        let (mut a, mut b) = state.get(i).cloned().unwrap_or((Vec::new(), Vec::new()));
                        if a.len() != p.len() {
                            a = vec![0.0; p.len()];
                        }
                        if b.len() != p.len() {
                            b = vec![0.0; p.len()];
                        }
                        (a, b)
                    })
                    .collect();
                m.step(&mut adam, &mut st, &x, &y, batch, 1);
                state = st;
            }
            start += batch;
        }
        loss = eval_all(&m);
        traj.push((prompt.to_vec(), action_ids[action], loss - prev));
        println!(
            "decision {decision}: {} -> loss {:.6} (delta {:+.6}), blocks {}, lr {:.1e}",
            ACTIONS[action],
            loss,
            loss - prev,
            m.blocks.len(),
            lr
        );
    }
    let accepted = traj.iter().filter(|(_, _, d)| *d < 0.0).count();
    println!(
        "trajectory: {} decisions, {} actions lowered the loss, {} raised it, blocks {} -> {}",
        traj.len(),
        accepted,
        traj.len() - accepted,
        4,
        m.blocks.len()
    );
}
