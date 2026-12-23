//! A block added to a model without changing it: the new block's output projection and the last
//! MLP layer are zeroed, so the block returns zero and the residual adds nothing.
//!
//! The claim is bit-exact logits before and after - "close" is not the claim - and it is made on
//! a model built from a seed, because the property is about the code and not about any trained
//! weights. `examples/growth.rs` makes the same claim on a real checkpoint and then measures the
//! two numbers that need training data: the block waking up, and the loss falling. Those take
//! minutes and belong to a run somebody asks for; this takes milliseconds and runs with `cargo
//! test`.

use rutrix::train::lm::{Block, Lm};
use rutrix::train::nn::{Attention, Mlp};
use rutrix::train::rng::Rng;

/// A model small enough to run in the test budget and real enough to have every part a big one
/// has: attention, an MLP, norms, and a position that enters through the table.
fn seeded() -> Lm {
    let mut rng = Rng::new(7);
    Lm::new(&mut rng, 64, 32, 4, 16, 1)
}

/// A block that is the identity at birth: both of its output paths are zeroed, so whatever it
/// computes is multiplied by zero before it reaches the residual.
fn identity_block(m: &Lm, rng: &mut Rng) -> Block {
    let d = m.d;
    let mut attn = Attention::new(rng, d, 4);
    for v in attn.wo.w.iter_mut() {
        *v = 0.0;
    }
    for v in attn.wo.b.iter_mut() {
        *v = 0.0;
    }
    let mut mlp = Mlp::new(rng, &[d, d * 4, d]);
    if let Some(last) = mlp.layers.last_mut() {
        for v in last.w.iter_mut() {
            *v = 0.0;
        }
        for v in last.b.iter_mut() {
            *v = 0.0;
        }
    }
    Block { attn, norm1: vec![1.0; d], mlp, norm2: vec![1.0; d] }
}

#[test]
fn a_block_added_at_birth_changes_no_logit() {
    let mut m = seeded();
    let ids: Vec<u32> = (0..16u32).map(|i| (i * 97 + 13) % m.vocab as u32).collect();
    let before: Vec<Vec<f32>> = (0..ids.len()).map(|p| m.logits_at(&ids[..=p], p)).collect();

    let mut rng = Rng::new(11);
    m.blocks.push(identity_block(&m, &mut rng));

    let after: Vec<Vec<f32>> = (0..ids.len()).map(|p| m.logits_at(&ids[..=p], p)).collect();

    for (p, (b, a)) in before.iter().zip(after.iter()).enumerate() {
        assert_eq!(b.len(), a.len(), "position {p}: the logits changed width");
        for (i, (x, y)) in b.iter().zip(a.iter()).enumerate() {
            assert_eq!(
                x.to_bits(),
                y.to_bits(),
                "position {p}, logit {i}: {x} became {y}; a block at birth adds zero, not almost zero"
            );
        }
    }
}
