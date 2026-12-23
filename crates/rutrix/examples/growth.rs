//! Adding a block without changing the model: the new block's output projection and the last
//! MLP layer are zeroed, so the block returns zero and the residual adds nothing. The check is
//! bit-exact logits before and after - "close" is not the claim.
//!
//! The other two numbers the growth needs are the block waking up (weight norm > 0 after some
//! steps) and the loss falling after the addition; they need the training data and are measured
//! by the trainer, not here.

use rutrix::train::lm::Lm;
use rutrix::train::nn::{Attention, Mlp};
use rutrix::train::rng::Rng;

fn main() {
    let path = std::env::args().nth(1).expect("usage: growth <checkpoint> [rope=1]");
    let rope = std::env::args().nth(2).map(|v| v != "0").unwrap_or(true);
    let (mut m, _adam, _step, _tok) = Lm::load_full(&path, rope).expect("load");
    println!(
        "loaded: vocab {} d {} ctx {} blocks {} params {}",
        m.vocab,
        m.d,
        m.ctx,
        m.blocks.len(),
        m.n_params()
    );

    // A fixed sequence of ids, inside the vocabulary, so the check does not depend on data.
    let ids: Vec<u32> = (0..16u32).map(|i| (i * 97 + 13) % m.vocab as u32).collect();
    let before: Vec<Vec<f32>> = (0..ids.len()).map(|p| m.logits_at(&ids[..=p], p)).collect();

    // Grow: one more block, identity at birth.
    let mut rng = Rng::new(7);
    let d = m.d;
    let heads = 4usize;
    let mut attn = Attention::new(&mut rng, d, heads);
    if rope {
        attn = attn.with_rope(m.ctx, 10000.0);
    }
    for v in attn.wo.w.iter_mut() {
        *v = 0.0;
    }
    for v in attn.wo.b.iter_mut() {
        *v = 0.0;
    }
    let mut mlp = Mlp::new(&mut rng, &[d, d * 4, d]);
    if let Some(last) = mlp.layers.last_mut() {
        for v in last.w.iter_mut() {
            *v = 0.0;
        }
        for v in last.b.iter_mut() {
            *v = 0.0;
        }
    }
    m.blocks.push(rutrix::train::lm::Block {
        attn,
        norm1: vec![1.0; d],
        mlp,
        norm2: vec![1.0; d],
    });

    let after: Vec<Vec<f32>> = (0..ids.len()).map(|p| m.logits_at(&ids[..=p], p)).collect();
    let mut max_diff = 0.0f32;
    let mut exact = 0usize;
    for (a, b) in before.iter().zip(after.iter()) {
        let mut same = true;
        for (x, y) in a.iter().zip(b.iter()) {
            let dd = (x - y).abs();
            if dd > max_diff {
                max_diff = dd;
            }
            if x.to_bits() != y.to_bits() {
                same = false;
            }
        }
        if same {
            exact += 1;
        }
    }
    println!(
        "growth: blocks {} -> {}, params {}, positions bit-identical {}/{}, max |delta logit| {:.3e}",
        m.blocks.len() - 1,
        m.blocks.len(),
        m.n_params(),
        exact,
        ids.len(),
        max_diff
    );
    if max_diff == 0.0 {
        println!("growth: the addition is identity - the block adds nothing, bit for bit");
    } else {
        println!("growth: the addition changed the output; something else in the block still adds");
    }
}
