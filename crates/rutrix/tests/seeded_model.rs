//! A model built from a seed, with no file behind it.
//!
//! These are the tests that used to load a Qwen GGUF: the weights came from a download, the
//! pin, and more memory than a laptop has. A seed is the same input without any of that -
//! `Rng::new(n)` fills the tensors, `Model::from_weights` assembles them, and the forward pass
//! either reproduces the ids it produced on the tree that recorded them or it does not.
//!
//! The seeded model itself lives in `tests/common`, so the other test targets share it.

mod common;

use common::seeded_model;
use rutrix::model::Model;

/// The forward pass, greedy, over a prompt of ids. No tokenizer and no text: the ids are the
/// input, and the ids are the output, which is the thing that has to stop changing.
fn greedy(m: &mut Model, prompt: &[u32], steps: usize) -> Vec<u32> {
    m.reset();
    let mut out: Vec<u32> = prompt.to_vec();
    let mut scores = vec![0.0f32; m.cfg.vocab];
    for pos in 0..steps {
        let tok = *out.last().expect("a prompt");
        m.scores_into(tok, pos, &mut scores);
        let best = Model::argmax_scores(&scores) as u32;
        out.push(best);
    }
    out
}

/// The same seed gives the same weights, and the same weights give the same ids - byte for byte
/// against the ids this tree produced when the test was written. That is the question a forward
/// pass has to answer: not "is the output good" but "did the output change".
#[test]
fn the_same_seed_gives_the_same_ids() {
    let mut a = seeded_model(11);
    let mut b = seeded_model(11);
    let prompt = [1u32, 2, 3];
    let first = greedy(&mut a, &prompt, 4);
    let second = greedy(&mut b, &prompt, 4);
    assert_eq!(first, second, "two models from one seed have to agree");
    assert_eq!(first, [1, 2, 3, 3, 3, 3, 3], "the ids this tree produced, recorded as the regression");
}

/// A forward pass that returned the same number for every token would pass the test above and
/// measure nothing: the scores have to move with the token, or the model is not running.
#[test]
fn the_scores_are_not_the_same_number_for_every_token() {
    let mut m = seeded_model(11);
    let mut scores = vec![0.0f32; m.cfg.vocab];
    m.reset();
    m.scores_into(1, 0, &mut scores);
    let first = scores[0];
    let spread = scores.iter().map(|v| (v - first).abs()).fold(0.0f32, f32::max);
    assert!(spread > 1e-6, "every score is the same number: the forward pass did nothing");
}
