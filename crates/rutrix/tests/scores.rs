//! The raw score vector the engine decides on: one f32 per vocabulary entry, no softmax.

mod common;

use common::seeded_model;
use rutrix::model::Model;

#[test]
fn scores_are_raw_and_the_decision_is_the_argmax_over_them() {
    let mut m = seeded_model(4);
    let vocab = m.cfg.vocab;
    let ids: Vec<u32> = "The capital of France is".bytes().map(u32::from).collect();
    let last = *ids.last().unwrap();
    let mut a = vec![0.0f32; vocab];
    let mut b = vec![0.0f32; vocab];
    m.reset();
    m.prefill(&ids[..ids.len() - 1]);
    m.scores_into(last, ids.len() - 1, &mut a);
    m.reset();
    m.prefill(&ids[..ids.len() - 1]);
    m.scores_into(last, ids.len() - 1, &mut b);
    assert_eq!(a, b, "two calls with the same token and position wrote different scores");
    // raw, not a distribution: real logits go negative and do not sum to one
    assert!(a.iter().any(|&x| x < 0.0), "every score is non-negative: this looks like a softmax");
    let sum: f32 = a.iter().sum();
    assert!((sum - 1.0).abs() > 1e-3, "the scores sum to {sum}: this is not the raw projection");
    // and the token the engine generates first is the argmax over them
    let g = m.generate("The capital of France is", 1, &[]);
    assert_eq!(g.ids[0] as usize, Model::argmax_scores(&a), "the generated token is not the argmax of the scores");
}
