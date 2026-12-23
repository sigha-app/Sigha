//! The raw score vector the engine decides on: one f32 per vocabulary entry, no softmax.

use rutrix::model::Model;

fn model_path() -> Option<String> {
    for c in ["models/qwen2.5-0.5b-instruct-q4_0.gguf", "crates/rutrix/models/qwen2.5-0.5b-instruct-q4_0.gguf"] {
        if std::path::Path::new(c).exists() {
            return Some(c.to_string());
        }
    }
    std::env::var("MODEL").ok()
}

#[test]
#[ignore = "needs models/qwen2.5-0.5b-instruct-q4_0.gguf, which `cargo run --release` writes once"]
fn scores_are_raw_and_the_decision_is_the_argmax_over_them() {
    let p = model_path().expect("this test needs a model file");
    let mut m = Model::load(&p, 1, 128).expect("load model");
    let vocab = m.cfg.vocab;
    let ids = m.tok.encode("The capital of France is");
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
    assert!((sum - 1.0).abs() > 1.0, "the scores sum to {sum}: this is not the raw projection");
    // and the token the engine generates first is the argmax over them
    let stop: Vec<u32> = m.tok.id_of("<|im_end|>").into_iter().collect();
    let g = m.generate("The capital of France is", 1, &stop);
    assert_eq!(g.ids[0] as usize, Model::argmax_scores(&a), "the generated token is not the argmax of the scores");
}
