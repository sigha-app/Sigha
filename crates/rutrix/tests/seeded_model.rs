//! A model built from a seed, with no file behind it.
//!
//! These are the tests that used to load a Qwen GGUF: the weights came from a download, the
//! pin, and more memory than a laptop has. A seed is the same input without any of that -
//! `Rng::new(n)` fills the tensors, `Model::from_weights` assembles them, and the forward pass
//! either reproduces the ids it produced on the tree that recorded them or it does not.

use rutrix::model::{Config, LayerWeights, Model, Weights};
use rutrix::tok::Tokenizer;
use rutrix::train::rng::Rng;

/// The vocabulary a seeded model carries: the 256 byte tokens every byte-level BPE needs, and
/// nothing else. It is built the same way the GGUF reader builds one, through `from_parts`.
fn vocab() -> Tokenizer {
    let table = rutrix::tok::byte_to_char_table();
    let tokens: Vec<String> = (0..256).map(|b| table[b].to_string()).collect();
    Tokenizer::from_parts(tokens, &[], "", None).expect("a byte vocab is a valid tokenizer")
}

fn config(vocab: usize) -> Config {
    Config {
        arch: "llama".to_string(),
        n_layer: 1,
        // Multiples of the Q8 block: the integer prefill path quantizes a row at a time, and a
        // row of 8 is not a row it can quantize.
        n_embd: 32,
        n_ff: 64,
        n_head: 2,
        n_kv: 2,
        head_dim: 16,
        eps: 1e-5,
        rope_base: 10_000.0,
        n_ctx_train: 64,
        vocab,
        rope_sections: [0; 4],
    }
}

/// Every tensor the config asks for, filled from one seed. The values are small and the shape
/// is the config's, so the forward pass is a real one and not a matrix of zeros.
fn weights(cfg: &Config, seed: u64) -> Weights {
    let mut rng = Rng::new(seed);
    let n_embd = cfg.n_embd;
    let n_ff = cfg.n_ff;
    let q_rows = cfg.n_head * cfg.head_dim;
    let kv_rows = cfg.n_kv * cfg.head_dim;
    let fill = |rng: &mut Rng, n: usize| -> Vec<f32> {
        (0..n).map(|_| rng.normal() * 0.05).collect()
    };
    let layers = (0..cfg.n_layer)
        .map(|_| LayerWeights {
            attn_norm: vec![1.0; n_embd],
            ffn_norm: vec![1.0; n_embd],
            wq: fill(&mut rng, q_rows * n_embd),
            wk: fill(&mut rng, kv_rows * n_embd),
            wv: fill(&mut rng, kv_rows * n_embd),
            wo: fill(&mut rng, n_embd * q_rows),
            wg: fill(&mut rng, n_ff * n_embd),
            wu: fill(&mut rng, n_ff * n_embd),
            wd: fill(&mut rng, n_embd * n_ff),
            bq: None,
            bk: None,
            bv: None,
        })
        .collect();
    Weights {
        embd: fill(&mut rng, cfg.vocab * n_embd),
        out: None,
        out_norm: vec![1.0; n_embd],
        layers,
    }
}

fn seeded_model(seed: u64) -> Model {
    let tok = vocab();
    let cfg = config(tok.vocab_len());
    let w = weights(&cfg, seed);
    Model::from_weights(cfg, tok, w, 1, 32).expect("a model from a seed")
}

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
