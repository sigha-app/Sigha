//! What the command-line tests share: a corpus of a given size, a scratch directory, and
//! one `train lm` run that keeps its checkpoint out of the tree.
//!
//! These drive the binary instead of the library because what they check is the command's
//! own reading of its arguments and its environment: the step count a run ends at, and the
//! shapes it refuses before the loop starts.

#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A corpus of exactly `bytes` bytes: the validation split has to hold one window, and
/// nothing else here is about the text.
pub fn corpus(dir: &Path, bytes: usize) -> PathBuf {
    let path = dir.join("corpus.txt");
    let mut text = String::with_capacity(bytes + 64);
    while text.len() < bytes {
        text.push_str("the quick brown fox jumps over the lazy dog and then some more text ");
    }
    std::fs::write(&path, &text.as_bytes()[..bytes]).expect("write the corpus");
    path
}

pub fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("rutrix-lm-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the scratch directory");
    dir
}

/// One `train lm` run in `dir`, with the checkpoint kept out of the tree.
pub fn run_lm(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_rutrix"));
    cmd.arg("train").arg("lm").args(args);
    cmd.current_dir(dir);
    cmd.env("SAVE", dir.join("lm.bin"));
    cmd.env("EVAL_EVERY", "0");
    for (key, value) in env {
        cmd.env(key, value);
    }
    cmd.output().expect("run the binary")
}

// ---------------------------------------------------------------------------------------
// A model built from a seed, with no file behind it.
//
// The weights come from `Rng::new(seed)` and `Model::from_weights` assembles them, so a test
// runs from a number instead of a download. The shape is small on purpose: one layer, 32-wide
// embeddings, a 256-byte vocabulary - small enough that the whole target finishes in a fraction
// of a second, and real enough that the forward pass is a forward pass and not zeros.

use rutrix::model::{Config, LayerWeights, Model, Weights};
use rutrix::tok::Tokenizer;
use rutrix::train::rng::Rng;

/// The vocabulary a seeded model carries: the 256 byte tokens every byte-level BPE needs, and
/// nothing else. It is built the same way the GGUF reader builds one, through `from_parts`.
pub fn vocab() -> Tokenizer {
    let table = rutrix::tok::byte_to_char_table();
    let tokens: Vec<String> = (0..256).map(|b| table[b].to_string()).collect();
    Tokenizer::from_parts(tokens, &[], "", None).expect("a byte vocab is a valid tokenizer")
}

pub fn config(vocab: usize) -> Config {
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
pub fn weights(cfg: &Config, seed: u64) -> Weights {
    let mut rng = Rng::new(seed);
    let n_embd = cfg.n_embd;
    let n_ff = cfg.n_ff;
    let q_rows = cfg.n_head * cfg.head_dim;
    let kv_rows = cfg.n_kv * cfg.head_dim;
    let fill = |rng: &mut Rng, n: usize| -> Vec<f32> { (0..n).map(|_| rng.normal() * 0.05).collect() };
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
    Weights { embd: fill(&mut rng, cfg.vocab * n_embd), out: None, out_norm: vec![1.0; n_embd], layers }
}

/// A model from one seed, on one thread, with a 32-token window.
pub fn seeded_model(seed: u64) -> Model {
    seeded_model_with(seed, 1, 32)
}

/// The same, with the thread count and the window named by the caller: the prefill path writes
/// its cache per thread, and a test about that has to be able to ask for four.
pub fn seeded_model_with(seed: u64, threads: usize, ctx: usize) -> Model {
    let tok = vocab();
    let cfg = config(tok.vocab_len());
    let w = weights(&cfg, seed);
    Model::from_weights(cfg, tok, w, threads, ctx).expect("a model from a seed")
}
