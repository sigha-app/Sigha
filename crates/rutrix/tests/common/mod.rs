//! What the command-line tests share: a corpus of a given size, a scratch directory, and
//! one `train lm` run that keeps its checkpoint out of the tree.
//!
//! These drive the binary instead of the library because what they check is the command's
//! own reading of its arguments and its environment: the step count a run ends at, and the
//! shapes it refuses before the loop starts.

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
