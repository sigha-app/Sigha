//! `xtask loop` reads a log of rounds and counts them, and the log is a file a person writes
//! by hand. Two things a counter over a hand-written file has to survive: a line the reader
//! cannot parse, and a verdict word the three counters do not know.
//!
//! Both are the same failure the tree names elsewhere - a number that is zero for two reasons.
//! `attempts 2 · accepted 1 · rejected 0 · planned 0` reads as "one of the two was neither",
//! and `rounds: 1 in <path>` over a log with two lines reads as "one line is not a round".
//! Neither is true, and nothing in the output says a line was dropped.

use std::path::{Path, PathBuf};
use std::process::Command;

fn log_with(name: &str, text: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("rutrix-rounds-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join("loop.log");
    std::fs::write(&path, text).expect("write log");
    path
}

fn list(path: &Path) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(["loop", "list"])
        .env("ROUNDS_LOG", path)
        .output()
        .expect("run xtask loop list");
    (
        out.status.success(),
        format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)),
    )
}

fn counter(out: &str, word: &str) -> usize {
    let at = out
        .split_whitespace()
        .position(|w| w == word)
        .unwrap_or_else(|| panic!("no `{word}` in: {out}"));
    out.split_whitespace()
        .nth(at + 1)
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("`{word}` is not followed by a number in: {out}"))
}

/// Every line of the log is either a round or a line the command says it could not read. A row
/// that is silently dropped turns the attempt count into a number that is short and looks exact.
#[test]
fn a_line_the_reader_cannot_parse_is_named_not_dropped() {
    let path = log_with(
        "broken-row",
        "1 | attn | agreement | 0.9 | sha | accepted | the seed\n\
         2 | mlp | agreement | 0.8\n",
    );
    let (ok, out) = list(&path);
    assert!(
        !ok || out.contains("unreadable") || out.contains("could not read"),
        "the log has a line with four fields, the command counted one round and said nothing \
         about the other:\n{out}"
    );
}

/// The three verdict counters have to account for every attempt. A verdict word outside the
/// three is a round that was recorded and then counted nowhere, and the line it prints is
/// indistinguishable from a log with no rejected round in it.
#[test]
fn the_verdict_counters_account_for_every_attempt() {
    let path = log_with(
        "unknown-verdict",
        "1 | attn | agreement | 0.9 | sha | accepted | the seed\n\
         2 | mlp | agreement | 0.8 | sha | Accepted | the seed\n",
    );
    let (_, out) = list(&path);
    let attempts = counter(&out, "attempts");
    let counted = counter(&out, "accepted") + counter(&out, "rejected") + counter(&out, "planned");
    assert_eq!(
        counted, attempts,
        "the verdict counters add up to {counted} of {attempts} attempts, and nothing says which \
         attempt is missing:\n{out}"
    );
}
