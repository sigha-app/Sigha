//! `cargo xtask test-errors`: how many errors the test target has, held to a ratchet.
//!
//! `cargo check` does not compile `#[cfg(test)]` code, so a test module can name a
//! constant the tree never declared and no check gate sees it. That is how
//! `POW_TWO` sat in `kernel.rs` naming a thing that existed at no commit.
//!
//! The number is a ratchet and not a pin. A pin fails in both directions, which is
//! right for a count of tests and wrong for a count of errors while the test target is
//! being repaired: every push that removes one would have to raise the number in the
//! same commit or go red for improving. So:
//!
//! - a count above the recorded one fails: nothing may add errors;
//! - a count below it passes and the recorded number moves down to what was measured,
//!   so the line only ever tightens;
//! - a command that does not report a count at all fails, because a broken invocation
//!   that reads as zero is the one failure this gate exists to prevent.

use std::path::Path;
use std::process::Command;

const PIN: &str = "gates/test-errors.tsv";

/// The errors the library test target has, as `cargo test --no-run` counts them.
///
/// The count comes from the compiler's own summary line and not from counting `error`
/// lines: the summary is the number rustc stands behind, and a grep over the output
/// counts the summary line itself and reads one too high - the difference between 542
/// and 543 that two agents spent a morning on.
fn measure(root: &Path) -> Result<usize, String> {
    let out = Command::new("cargo")
        .args(["test", "-p", "burhan", "--lib", "--offline", "--no-run"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("could not run cargo test --no-run: {e}"))?;
    let text = String::from_utf8_lossy(&out.stderr);
    if out.status.success() {
        return Ok(0);
    }
    let mut last: Option<usize> = None;
    for line in text.lines() {
        let Some(rest) = line.split("due to ").nth(1) else { continue };
        let Some(num) = rest.split_whitespace().next() else { continue };
        if let Ok(n) = num.parse::<usize>() {
            last = Some(n);
        }
    }
    match last {
        Some(n) => Ok(n),
        None => Err(format!(
            "cargo test --no-run failed without reporting a count, so this is not a measurement: {}",
            text.lines().rev().take(3).collect::<Vec<_>>().join(" / ")
        )),
    }
}

fn recorded(root: &Path) -> Result<usize, String> {
    let path = root.join(PIN);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let mut f = line.split('\t');
        if f.next() == Some("burhan-lib-tests") {
            return f
                .next()
                .and_then(|v| v.parse().ok())
                .ok_or_else(|| format!("{PIN}: the row carries no number"));
        }
    }
    Err(format!("{PIN}: no row for `burhan-lib-tests`"))
}

fn write(root: &Path, n: usize) -> Result<(), String> {
    let path = root.join(PIN);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = String::new();
    for line in text.lines() {
        if line.starts_with("burhan-lib-tests\t") {
            out.push_str(&format!("burhan-lib-tests\t{n}\n"));
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    std::fs::write(&path, out).map_err(|e| format!("{}: {e}", path.display()))
}

pub fn run(args: &[String]) -> i32 {
    let write_mode = args.iter().any(|a| a == "--write");
    let root = match std::env::current_dir() {
        Ok(root) => root,
        Err(e) => {
            eprintln!("test-errors: {e}");
            return 2;
        }
    };
    let now = match measure(&root) {
        Ok(n) => n,
        Err(e) => {
            eprintln!("test-errors: {e}");
            return 2;
        }
    };
    if write_mode {
        return match write(&root, now) {
            Ok(()) => {
                println!("test-errors: recorded {now}");
                0
            }
            Err(e) => {
                eprintln!("test-errors: {e}");
                1
            }
        };
    }
    let was = match recorded(&root) {
        Ok(n) => n,
        Err(e) => {
            eprintln!("test-errors: {e}");
            return 2;
        }
    };
    if now > was {
        eprintln!("test-errors: {now} errors in the library test target, and the ratchet is at {was}");
        return 1;
    }
    if now < was {
        if let Err(e) = write(&root, now) {
            eprintln!("test-errors: {e}");
            return 1;
        }
        println!("test-errors: {was} -> {now}, and the ratchet moved down with it");
        return 0;
    }
    println!("test-errors: {now}, unchanged");
    0
}
