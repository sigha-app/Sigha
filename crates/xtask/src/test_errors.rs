//! `cargo xtask test-errors`: how many errors each test target has, held to a ratchet each.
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

/// One target, its pin row's name, and the command that measures it.
///
/// Three rows and not one, because one number was doing the work of three: the
/// library test target was the only thing counted, `cargo test --no-run
/// --workspace` stopped at whichever target failed first, and a crate whose tests
/// did not build at all (`burhan-parse`) was in neither number. A count that mixes
/// targets stops saying which one moved, so each row names its own command.
const TARGETS: &[(&str, &[&str])] = &[
    (
        "burhan-lib-tests",
        &["test", "-p", "burhan", "--lib", "--offline", "--no-run"],
    ),
    (
        "burhan-tests",
        &["test", "-p", "burhan", "--tests", "--offline", "--no-run"],
    ),
    (
        "burhan-parse-tests",
        &["test", "-p", "burhan-parse", "--tests", "--offline", "--no-run"],
    ),
];

/// The errors one target has, as the compiler's own summary line counts them.
///
/// The count comes from the summary and not from counting `error` lines: the
/// summary is the number rustc stands behind, and a grep over the output counts
/// the summary line itself and reads one too high - the difference between 542
/// and 543 that two agents spent a morning on.
fn measure(root: &Path, args: &[&str]) -> Result<usize, String> {
    let out = Command::new("cargo")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("could not run cargo {}: {e}", args.join(" ")))?;
    let text = String::from_utf8_lossy(&out.stderr);
    if out.status.success() {
        return Ok(0);
    }
    // The sum of every target the invocation reported, not the last one: one
    // `--tests` run covers a dozen test binaries and reports a count for each
    // failing one, so "the last line" was whichever binary cargo happened to
    // reach last - 7 one minute and 218 the next on the same command. A ratchet
    // whose number depends on the order cargo finishes in is not a measurement.
    let mut total = 0usize;
    let mut reported = false;
    for line in text.lines() {
        let Some(rest) = line.split("due to ").nth(1) else { continue };
        let Some(num) = rest.split_whitespace().next() else { continue };
        if let Ok(n) = num.parse::<usize>() {
            total += n;
            reported = true;
        }
    }
    match reported.then_some(total) {
        Some(n) => Ok(n),
        None => Err(format!(
            "`cargo {}` failed without reporting a count, so this is not a measurement: {}",
            args.join(" "),
            text.lines().rev().take(3).collect::<Vec<_>>().join(" / ")
        )),
    }
}

fn read_pins(root: &Path) -> Result<std::collections::BTreeMap<String, usize>, String> {
    let path = root.join(PIN);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = std::collections::BTreeMap::new();
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let mut f = line.split('\t');
        let Some(name) = f.next() else { continue };
        let Some(n) = f.next().and_then(|v| v.parse().ok()) else {
            return Err(format!("{PIN}: the row `{name}` carries no number"));
        };
        out.insert(name.to_string(), n);
    }
    Ok(out)
}

fn write_pin(root: &Path, name: &str, n: usize) -> Result<(), String> {
    let path = root.join(PIN);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = String::new();
    let mut wrote = false;
    for line in text.lines() {
        if line.starts_with(&format!("{name}\t")) {
            out.push_str(&format!("{name}\t{n}\n"));
            wrote = true;
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    if !wrote {
        out.push_str(&format!("{name}\t{n}\n"));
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
    let pins = match read_pins(&root) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("test-errors: {e}");
            return 2;
        }
    };
    let mut red = false;
    for (name, cmd) in TARGETS {
        let now = match measure(&root, cmd) {
            Ok(n) => n,
            Err(e) => {
                eprintln!("test-errors: {name}: {e}");
                red = true;
                continue;
            }
        };
        let command = format!("cargo {}", cmd.join(" "));
        if write_mode {
            if let Err(e) = write_pin(&root, name, now) {
                eprintln!("test-errors: {e}");
                return 1;
            }
            println!("test-errors: {name}: recorded {now}  ({command})");
            continue;
        }
        let Some(&was) = pins.get(*name) else {
            eprintln!("test-errors: {PIN}: no row for `{name}`");
            red = true;
            continue;
        };
        if now > was {
            eprintln!(
                "test-errors: {name}: {now} errors and the ratchet is at {was}  ({command})"
            );
            red = true;
        } else if now < was {
            if let Err(e) = write_pin(&root, name, now) {
                eprintln!("test-errors: {e}");
                return 1;
            }
            println!("test-errors: {name}: {was} -> {now}, and the ratchet moved down  ({command})");
        } else {
            println!("test-errors: {name}: {now}, unchanged  ({command})");
        }
    }
    if red { 1 } else { 0 }
}
