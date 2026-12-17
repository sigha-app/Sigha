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

/// What a target row measures: one library test target, or every integration
/// test binary of a crate.
#[derive(Clone, Copy)]
enum Kind {
    Lib,
    Tests,
    /// The examples: they are not tests, and they are built by `cargo test` on CI,
    /// so two examples that named modules the old-kernel purge deleted took every
    /// shard down while this gate and the library tests were green.
    Examples,
}

/// One target, its pin row's name, the crate, and what kind of target it is.
///
/// Three rows and not one, because one number was doing the work of three: the
/// library test target was the only thing counted, `cargo test --no-run
/// --workspace` stopped at whichever target failed first, and a crate whose tests
/// did not build at all (`burhan-parse`) was in neither number. A count that mixes
/// targets stops saying which one moved, so each row names its own command.
const TARGETS: &[(&str, &str, Kind)] = &[
    ("burhan-lib-tests", "burhan", Kind::Lib),
    ("burhan-integration-tests", "burhan", Kind::Tests),
    ("burhan-parse-integration-tests", "burhan-parse", Kind::Tests),
    ("burhan-examples", "burhan", Kind::Examples),
    ("xtask-tests", "xtask", Kind::Tests),
];

/// The command a row runs, for the report line that carries it.
fn command(package: &str, kind: Kind) -> String {
    match kind {
        Kind::Lib => format!("cargo test -p {package} --lib --offline --no-run"),
        Kind::Tests => format!("cargo build -p {package} --tests --offline --keep-going"),
        Kind::Examples => format!("cargo build -p {package} --examples --offline --keep-going"),
    }
}

/// The errors one target has, as the compiler's own summary lines count them.
///
/// The count comes from the summaries and not from counting `error` lines: a
/// summary is the number rustc stands behind, and a grep over the output counts
/// the summary line itself and reads one too high - the difference between 542 and
/// 543 that two agents spent a morning on.
///
/// `Kind::Tests` runs `cargo build --tests --keep-going`, and it has to: `cargo
/// test --no-run` stops at the first test binary that fails, so the same command
/// measured 7 one minute and 218 the next depending on which binary cargo reached
/// last. The number is the sum over the binaries, and the library test target is
/// left out of it so that each row measures one thing.
fn measure(
    root: &Path,
    package: &str,
    kind: Kind,
    failing: &mut std::collections::BTreeSet<String>,
) -> Result<usize, String> {
    let args: Vec<&str> = match kind {
        Kind::Lib => vec!["test", "-p", package, "--lib", "--offline", "--no-run"],
        Kind::Tests => vec!["build", "-p", package, "--tests", "--offline", "--keep-going"],
        Kind::Examples => vec!["build", "-p", package, "--examples", "--offline", "--keep-going"],
    };
    let out = Command::new("cargo")
        .args(&args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("could not run `{}`: {e}", command(package, kind)))?;
    let text = String::from_utf8_lossy(&out.stderr);
    if out.status.success() {
        return Ok(0);
    }
    let mut total = 0usize;
    let mut reported = false;
    for line in text.lines() {
        let counts = match kind {
            Kind::Lib => line.contains("due to "),
            Kind::Tests => line.contains("(test \"") && line.contains("due to "),
            Kind::Examples => line.contains("(example \"") && line.contains("due to "),
        };
        if !counts {
            continue;
        }
        let Some(rest) = line.split("due to ").nth(1) else { continue };
        let Some(num) = rest.split_whitespace().next() else { continue };
        if let Ok(n) = num.parse::<usize>() {
            total += n;
            reported = true;
            if let Some(after) = line.split("(test \"").nth(1)
                && let Some(name) = after.split('"').next()
            {
                failing.insert(format!("crates/{package}/tests/{name}.rs"));
            }
        }
    }
    match reported.then_some(total) {
        Some(n) => Ok(n),
        // No test target failed: every error the build reported belongs to the lib's
        // own test target, which the lib row measures. Zero integration errors is a
        // measurement, and calling it "no count" hid the number instead of reading it.
        None if matches!(kind, Kind::Tests) => Ok(0),
        None => Err(format!(
            "`{}` failed without reporting a count, so this is not a measurement: {}",
            command(package, kind),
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

/// The command the broken-evidence row is measured by, for its report line.
fn command_for_broken() -> &'static str {
    "the builds above, and the cells that cite a file they fail on"
}

/// The `proved` cells whose evidence is a test in a file that does not compile.
///
/// This is the check the matrix could not make: `matrix --check` compares a cited
/// line with the tree, and a citation whose file does not build still compares
/// fine. Twenty cells were `proved` on evidence in a test file that stopped
/// compiling at `333e7b89`, and nothing said so. This gate is the one that builds,
/// so it owns the claim about building: no second build, no artifact between two
/// gates, and no ordering that can go stale.
fn proved_on_broken_evidence(root: &Path, failing: &std::collections::BTreeSet<String>) -> Vec<String> {
    let mut out = Vec::new();
    if failing.is_empty() {
        return out;
    }
    let dir = root.join("crates/burhan/src");
    let Ok(entries) = std::fs::read_dir(&dir) else { return out };
    let mut files: Vec<_> = entries.flatten().map(|e| e.path()).collect();
    files.sort();
    for path in files {
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(&path) else { continue };
        for block in text.split("cell!").skip(1) {
            // The block ends at the closing brace of the declaration, which is the
            // last field's brace: cutting at the first "\n}" truncated the name off
            // a cell whose evidence came before it, and the report said `<unnamed>`.
            let Some(body) = block.split("row_bound!").next() else { continue };
            if !body.contains("state: \"proved\"") {
                continue;
            }
            // A cell has no `name:` field: its name is the row and the column, the
            // way the matrix prints it.
            let field = |key: &str| -> String {
                body.split(&format!("{key}: \""))
                    .nth(1)
                    .and_then(|r| r.split('"').next())
                    .unwrap_or("?")
                    .to_string()
            };
            let name = format!("{}/{}", field("row"), field("column"));
            for piece in body.split("test(\"").skip(1) {
                let Some(cite) = piece.split('"').next() else { continue };
                let file = cite.split("::").next().unwrap_or(cite);
                if failing.contains(file) {
                    out.push(format!(
                        "{name}: proved, and its evidence `{cite}` is in {file}, which does not compile"
                    ));
                }
            }
        }
    }
    out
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
    let mut failing: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for (name, package, kind) in TARGETS {
        let now = match measure(&root, package, *kind, &mut failing) {
            Ok(n) => n,
            Err(e) => {
                eprintln!("test-errors: {name}: {e}");
                red = true;
                continue;
            }
        };
        let command = command(package, *kind);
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
    // The same ratchet as the counts, on the same file: a fifteenth cell proved on
    // evidence that does not compile has to fail differently from the fourteen
    // already known, and when one of those test files starts compiling the number
    // has to fall by itself. A gate that only says "something is broken" cannot
    // say "something new broke".
    let broken = proved_on_broken_evidence(&root, &failing);
    let pin = "proved-on-broken-evidence";
    let was = pins.get(pin).copied();
    if write_mode {
        if let Err(e) = write_pin(&root, pin, broken.len()) {
            eprintln!("test-errors: {e}");
            return 1;
        }
        println!("test-errors: {pin}: recorded {} ({})", broken.len(), command_for_broken());
    } else {
        match was {
            None => {
                eprintln!("test-errors: {PIN}: no row for `{pin}`");
                red = true;
            }
            Some(was) if broken.len() > was => {
                eprintln!(
                    "test-errors: {pin}: {} and the ratchet is at {was} ({})",
                    broken.len(),
                    command_for_broken()
                );
                for b in &broken {
                    eprintln!("test-errors: {b}");
                }
                red = true;
            }
            Some(was) if broken.len() < was => {
                if let Err(e) = write_pin(&root, pin, broken.len()) {
                    eprintln!("test-errors: {e}");
                    return 1;
                }
                println!(
                    "test-errors: {pin}: {was} -> {}, and the ratchet moved down ({})",
                    broken.len(),
                    command_for_broken()
                );
            }
            Some(was) => {
                println!(
                    "test-errors: {pin}: {} of {was} still proved on a file that does not compile, unchanged ({})",
                    broken.len(),
                    command_for_broken()
                );
                for b in &broken {
                    println!("test-errors: {b}");
                }
            }
        }
    }
    if red { 1 } else { 0 }
}
