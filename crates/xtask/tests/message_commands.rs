//! A message that names a command has to name one that exists.
//!
//! Three times in one night a message told its reader to run something that is not
//! there: a writer flag that did not exist, a check that was never wired, and
//! `burhan-index --inventory` before the binary was named `index`. The reader of a
//! failure message already has
//! something wrong; a message that points at a command that does not exist tells
//! them they are holding it wrong, and they go looking for the mistake in their
//! own work.
//!
//! The two tests below read the tree and refuse a name that resolves to nothing:
//! every `burhan-<name>` in the sources is a binary the workspace builds or a
//! crate it has, and every `cargo xtask <word>` is a subcommand of `xtask`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// The repository root, two levels above this crate.
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().expect("the repository root")
}

/// Every `.rs` file under `crates/`, in a stable order.
fn sources(root: &Path) -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "rs") {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(&root.join("crates"), &mut out);
    out.sort();
    out
}

/// The binaries the workspace builds: a file under `src/bin/` is a binary named
/// after the file, which is the rule `cargo` follows and the rule a message that
/// names a command has to follow too.
fn binaries(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for crate_dir in std::fs::read_dir(root.join("crates")).expect("crates/").flatten() {
        let bin_dir = crate_dir.path().join("src/bin");
        for entry in std::fs::read_dir(bin_dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.extension().is_some_and(|e| e == "rs") {
                if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                    out.insert(stem.to_string());
                }
            }
        }
    }
    out
}

/// The crates the workspace has, by directory name.
fn crates(root: &Path) -> BTreeSet<String> {
    std::fs::read_dir(root.join("crates"))
        .expect("crates/")
        .flatten()
        .filter(|e| e.path().is_dir())
        .filter_map(|e| e.file_name().to_str().map(|s| s.to_string()))
        .collect()
}

/// The subcommands `xtask` dispatches, read out of its own `main.rs`.
fn subcommands(root: &Path) -> BTreeSet<String> {
    let text = std::fs::read_to_string(root.join("crates/xtask/src/main.rs")).expect("main.rs");
    let mut out = BTreeSet::new();
    for line in text.lines() {
        let mut rest = line;
        while let Some(at) = rest.find("Some(\"") {
            rest = &rest[at + 6..];
            if let Some(end) = rest.find('"') {
                out.insert(rest[..end].to_string());
                rest = &rest[end..];
            }
        }
    }
    out
}

/// Names that are not commands: the artifact's format tag, a design paper, and
/// the target names cargo prints, which are a crate's name with a suffix.
fn is_not_a_command(name: &str) -> bool {
    name == "burhan-"
        || name == "burhan-artifact"
        || name.ends_with(".md")
        || name.ends_with("-tests")
        || name.ends_with("-test")
        || name.ends_with("-examples")
}

#[test]
fn every_burhan_name_in_the_tree_is_a_binary_or_a_crate() {
    let root = root();
    let bins = binaries(&root);
    let crates = crates(&root);
    assert!(!bins.is_empty() && !crates.is_empty(), "the scan found no binaries or no crates");
    let mut wrong: Vec<String> = Vec::new();
    for path in sources(&root) {
        // This file quotes the names that were wrong, so it is not scanned.
        if path.file_name().is_some_and(|f| f == "message_commands.rs") {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(&path) else {
            continue;
        };
        for (n, line) in text.lines().enumerate() {
            let mut rest = line;
            while let Some(at) = rest.find("burhan-") {
                rest = &rest[at..];
                let name: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_lowercase() || *c == '-' || *c == '_')
                    .collect();
                let after = &rest[name.len()..];
                rest = &rest[name.len().max(1)..];
                if name.is_empty() || is_not_a_command(&name) {
                    continue;
                }
                // A name that ends in `.md` is a file, not a command.
                if after.starts_with(".md") {
                    continue;
                }
                if !bins.contains(&name) && !crates.contains(&name) {
                    let file = path.strip_prefix(&root).unwrap_or(&path);
                    wrong.push(format!("{}:{}: `{name}`", file.display(), n + 1));
                }
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "these messages name a `burhan-` binary or crate that does not exist, so the reader is sent \
         to a command they cannot run:\n{}",
        wrong.join("\n")
    );
}

#[test]
fn every_cargo_xtask_in_a_message_is_a_subcommand() {
    let root = root();
    let subs = subcommands(&root);
    assert!(
        subs.len() > 10,
        "the subcommand scan found {} names, which is not the dispatcher",
        subs.len()
    );
    let mut wrong: Vec<String> = Vec::new();
    for path in sources(&root) {
        let Ok(text) = std::fs::read_to_string(&path) else {
            continue;
        };
        for (n, line) in text.lines().enumerate() {
            let mut rest = line;
            while let Some(at) = rest.find("cargo xtask ") {
                rest = &rest[at + "cargo xtask ".len()..];
                let word: String =
                    rest.chars().take_while(|c| c.is_ascii_lowercase() || *c == '-').collect();
                if word.is_empty() || subs.contains(&word) {
                    continue;
                }
                let file = path.strip_prefix(&root).unwrap_or(&path);
                wrong.push(format!("{}:{}: `cargo xtask {word}`", file.display(), n + 1));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "these messages name an `xtask` subcommand that the dispatcher does not have:\n{}",
        wrong.join("\n")
    );
}
