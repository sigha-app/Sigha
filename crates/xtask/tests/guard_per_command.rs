//! The staleness guard is per command, and `ignored --write` is the case that shows why.
//!
//! The guard refuses when the binary is older than the newest source in the tree, because a
//! command that answers from a compiled copy would answer about a tree nobody is looking at.
//! For a command that reads the tree at run time the refusal cannot be cleared: cargo has
//! nothing to relink, the binary keeps its mtime, and `cargo build -p xtask` - the advice the
//! refusal prints - leaves the same refusal standing. `ignored --write` is that command: it was
//! asked to record an `#[ignore]` added after the build and could not.
//!
//! Two things are checked here. The list of guarded commands is compared against the modules
//! that compile a file in, in both directions, so a module that starts embedding tree content
//! cannot quietly leave the guard. And the workflow itself is run on a tree of its own: an
//! `#[ignore]` in a file written after the binary was built, `ignored --write`, and the row has
//! to be there - with no `cargo build` and no `touch` in between.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The commands `main.rs` declares as answering from a compiled copy.
fn guarded_commands(main: &str) -> Vec<String> {
    let line = main
        .lines()
        .find(|l| l.contains("const COMPILED_IN"))
        .expect("main.rs declares COMPILED_IN, and this test reads it from the source");
    let open = line.find("&[\"").expect("the list opens with a string") + 2;
    let close = line[open..].find(']').expect("the list closes") + open;
    line[open + 1..close]
        .split(',')
        .map(|s| s.trim().trim_matches('"').to_string())
        .filter(|s| !s.is_empty())
        .collect()
}

/// The command `main.rs` dispatches to `module`, read from the dispatch line itself.
fn command_for(main: &str, module: &str) -> Option<String> {
    let needle = format!("{module}::");
    for line in main.lines() {
        if !line.contains(&needle) {
            continue;
        }
        let Some(at) = line.find("Some(\"") else { continue };
        let rest = &line[at + 6..];
        let end = rest.find('"')?;
        return Some(rest[..end].to_string());
    }
    None
}

#[test]
fn every_module_that_compiles_a_file_in_has_its_command_guarded() {
    let main = fs::read_to_string(root().join("crates/xtask/src/main.rs")).expect("main.rs");
    let guarded = guarded_commands(&main);
    let mut problems: Vec<String> = Vec::new();

    let dir = root().join("crates/xtask/src");
    let mut modules: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("the source directory")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("rs"))
        .collect();
    modules.sort();

    for path in &modules {
        let Ok(text) = fs::read_to_string(path) else { continue };
        // A doc comment naming `include_str!` is a sentence about another module, not a file
        // this one carries: the check reads code lines only.
        let compiles_in = text.lines().any(|line| {
            let code = line.trim_start();
            !code.starts_with("//")
                && (code.contains("include_str!(") || code.contains("include_bytes!("))
        });
        if !compiles_in {
            continue;
        }
        let module = path.file_stem().and_then(|s| s.to_str()).unwrap_or("?");
        match command_for(&main, module) {
            Some(cmd) if guarded.contains(&cmd) => {}
            Some(cmd) => problems.push(format!(
                "`{module}` compiles a file into the binary, and its command `{cmd}` is not in \
                 COMPILED_IN, so a stale binary of it would answer about another tree"
            )),
            None => problems.push(format!(
                "`{module}` compiles a file into the binary and no dispatch line in main.rs names \
                 it, so there is no command to guard"
            )),
        }
    }

    for cmd in &guarded {
        if command_for(&main, cmd).as_deref() != Some(cmd.as_str()) && !main.contains(&format!("Some(\"{cmd}\")")) {
            problems.push(format!("`{cmd}` is declared in COMPILED_IN and is not a command"));
        }
    }

    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// The bug, end to end, on a tree that is not this one: an `#[ignore]` written after the binary
/// was built has to be recorded by `ignored --write`, with no build and no `touch` in between.
///
/// The tree is a temporary directory so the run cannot race the other tests that read this
/// repository, and so the test needs nothing built beforehand: `cargo test` builds the binary,
/// the file is written after it, and that is exactly the condition the guard used to refuse.
#[test]
fn ignored_write_records_an_ignore_added_after_the_binary_was_built() {
    let tmp = std::env::temp_dir().join(format!("xtask-guard-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("crates/probe/src")).expect("the probe tree");
    fs::create_dir_all(tmp.join("gates")).expect("the table directory");
    fs::write(
        tmp.join("crates/probe/src/lib.rs"),
        "#[test]\n#[ignore = \"needs a file nothing in the tree produces\"]\nfn probe() {}\n",
    )
    .expect("write the probe");

    let out = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(["ignored", "--write", "--root"])
        .arg(&tmp)
        .output()
        .expect("run xtask ignored --write");
    let table = fs::read_to_string(tmp.join("gates/ignored.tsv")).unwrap_or_default();
    let recorded = table.contains("crates/probe/src/lib.rs") && table.contains("probe");

    let _ = fs::remove_dir_all(&tmp);

    assert!(
        out.status.success(),
        "`ignored --write` refused on a tree whose `#[ignore]` is newer than the binary; it said: {}",
        String::from_utf8_lossy(&out.stderr).trim()
    );
    assert!(
        recorded,
        "`ignored --write` ran and did not record the row; the table was: {table}"
    );
}
