//! `cargo xtask ignored`: every `#[ignore]` in the tree, the test it is on, and the reason it
//! gave, in one table the gate compares both ways.
//!
//! The rule `CONTRIBUTING.md` sets is that a test which cannot run declares itself where the
//! runner can see it. A declaration nobody enumerates is a declaration in a comment: this tree
//! went from 8 to 4 ignored tests in one pull request and no file changed to say so, and an
//! ignored test that names a file nothing produces reads exactly like one that names a file a
//! person can fetch.
//!
//! `gates/ignored.tsv` is written here and nowhere else. `--write` records what is in the tree;
//! the comparison lives in `crates/xtask/tests/ignore_table.rs`, which runs in `cargo test` and
//! fails in both directions - an `#[ignore]` with no row, and a row with no `#[ignore]`.
//!
//! The reason is part of the record, because the reason is the whole claim: a test that says it
//! needs a file and a test that says it is slow are two different facts about the tree, and a
//! table that keeps only the name cannot tell them apart.

use std::path::{Path, PathBuf};

const TABLE: &str = "gates/ignored.tsv";

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok()).map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            // `target` holds copies of these sources and no test of its own.
            if p.file_name().and_then(|s| s.to_str()) == Some("target") {
                continue;
            }
            rs_files(&p, out);
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

/// The rows the tree holds, in the order the table writes them: by path, then by name.
pub fn rows(root: &Path) -> Vec<String> {
    let mut files = Vec::new();
    rs_files(&root.join("crates"), &mut files);
    files.sort();
    let mut out = Vec::new();
    for f in files {
        let Ok(text) = std::fs::read_to_string(&f) else { continue };
        let lines: Vec<&str> = text.lines().collect();
        for (i, line) in lines.iter().enumerate() {
            let t = line.trim_start();
            if !t.starts_with("#[ignore") {
                continue;
            }
            let reason = t
                .split_once('=')
                .map(|(_, r)| r.trim().trim_end_matches(']').trim().trim_matches('"').to_string())
                .unwrap_or_default();
            let name = lines[i..]
                .iter()
                .find_map(|l| l.trim_start().strip_prefix("fn "))
                .and_then(|rest| rest.split(['(', '<']).next())
                .unwrap_or("<no fn follows>")
                .to_string();
            let path = f.strip_prefix(root).unwrap_or(&f).to_string_lossy().to_string();
            out.push(format!("{path}\t{name}\t{reason}"));
        }
    }
    out.sort();
    out
}

/// A reason is the third column of a row, so a tab or a newline in it is a row that breaks
/// silently - the same shape of failure this table exists to catch.
fn check_columns(rows: &[String]) -> Result<(), String> {
    for r in rows {
        let cols = r.split('\t').count();
        if cols != 3 {
            return Err(format!("a row has {cols} columns, not 3: {r:?}"));
        }
        if r.contains('\n') {
            return Err(format!("a row carries a newline: {r:?}"));
        }
    }
    Ok(())
}

pub fn run(args: &[String]) -> i32 {
    // `--root DIR` is for a tree that is not the repository: a test writes one in a temporary
    // directory, adds an `#[ignore]` to it, and requires the row to appear there. Without it the
    // only way to test this command is to write into the real tree while other tests read it.
    let mut root = crate::repo_root().unwrap_or_else(|| PathBuf::from("."));
    let mut write = false;
    let mut at = 0;
    while at < args.len() {
        match args[at].as_str() {
            "--write" => write = true,
            "--root" => match args.get(at + 1) {
                Some(dir) => {
                    root = PathBuf::from(dir);
                    at += 1;
                }
                None => {
                    eprintln!("usage: cargo xtask ignored --write [--root DIR]");
                    return 2;
                }
            },
            other => {
                eprintln!("usage: cargo xtask ignored --write [--root DIR]  (not `{other}`)");
                return 2;
            }
        }
        at += 1;
    }
    if !write {
        eprintln!("usage: cargo xtask ignored --write [--root DIR]");
        return 2;
    }
    let rows = rows(&root);
    if let Err(e) = check_columns(&rows) {
        eprintln!("xtask ignored: {e}");
        return 2;
    }
    let mut out = String::from(
        "# Every `#[ignore]` in the tree: the file, the test, and the reason it gave.\n\
         #\n\
         # A row says what the declaration says, and `crates/xtask/tests/ignore_table.rs`\n\
         # compares the two in both directions - an `#[ignore]` with no row, and a row with no\n\
         # `#[ignore]` - so a test that starts skipping itself is a red test until the table\n\
         # says so. Rewritten by `cargo xtask ignored --write`.\n",
    );
    for r in &rows {
        out.push_str(r);
        out.push('\n');
    }
    let path = root.join(TABLE);
    if let Err(e) = std::fs::write(&path, out) {
        eprintln!("xtask ignored: cannot write {}: {e}", path.display());
        return 2;
    }
    println!("xtask ignored: {} row(s) written to {TABLE}", rows.len());
    0
}
