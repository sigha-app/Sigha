//! Every `#[ignore]` in the tree is a test that does not run, and nothing counts them.
//!
//! The rule `CONTRIBUTING.md` sets is that a test which cannot run declares itself where the
//! runner can see it. A declaration nobody enumerates is a declaration in a comment: this tree
//! went from 8 to 4 ignored tests in one pull request and no file changed to say so, and an
//! ignored test that names a file nothing produces reads exactly like one that names a file a
//! person can fetch.
//!
//! So the ignores are a table, and the table is compared both ways: an ignore added without a
//! row fails, and a row whose ignore is gone fails too.

use std::fs;
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok()).map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            if p.file_name().and_then(|s| s.to_str()) == Some("target") {
                continue;
            }
            rs_files(&p, out);
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

fn ignores() -> Vec<String> {
    let mut files = Vec::new();
    rs_files(&root().join("crates"), &mut files);
    let mut out = Vec::new();
    for f in files {
        let Ok(text) = fs::read_to_string(&f) else { continue };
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
            let path = f.strip_prefix(root()).unwrap_or(&f).to_string_lossy().to_string();
            out.push(format!("{path}\t{name}\t{reason}"));
        }
    }
    out
}

#[test]
fn every_ignore_has_a_row_and_every_row_has_an_ignore() {
    let found = ignores();
    let table = root().join("gates/ignored.tsv");
    let text = fs::read_to_string(&table).unwrap_or_default();
    let mut recorded: Vec<String> = text
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| l.trim_end().to_string())
        .collect();
    let mut missing: Vec<String> = found.iter().filter(|i| !recorded.contains(i)).cloned().collect();
    missing.sort();
    recorded.retain(|r| !found.contains(r));
    recorded.sort();
    assert!(
        missing.is_empty() && recorded.is_empty(),
        "gates/ignored.tsv does not describe the tree.\n\
         ignored tests with no row ({}):\n{}\n\
         rows with no ignored test ({}):\n{}",
        missing.len(),
        missing.join("\n"),
        recorded.len(),
        recorded.join("\n")
    );
}
