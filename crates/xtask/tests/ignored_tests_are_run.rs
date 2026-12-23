//! A test that declares itself `#[ignore]` says what it needs, and something has to run it.
//!
//! `CONTRIBUTING.md` says the declaration is the whole point: "A test that cannot run declares
//! itself where the runner can see it", and `cargo test -- --ignored` is then the deliberate run
//! on a machine that has the file. That sentence only holds while a runner exists that does the
//! deliberate run. Delete the workflow and the declaration keeps saying the test is handled
//! while nothing handles it - the same green light wired to nothing the declaration was written
//! to end, one level up.
//!
//! This compares the two lists: every ignored test that names a model file, against the
//! workflows that run `--ignored` after fetching one.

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
            rs_files(&p, out);
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

/// Every `#[ignore = "..."]` whose reason names a model file, as `file:line`.
fn ignored_needing_a_model() -> Vec<String> {
    let mut files = Vec::new();
    rs_files(&root().join("crates"), &mut files);
    let mut out = Vec::new();
    for f in files {
        let Ok(text) = fs::read_to_string(&f) else { continue };
        for (i, line) in text.lines().enumerate() {
            if line.trim_start().starts_with("#[ignore") && line.contains("needs models/") {
                out.push(format!("{}:{}", f.display(), i + 1));
            }
        }
    }
    out
}

/// The workflows that fetch a model and then run the ignored tests.
fn workflows_that_run_ignored() -> Vec<String> {
    let dir = root().join(".github/workflows");
    let Ok(rd) = fs::read_dir(&dir) else { return Vec::new() };
    let mut out = Vec::new();
    for e in rd.filter_map(|e| e.ok()) {
        let p = e.path();
        let Ok(text) = fs::read_to_string(&p) else { continue };
        let runs = text.lines().any(|l| l.contains("--ignored"));
        let fetches = text.lines().any(|l| l.contains("models") && l.contains("qwen"));
        if runs && fetches {
            out.push(p.file_name().and_then(|s| s.to_str()).unwrap_or("?").to_string());
        }
    }
    out
}

/// Every `needs models/` in the tree, wherever it sits: an `#[ignore]` reason is the declared
/// form, and a comment or an early `return` that names a model file is the same claim without
/// the declaration.
fn declarations_that_need_a_model() -> Vec<String> {
    let mut files = Vec::new();
    rs_files(&root().join("crates"), &mut files);
    let mut out = Vec::new();
    for f in files {
        // This file names the string it looks for, in the helper and in its own messages. A scan
        // that counted itself would fail on the tree it is meant to pass on.
        if f.file_name().and_then(|s| s.to_str()) == Some("ignored_tests_are_run.rs") {
            continue;
        }
        let Ok(text) = fs::read_to_string(&f) else { continue };
        for (i, line) in text.lines().enumerate() {
            if line.contains("needs models/") {
                out.push(format!("{}:{}", f.display(), i + 1));
            }
        }
    }
    out
}

/// The workflows that fetch a model file, whether or not they run the ignored tests.
fn workflows_that_fetch_a_model() -> Vec<String> {
    let dir = root().join(".github/workflows");
    let Ok(rd) = fs::read_dir(&dir) else { return Vec::new() };
    let mut out = Vec::new();
    for e in rd.filter_map(|e| e.ok()) {
        let p = e.path();
        let Ok(text) = fs::read_to_string(&p) else { continue };
        let fetches = text.lines().any(|l| {
            l.contains("models/") && (l.contains("curl") || l.contains("wget") || l.contains("huggingface"))
        });
        if fetches {
            out.push(p.file_name().and_then(|s| s.to_str()).unwrap_or("?").to_string());
        }
    }
    out
}

#[test]
fn an_ignored_test_that_needs_a_model_has_a_workflow_that_runs_it() {
    let ignored = ignored_needing_a_model();
    let workflows = workflows_that_run_ignored();
    if ignored.is_empty() {
        // No test declares a model file, which is the state once the checkpoint left the tree.
        // That is a claim with two other halves, and both are checked here: a test that asks for
        // a model file without an `#[ignore]` reason is the same declaration in another shape,
        // and a workflow that downloads a model nothing asks for is the same contradiction one
        // level up. The empty case is a confirmation, not silence.
        let declared = declarations_that_need_a_model();
        assert!(
            declared.is_empty(),
            "no `#[ignore]` reason names a model file, and these places do: {declared:#?}"
        );
        let fetchy = workflows_that_fetch_a_model();
        assert!(
            fetchy.is_empty(),
            "no test asks for a model file, and these workflows fetch one anyway: {fetchy:#?}. \
             Either a test needs it - then it declares it - or the workflow goes"
        );
        return;
    }
    assert!(
        !workflows.is_empty(),
        "{} ignored test(s) declare that they need a model file, and no workflow both fetches one \
         and runs `--ignored`, so nothing runs them: {ignored:#?}",
        ignored.len()
    );
}
