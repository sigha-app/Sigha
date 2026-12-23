//! Two claims about model files, and each one is a test of its own.
//!
//! `CONTRIBUTING.md` says a test that cannot run declares itself where the runner can see it.
//! On this tree nothing fetches a model file, so a declaration that says one is needed would be
//! false wherever it is written - as an `#[ignore]` reason, as a comment, or as an early `return`
//! that names the path. And the other way round: a workflow that downloads a model nothing asks
//! for is a pipeline spending time on a file the tree does not use.
//!
//! A third test used to sit here: every `#[ignore]` whose reason named a model file, against the
//! workflows that fetch one and run `--ignored`. Its condition was a substring of a reason, so on
//! a tree where no reason says that it went green on the empty list it had just built - a check
//! that passed without measuring anything. It is gone. These two are not the same check and are
//! not covered by `gates/ignored.tsv` either: the table says every `#[ignore]` has a row, and
//! says nothing about a claim of needing a model file, or about a workflow that fetches one.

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

/// Nothing in the tree declares that it needs a model file.
#[test]
fn nothing_in_the_tree_declares_that_it_needs_a_model_file() {
    let declared = declarations_that_need_a_model();
    assert!(
        declared.is_empty(),
        "no workflow fetches a model file, and these places say one is needed: {declared:#?}"
    );
}

/// No workflow fetches a model file that nothing asks for.
#[test]
fn no_workflow_fetches_a_model_that_nothing_asks_for() {
    let fetchy = workflows_that_fetch_a_model();
    assert!(
        fetchy.is_empty(),
        "no test asks for a model file, and these workflows fetch one anyway: {fetchy:#?}. \
         Either a test needs it - then it declares it - or the workflow goes"
    );
}
