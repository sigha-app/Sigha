//! `cargo xtask test-count`: how many tests each target has, held to the number
//! recorded for it.
//!
//! On 14 December three tests in this tree lost their `#[test]` attribute to a
//! bad edit. The file still ran, the tests were still in it, and the suite
//! printed `279 passed; 0 failed`. Nothing in the tree could see it: a test
//! without the attribute is a function nobody calls, and a suite that runs fewer
//! tests than it has still reports success.
//!
//! The number a target's `--list` prints is the one thing that moves when that
//! happens. It is a listing, not a run, so the check costs a build and nothing
//! else. `gates/test-count.tsv` holds what each target listed, and the gate fails
//! in both directions: a target that lists fewer tests than its row says, and a
//! target that lists more, because a number nobody raised is a pin that has
//! stopped describing the tree. A `tests/*.rs` file with no row fails too, so a
//! new test file cannot arrive unpinned.

use std::path::Path;
use std::process::Command;

const TABLE: &str = "gates/test-count.tsv";

/// The crates whose tests are counted. `burhan` is where the incident was, and
/// it is the crate whose tests are a product rather than a harness: every one of
/// them states a claim. The rest of the tree can be added here crate by crate as
/// their counts are settled, and each addition is one row per target.
const CRATES: &[&str] = &["burhan"];

struct Row {
    crate_name: String,
    target: String,
    count: usize,
}

/// Every test target of one crate: `--lib`, then each `tests/*.rs`.
fn targets(root: &Path, crate_name: &str) -> Vec<String> {
    let mut out = vec!["--lib".to_string()];
    let dir = root.join("crates").join(crate_name).join("tests");
    if crate_name == "rutrix" {
        // The root package keeps its integration tests at the top.
        let top = root.join("tests");
        out.extend(test_files(&top).into_iter().map(|n| format!("--test={n}")));
    }
    out.extend(test_files(&dir).into_iter().map(|n| format!("--test={n}")));
    out
}

fn test_files(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = match std::fs::read_dir(dir) {
        Ok(entries) => entries
            .filter_map(|e| e.ok())
            .filter(|e| e.path().extension().is_some_and(|x| x == "rs"))
            .map(|e| e.path().file_stem().unwrap_or_default().to_string_lossy().to_string())
            .collect(),
        Err(_) => Vec::new(),
    };
    names.sort();
    names
}

/// What one target lists, or why it could not be listed.
///
/// `cargo test -- --list` prints one line per test, `name: test`, and one
/// `N tests, 0 benchmarks` line at the end. Only the former are counted: a
/// benchmark is not a test and a doctest is not in a target's listing.
fn listed(root: &Path, crate_name: &str, target: &str) -> Result<usize, String> {
    let mut cmd = Command::new("cargo");
    cmd.current_dir(root).args(["test", "-p", crate_name, target, "--", "--list"]);
    let out = cmd.output().map_err(|e| format!("cannot run cargo for {crate_name} {target}: {e}"))?;
    if !out.status.success() {
        let why = String::from_utf8_lossy(&out.stderr);
        let last = why.lines().rev().find(|l| !l.trim().is_empty()).unwrap_or("no output");
        return Err(format!("{crate_name} {target} does not list: {last}"));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    Ok(text.lines().filter(|l| l.trim_end().ends_with(": test")).count())
}

fn read_table(path: &Path) -> Result<Vec<Row>, String> {
    let text = match std::fs::read_to_string(path) {
        Ok(t) => t,
        Err(e) => return Err(format!("cannot read {}: {e}", path.display())),
    };
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split('\t');
        let (Some(c), Some(t), Some(n)) = (parts.next(), parts.next(), parts.next()) else {
            return Err(format!("{}: a row is `crate<TAB>target<TAB>count`: {line}", path.display()));
        };
        let count: usize = n
            .trim()
            .parse()
            .map_err(|_| format!("{}: `{n}` is not a count", path.display()))?;
        rows.push(Row { crate_name: c.to_string(), target: t.to_string(), count });
    }
    Ok(rows)
}

pub fn run(args: &[String]) -> i32 {
    let mut write = false;
    for a in args {
        match a.as_str() {
            "--write" => write = true,
            "--check" => write = false,
            other => {
                eprintln!("xtask test-count: unknown argument `{other}`");
                return 2;
            }
        }
    }
    let root = crate::repo_root().unwrap_or_else(|| std::path::PathBuf::from("."));

    let mut rows: Vec<Row> = Vec::new();
    for c in CRATES {
        for t in targets(&root, c) {
            match listed(&root, c, &t) {
                Ok(n) => rows.push(Row { crate_name: (*c).to_string(), target: t, count: n }),
                Err(e) => {
                    eprintln!("xtask test-count: {e}");
                    return 2;
                }
            }
        }
    }
    if rows.is_empty() {
        eprintln!("xtask test-count: no target listed a test, so this would compare nothing");
        return 2;
    }

    if write {
        let mut text = String::from(
            "# How many tests each target lists, one row each: `cargo xtask test-count` reads\n\
             # the number off `cargo test -- --list` and `--write` records what it read.\n\
             # A row is `crate<TAB>target<TAB>count`. The gate fails in both directions: a\n\
             # target that lists fewer tests than its row (a test lost its `#[test]`, which\n\
             # a green suite cannot see), and a target that lists more (a number nobody\n\
             # raised has stopped describing the tree). A `tests/*.rs` file with no row fails.\n",
        );
        for r in &rows {
            text.push_str(&format!("{}\t{}\t{}\n", r.crate_name, r.target, r.count));
        }
        let path = root.join(TABLE);
        if let Err(e) = std::fs::write(&path, text) {
            eprintln!("xtask test-count: cannot write {}: {e}", path.display());
            return 2;
        }
        println!("xtask test-count: {} row(s) written to {TABLE}", rows.len());
        return 0;
    }

    let recorded = match read_table(&root.join(TABLE)) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("xtask test-count: {e}");
            return 2;
        }
    };
    let mut failures = 0usize;
    for r in &rows {
        let pinned = recorded
            .iter()
            .find(|x| x.crate_name == r.crate_name && x.target == r.target);
        match pinned {
            None => {
                eprintln!(
                    "xtask test-count: {} {} lists {} test(s) and has no row in {TABLE}",
                    r.crate_name, r.target, r.count
                );
                failures += 1;
            }
            Some(p) if p.count != r.count => {
                let how = if r.count < p.count {
                    "a test that lost its `#[test]` is a function nobody calls, and the suite stays green"
                } else {
                    "a number nobody raised has stopped describing the tree"
                };
                eprintln!(
                    "xtask test-count: {} {} lists {} test(s) where {TABLE} pins {} - {how}",
                    r.crate_name, r.target, r.count, p.count
                );
                failures += 1;
            }
            Some(_) => {}
        }
    }
    for p in &recorded {
        if !rows.iter().any(|r| r.crate_name == p.crate_name && r.target == p.target) {
            eprintln!(
                "xtask test-count: {} {} is pinned in {TABLE} and the tree no longer has it",
                p.crate_name, p.target
            );
            failures += 1;
        }
    }
    if failures > 0 {
        eprintln!(
            "xtask test-count: {failures} row(s) disagree with the listing; `cargo xtask test-count --write` records what the tree has now, and a count that fell is the one to look at before you write it"
        );
        return 1;
    }
    let total: usize = rows.iter().map(|r| r.count).sum();
    println!(
        "xtask test-count: {} target(s), {total} test(s) listed, every one of them pinned in {TABLE}",
        rows.len()
    );
    0
}
