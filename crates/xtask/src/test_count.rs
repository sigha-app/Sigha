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
//!
//! The targets are the workspace's own answer, asked with `cargo metadata`, and not a
//! list kept here. That is what it took to see them all: the list used to be `--lib` and
//! `tests/*.rs` of one crate, so a bin with tests in it was outside the table - a new bin
//! arrived, its tests ran, and the total this check prints did not move. A target that
//! lists a test and has no row is refused now, which is the same shape as `no-scripts`:
//! what exists is caught, and what is new is said out loud.

use std::path::Path;
use std::process::Command;

const TABLE: &str = "gates/test-count.tsv";

struct Row {
    crate_name: String,
    target: String,
    count: usize,
}

/// `cargo metadata`, which is the workspace's own account of what it contains.
fn metadata(root: &Path) -> Result<crate::json::Json, String> {
    let out = Command::new("cargo")
        .args(["metadata", "--format-version", "1", "--no-deps"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "cargo metadata exited {}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr).lines().next().unwrap_or("")
        ));
    }
    crate::json::parse(&String::from_utf8_lossy(&out.stdout))
}

/// Every target of the workspace a `cargo test` can select: each crate's `--lib`, each of
/// its bins, and each of its integration test files.
///
/// Examples, benches and the build script are not here: `cargo test` does not run their
/// tests as tests of the package, and a target that cannot be selected cannot be pinned.
/// The answer is the metadata's, so a crate, a bin or a test file added tomorrow is in
/// this list without an edit here.
fn targets_of(meta: &crate::json::Json) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    for p in meta.get("packages").and_then(|v| v.as_arr()).unwrap_or(&[]) {
        let Some(crate_name) = p.get("name").and_then(|n| n.as_str()) else { continue };
        for t in p.get("targets").and_then(|v| v.as_arr()).unwrap_or(&[]) {
            let Some(name) = t.get("name").and_then(|n| n.as_str()) else { continue };
            let kinds: Vec<&str> = t
                .get("kind")
                .and_then(|k| k.as_arr())
                .unwrap_or(&[])
                .iter()
                .filter_map(|k| k.as_str())
                .collect();
            let target = if kinds
                .iter()
                .any(|k| matches!(*k, "lib" | "rlib" | "dylib" | "proc-macro"))
            {
                "--lib".to_string()
            } else if kinds.contains(&"bin") {
                format!("--bin={name}")
            } else if kinds.contains(&"test") {
                format!("--test={name}")
            } else {
                continue;
            };
            out.push((crate_name.to_string(), target));
        }
    }
    out.sort();
    out.dedup();
    out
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

    let meta = match metadata(&root) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("xtask test-count: {e}");
            return 2;
        }
    };
    // Every target is listed, including the ones that list no test: a target whose row
    // pins tests and which now lists none is the shape this check exists for, and it
    // cannot be told from a target that is gone unless the listing says which it is.
    let mut seen: Vec<Row> = Vec::new();
    for (c, t) in targets_of(&meta) {
        match listed(&root, &c, &t) {
            Ok(n) => seen.push(Row { crate_name: c, target: t, count: n }),
            Err(e) => {
                eprintln!("xtask test-count: {e}");
                return 2;
            }
        }
    }
    let rows: Vec<Row> = seen
        .iter()
        .filter(|r| r.count > 0)
        .map(|r| Row { crate_name: r.crate_name.clone(), target: r.target.clone(), count: r.count })
        .collect();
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
        if rows.iter().any(|r| r.crate_name == p.crate_name && r.target == p.target) {
            continue;
        }
        // A row can stop matching for two reasons, and they are not the same news: the
        // target is gone, or the target is still there and lists no test at all - which
        // is what a test losing its `#[test]` looks like from here.
        match seen.iter().find(|r| r.crate_name == p.crate_name && r.target == p.target) {
            Some(_) => eprintln!(
                "xtask test-count: {} {} is pinned in {TABLE} at {} and the target now lists no test at all",
                p.crate_name, p.target, p.count
            ),
            None => eprintln!(
                "xtask test-count: {} {} is pinned in {TABLE} and the tree no longer has it",
                p.crate_name, p.target
            ),
        }
        failures += 1;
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

#[cfg(test)]
mod tests {
    use super::*;

    /// A bin with tests is a target. The enumeration reads every kind of target the
    /// metadata names - the lib, each bin, each integration test file - and not the two
    /// the table used to hold. That is the fix: `burhan --bin recall` arrived with seven
    /// tests and the table did not move, because nothing asked what the workspace had.
    #[test]
    fn every_kind_of_target_the_metadata_names_is_enumerated() {
        let meta = crate::json::parse(
            r#"{"packages":[
                {"name":"alpha","targets":[
                    {"name":"alpha","kind":["lib"]},
                    {"name":"alpha","kind":["bin"]},
                    {"name":"helper","kind":["bin"]},
                    {"name":"alpha","kind":["test"]},
                    {"name":"readme","kind":["test"]},
                    {"name":"alpha","kind":["example"]},
                    {"name":"build-script-build","kind":["custom-build"]}
                ]}
            ]}"#,
        )
        .expect("the fixture parses");
        let found = targets_of(&meta);
        let want: Vec<(String, String)> = vec![
            ("alpha".into(), "--bin=alpha".into()),
            ("alpha".into(), "--bin=helper".into()),
            ("alpha".into(), "--lib".into()),
            ("alpha".into(), "--test=alpha".into()),
            ("alpha".into(), "--test=readme".into()),
        ];
        assert_eq!(found, want, "a lib, each bin and each test file, and nothing else");
    }
}
