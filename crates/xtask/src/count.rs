//! `cargo xtask count`: the counter a number in a pull request comes from.
//!
//! Every number this prints is a row of `gates/counts/*.tsv`, and every row says
//! the commit, the metric, the scope, the value, the unit and the site. A number
//! without its unit is how "474 files" and "33 files with a non-ASCII byte" got
//! quoted against each other as a contradiction; they were two units, not two
//! answers.
//!
//! What the counter refuses to do is as much of the point as what it prints:
//!
//! - it refuses a tree that is not clean, because two numbers from different
//!   commits compared without anybody noticing is the failure it exists to stop;
//! - it prints a metric whose value is zero, because a skipped row reads as a
//!   measurement nobody took;
//! - and it checks its own scope against `find` and `wc` on every run, so the
//!   row that says how many files were counted is not the counter grading its own
//!   homework.
//!
//! Rows are sorted, and the same commit and scope twice produce the same bytes.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const HEADER: &str = "# sha\tmetric\tscope\tvalue\tunit\tsite";

/// The scope this run counted, and the files in it.
struct Scope {
    /// The glob as it is written in the row, so the row can be re-run.
    glob: &'static str,
    files: Vec<PathBuf>,
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

fn scope(root: &Path) -> Scope {
    let mut files = Vec::new();
    walk(&root.join("crates"), &mut files);
    files.sort();
    Scope {
        glob: "crates/**/*.rs",
        files,
    }
}

/// `git rev-parse HEAD`, and whether the tree is clean.
fn head(root: &Path) -> Result<(String, bool), String> {
    let git = |args: &[&str]| -> Result<String, String> {
        let out = std::process::Command::new("git")
            .arg("-C")
            .arg(root)
            .args(args)
            .output()
            .map_err(|e| format!("git did not run: {e}"))?;
        if !out.status.success() {
            return Err(format!("git {args:?} failed"));
        }
        Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    let sha = git(&["rev-parse", "HEAD"])?;
    let dirty = !git(&["status", "--porcelain"])?.is_empty();
    Ok((sha, dirty))
}

/// The count `find` and `wc` give for the same scope, for the independent check.
fn by_the_shell(root: &Path) -> Result<(u64, u64), String> {
    let find = std::process::Command::new("sh")
        .arg("-c")
        .arg("find crates -name '*.rs' | wc -l")
        .current_dir(root)
        .output()
        .map_err(|e| format!("find did not run: {e}"))?;
    let bytes = std::process::Command::new("sh")
        .arg("-c")
        .arg("find crates -name '*.rs' -print0 | xargs -0 cat | wc -c")
        .current_dir(root)
        .output()
        .map_err(|e| format!("wc did not run: {e}"))?;
    let files: u64 = String::from_utf8_lossy(&find.stdout)
        .trim()
        .parse()
        .map_err(|_| "find | wc -l did not print a number".to_string())?;
    let bytes: u64 = String::from_utf8_lossy(&bytes.stdout)
        .trim()
        .parse()
        .map_err(|_| "cat | wc -c did not print a number".to_string())?;
    Ok((files, bytes))
}

/// One row: the metric, the scope it was counted over, the value, the unit, and
/// the site the value came from.
fn row(sha: &str, metric: &str, scope: &str, value: u64, unit: &str, site: &str) -> String {
    format!("{sha}\t{metric}\t{scope}\t{value}\t{unit}\t{site}")
}

/// `read_to_string` in one file: the distinct lines that carry it, and how many
/// times it appears. A file read twice on one line is two calls and one site.
fn reads(text: &str) -> (u64, u64) {
    let mut sites = 0;
    let mut calls = 0;
    for line in text.lines() {
        let n = line.matches("read_to_string").count() as u64;
        if n > 0 {
            sites += 1;
            calls += n;
        }
    }
    (sites, calls)
}

/// `format!` written inside a loop body: the number of sites, counted by tracking
/// brace depth against the loops that are open at that depth.
fn formats_in_loops(text: &str) -> u64 {
    let mut open: Vec<usize> = Vec::new(); // brace depth of each open loop body
    let mut depth = 0usize;
    let mut pending_loop = false;
    let mut sites = 0u64;
    for line in text.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("for ") || trimmed.starts_with("while ") || trimmed.starts_with("loop ") {
            pending_loop = true;
        }
        let mut in_string = false;
        let mut chars = line.chars().peekable();
        while let Some(c) = chars.next() {
            match c {
                '"' if !in_string => in_string = true,
                '"' => in_string = false,
                '\\' if in_string => {
                    chars.next();
                }
                '{' if !in_string => {
                    depth += 1;
                    if pending_loop {
                        open.push(depth);
                        pending_loop = false;
                    }
                }
                '}' if !in_string => {
                    if open.last() == Some(&depth) {
                        open.pop();
                    }
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
        }
        if !open.is_empty() {
            sites += line.matches("format!").count() as u64;
        }
    }
    sites
}

fn read(path: &Path) -> Option<String> {
    std::fs::read_to_string(path).ok()
}

pub fn run(args: &[String]) -> i32 {
    let mut root: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut allow_dirty = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--root" => {
                i += 1;
                root = args.get(i).map(PathBuf::from);
            }
            "--out" => {
                i += 1;
                out = args.get(i).map(PathBuf::from);
            }
            "--allow-dirty" => allow_dirty = true,
            other => {
                eprintln!("xtask count: `{other}` is not an argument; it takes --root DIR, --out PATH, --allow-dirty");
                return 2;
            }
        }
        i += 1;
    }
    let root = match root.or_else(crate::repo_root) {
        Some(r) => r,
        None => {
            eprintln!("xtask count: not inside the repository, and no --root was given");
            return 2;
        }
    };
    let (sha, dirty) = match head(&root) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("xtask count: {e}");
            return 2;
        }
    };
    if dirty && !allow_dirty {
        eprintln!(
            "xtask count: the tree at {sha} is not clean, so a number counted here is a number \
             about a tree that exists only on this disk; commit or pass --allow-dirty"
        );
        return 2;
    }
    let scope = scope(&root);
    let mut rows: Vec<String> = Vec::new();
    let mut bytes: u64 = 0;
    for file in &scope.files {
        if let Ok(text) = std::fs::read(file) {
            bytes += text.len() as u64;
        }
    }
    rows.push(row(&sha, "files", scope.glob, scope.files.len() as u64, "files", "crates"));
    rows.push(row(&sha, "bytes", scope.glob, bytes, "bytes", "crates"));

    // The independent check, every run: the same scope through `find` and `wc`.
    match by_the_shell(&root) {
        Ok((files, shell_bytes)) => {
            if files != scope.files.len() as u64 || shell_bytes != bytes {
                eprintln!(
                    "xtask count: the counter and the shell disagree on {}: counter says {} files \
                     / {} bytes, find and wc say {} / {}",
                    scope.glob,
                    scope.files.len(),
                    bytes,
                    files,
                    shell_bytes
                );
                return 1;
            }
        }
        Err(e) => {
            eprintln!("xtask count: the independent check did not run: {e}");
            return 1;
        }
    }

    // The code metrics the perf work is measured by. Each names its own unit: a
    // site is a line, a call is an occurrence, and they are not the same number.
    let mut per_file: BTreeMap<&str, (u64, u64, u64)> = BTreeMap::new();
    for (name, path) in [
        ("matrix.rs", root.join("crates/xtask/src/matrix.rs")),
        ("laws.rs", root.join("crates/xtask/src/laws.rs")),
        ("demo.rs", root.join("crates/lawha/src/demo.rs")),
    ] {
        if let Some(text) = read(&path) {
            let (sites, calls) = reads(&text);
            per_file.insert(name, (sites, calls, formats_in_loops(&text)));
        }
    }
    for (name, (sites, calls, formats)) in per_file {
        let scope = format!("crates/**/{name}");
        rows.push(row(&sha, "read_to_string.sites", &scope, sites, "sites", name));
        rows.push(row(&sha, "read_to_string.calls", &scope, calls, "calls", name));
        rows.push(row(&sha, "format.in_loop.sites", &scope, formats, "sites", name));
    }

    rows.sort();
    let text = format!("{HEADER}\n{}\n", rows.join("\n"));
    match out {
        Some(path) => {
            if let Some(parent) = path.parent()
                && std::fs::create_dir_all(parent).is_err()
            {
                eprintln!("xtask count: could not make {}", parent.display());
                return 2;
            }
            if std::fs::write(&path, &text).is_err() {
                eprintln!("xtask count: could not write {}", path.display());
                return 2;
            }
            println!("xtask count: {} rows written to {}", rows.len(), path.display());
        }
        None => print!("{text}"),
    }
    0
}
