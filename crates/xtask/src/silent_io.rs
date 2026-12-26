//! Writes that report nothing: `.ok()` and `let _ =` on a filesystem call.
//!
//! A write that fails and says nothing leaves a tree that looks healthy and a file that is not
//! there. On 25 December one of these sat in `mpeg4_decode.rs`: a debug dump to a fixed
//! `/tmp/partial.yuv`, with `.ok()` on the end. On windows the path is not a directory, the
//! write fails, and nothing said so. The dump was a debug aid and the swallow was still a lost
//! report, which is the class this counts.
//!
//! What counts: a call to one of the names in `CALLS` whose result is dropped with `.ok()` or
//! `let _ =`. What does not: the same call with its result returned, matched with `?`, or read
//! with `if let Err`/`if let Ok`; a call inside `#[cfg(test)]`; and anything under a directory
//! named `examples`, `tests` or `benches` - a test may write where it likes, and a developer
//! script is not the program.
//!
//! The count is pinned per file in `PINNED`, with the reason that file's sites may stay. The
//! pin fails in both directions: above it is a site the tree gained and nobody wrote down,
//! below it is a pin that stayed where it was while the tree moved, and a pin above the tree
//! measures nothing.

use std::path::Path;

const USAGE: &str = "usage: cargo xtask silent-io [--list] [--check]";

/// The filesystem calls whose failure is worth hearing about when the result is dropped.
///
/// `File::create(` covers `std::fs::File::create(` and `fs::File::create(`: it is one match per
/// call, not one per spelling.
const CALLS: &[&str] = &[
    "fs::write(",
    "fs::write_all(",
    "fs::create(",
    "fs::create_dir(",
    "fs::create_dir_all(",
    "fs::rename(",
    "fs::remove_file(",
    "fs::remove_dir(",
    "fs::remove_dir_all(",
    "fs::copy(",
    "fs::hard_link(",
    "fs::set_permissions(",
    "File::create(",
];

/// Where a pinned file lives: the program a person runs, or a tool that builds or checks it.
#[derive(Clone, Copy, PartialEq)]
enum Role {
    Program,
    Tool,
}

/// (file, sites, how many of them are behind a feature or a variable, role, why they may stay)
///
/// A file with no entry and a site in it is a failure: the scan's job is to make a new swallow
/// something somebody writes down, not something the tree grows quietly. The role is what turns
/// the count into a risk: a swallow in the program is a user's file that is not there, and a
/// swallow in a tool is a developer reading the tool's own output.
const PINNED: &[(&str, usize, usize, Role, &str)] = &[
    (
        "crates/burhan/src/bin/macro-check.rs",
        1,
        0,
        Role::Tool,
        "removing the script it wrote in the platform's temporary directory, after the measurement came back",
    ),
    (
        "crates/lawha/src/demo.rs",
        18,
        0,
        Role::Program,
        "the demo writes the files it is a demo of, into a directory it made a line earlier, and its own output says whether it ran",
    ),
    (
        "crates/lawha/src/fs_tree.rs",
        4,
        0,
        Role::Program,
        "the window's remembered folder and picker directory; a preference that cannot be written leaves the last one in place",
    ),
    (
        "crates/lawha/src/recents.rs",
        2,
        0,
        Role::Program,
        "the recent files list, the same kind of preference as the window's folder",
    ),
    (
        "crates/lawha/src/session.rs",
        1,
        0,
        Role::Program,
        "pinned and it is a lost report: the atomic save returns nothing when the rename fails, and the next one is this file",
    ),
    (
        "crates/rutrix/src/model.rs",
        1,
        0,
        Role::Program,
        "pinned and it is a lost report: `save` returns nothing when the write fails, and the next one is this file",
    ),
    (
        "crates/sigha-codecs/src/ocr/ocr.rs",
        3,
        2,
        Role::Program,
        "the devtools dumps behind RUTRIX_VIT_DUMP and RUTRIX_OUT, and the checkpoint removed once the run finished",
    ),
    (
        "crates/sigha-codecs/src/ocr/vit.rs",
        1,
        1,
        Role::Program,
        "a devtools dump behind RUTRIX_VIT_DUMP, written only when the variable is set",
    ),
    (
        "crates/sigha-fuzz/src/main.rs",
        7,
        0,
        Role::Tool,
        "the fuzz tool's work directory, findings and case files; the tool prints its own progress and is not the program",
    ),
    (
        "crates/sigha-squashfs/src/launcher.rs",
        6,
        0,
        Role::Program,
        "cache directories removed before they are replaced; the extract that follows reports its own failure",
    ),
    (
        "crates/sigha-xorsat/src/bin/xorsat.rs",
        1,
        0,
        Role::Tool,
        "pinned and it is a lost report: `--out` says nothing when the write fails, and the next one is this file",
    ),
    (
        "crates/xtask/src/gates.rs",
        1,
        0,
        Role::Tool,
        "a `Drop` that removes the target directory a check built; a destructor has nobody to return to",
    ),
    (
        "crates/xtask/src/matrix_check.rs",
        3,
        0,
        Role::Tool,
        "the matrix check's own temporary files, removed after the run",
    ),
    (
        "crates/xtask/src/queue.rs",
        8,
        0,
        Role::Tool,
        "the queue's bookkeeping files; the command prints what it did with the branch",
    ),
];

struct Site {
    file: String,
    line: usize,
    text: String,
}

pub fn run(args: &[String]) -> i32 {
    let mut list = false;
    for arg in args {
        match arg.as_str() {
            "--list" => list = true,
            "--check" => {}
            other => {
                eprintln!("silent-io: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return 2;
            }
        }
    }
    let root = match crate::repo_root() {
        Some(root) => root,
        None => {
            eprintln!("silent-io: not inside the repository");
            return 2;
        }
    };
    let found = sites(&root);
    let mut files: Vec<(String, usize)> = Vec::new();
    for site in &found {
        match files.iter_mut().find(|(file, _)| *file == site.file) {
            Some((_, count)) => *count += 1,
            None => files.push((site.file.clone(), 1)),
        }
    }
    files.sort();
    if list {
        for site in &found {
            println!("{}:{}  {}", site.file, site.line, site.text);
        }
    }
    println!("silent-io: {} sites in {} files", found.len(), files.len());
    let mut wrong = 0;
    for (file, measured) in &files {
        match PINNED.iter().find(|(pinned, _, _, _, _)| pinned == file) {
            Some((_, pinned, _, _, why)) => {
                if pinned != measured {
                    eprintln!("silent-io: {file}: pinned {pinned}, measured {measured} ({why})");
                    wrong += 1;
                }
            }
            None => {
                eprintln!("silent-io: {file}: {measured} site(s) and no pin, so nobody wrote down why they stay");
                wrong += 1;
            }
        }
    }
    for (pinned, count, _, _, _) in PINNED {
        if !files.iter().any(|(file, _)| file == pinned) {
            eprintln!("silent-io: {pinned}: pinned {count} and the file has none, so the pin measures nothing");
            wrong += 1;
        }
    }
    let pinned: usize = PINNED.iter().map(|(_, count, _, _, _)| count).sum();
    let gated: usize = PINNED.iter().map(|(_, _, gated, _, _)| gated).sum();
    let program: usize = PINNED.iter().filter(|(_, _, _, role, _)| *role == Role::Program).map(|(_, count, _, _, _)| count).sum();
    let tools: usize = PINNED.iter().filter(|(_, _, _, role, _)| *role == Role::Tool).map(|(_, count, _, _, _)| count).sum();
    if wrong > 0 {
        eprintln!("silent-io: {wrong} disagreement(s) between the pin and the tree");
        return 1;
    }
    println!(
        "silent-io: pinned {pinned}, measured {}: {} in the program, {gated} of those behind a feature or a variable, {tools} in tools",
        found.len(),
        program - gated
    );
    0
}

/// Every site under `crates/`, in file and offset order.
fn sites(root: &Path) -> Vec<Site> {
    let mut found = Vec::new();
    let mut stack = vec![root.join("crates")];
    let mut files = Vec::new();
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if name == "target" || name == "examples" || name == "tests" || name == "benches" {
                    continue;
                }
                stack.push(path);
                continue;
            }
            if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                files.push(path);
            }
        }
    }
    files.sort();
    for path in files {
        let Ok(text) = std::fs::read_to_string(&path) else { continue };
        let masked = crate::scan::mask(&text);
        let regions = test_regions(&masked);
        for at in swallowed(&masked) {
            if regions.iter().any(|(start, end)| *start <= at && at < *end) {
                continue;
            }
            let line = text[..at].matches('\n').count() + 1;
            let text = text.lines().nth(line - 1).unwrap_or("").trim().to_string();
            found.push(Site {
                file: path.strip_prefix(root).unwrap_or(&path).display().to_string(),
                line,
                text,
            });
        }
    }
    found.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));
    found
}

/// The offsets of calls in `masked` whose result is dropped.
fn swallowed(masked: &str) -> Vec<usize> {
    let mut found = Vec::new();
    for call in CALLS {
        let mut from = 0;
        while let Some(at) = masked[from..].find(call) {
            let start = from + at;
            from = start + call.len();
            if found.contains(&start) {
                continue;
            }
            let open = start + call.len() - 1;
            let Some(close) = closing(masked, open, '(', ')') else { continue };
            let after = masked[close + 1..].trim_start();
            let dropped = after.starts_with(".ok()");
            let statement_start = masked[..start]
                .rfind([';', '{', '}'])
                .map(|i| i + 1)
                .unwrap_or(0);
            let bound = masked[statement_start..start].contains("let _ =");
            if dropped || bound {
                found.push(start);
            }
        }
    }
    found.sort_unstable();
    found
}

/// The regions of `masked` that are inside a `#[cfg(test)]` item.
///
/// An attribute with no body before the next `;` is an item with no body, and it excludes
/// nothing.
fn test_regions(masked: &str) -> Vec<(usize, usize)> {
    let mut regions = Vec::new();
    let mut from = 0;
    while let Some(at) = masked[from..].find("#[cfg(test") {
        let start = from + at;
        from = start + 1;
        let Some(brace) = masked[start..].find('{').map(|i| start + i) else { break };
        if masked[start..brace].contains(';') {
            continue;
        }
        if let Some(close) = closing(masked, brace, '{', '}') {
            regions.push((start, close + 1));
        }
    }
    regions
}

/// The index of the bracket that closes the one at `open`.
fn closing(masked: &str, open: usize, left: char, right: char) -> Option<usize> {
    let mut depth = 0i32;
    for (at, c) in masked[open..].char_indices() {
        if c == left {
            depth += 1;
        } else if c == right {
            depth -= 1;
            if depth == 0 {
                return Some(open + at);
            }
        }
    }
    None
}

#[cfg(test)]
mod silent_io_tests {
    use super::*;

    fn found(source: &str) -> usize {
        swallowed(&crate::scan::mask(source)).len()
    }

    #[test]
    fn a_write_with_ok_on_the_end_is_a_site() {
        assert_eq!(found("fn f() { std::fs::write(\"a\", b).ok(); }"), 1);
    }

    #[test]
    fn a_write_bound_to_an_underscore_is_a_site() {
        assert_eq!(found("fn f() { let _ = std::fs::remove_file(p); }"), 1);
    }

    #[test]
    fn a_write_that_is_returned_is_not_a_site() {
        assert_eq!(found("fn f() -> std::io::Result<()> { std::fs::write(\"a\", b)?; Ok(()) }"), 0);
        assert_eq!(found("fn f() { if let Err(why) = std::fs::write(\"a\", b) { eprintln!(\"{why}\"); } }"), 0);
    }

    #[test]
    fn a_swallow_inside_a_test_module_is_not_a_site() {
        let source = "#[cfg(test)]\nmod tests {\n    fn f() { std::fs::write(\"a\", b).ok(); }\n}\n";
        let masked = crate::scan::mask(source);
        let regions = test_regions(&masked);
        assert_eq!(regions.len(), 1, "one test region");
        assert_eq!(swallowed(&masked).len(), 1, "the call is there");
        assert!(regions[0].0 <= swallowed(&masked)[0] && swallowed(&masked)[0] < regions[0].1, "and it is inside the region");
    }

    #[test]
    fn ok_on_something_that_is_not_a_write_is_not_a_site() {
        assert_eq!(found("fn f() { std::env::var(\"X\").ok().map(|p| std::fs::File::create(p).expect(\"open\")); }"), 0);
    }

    #[test]
    fn a_swallow_inside_a_string_is_not_a_site() {
        assert_eq!(found("fn f() { eprintln!(\"std::fs::write(p).ok()\"); }"), 0);
    }

    /// The tree matches the pin: the gate this command is, as a test the suite runs.
    #[test]
    fn the_tree_matches_the_pin() {
        let Some(root) = crate::repo_root() else { return };
        let found = sites(&root);
        let pinned: usize = PINNED.iter().map(|(_, count, _, _, _)| count).sum();
        assert_eq!(found.len(), pinned, "silent-io sites in the tree: {} pinned, {} found", pinned, found.len());
    }
}
