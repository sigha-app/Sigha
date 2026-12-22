//! `xtask writers --check`: every file under `gates/` has a writer, and the list of
//! writers is derived instead of typed.
//!
//! WHY THIS EXISTS: a gate that compares a file against the tree is only as good as the
//! command that writes the file. `gates/unclosed.tsv` went stale on a pull request that
//! added one library entry and nobody had counted that file among the ones a library edit
//! moves; the list of writers was a paragraph in `CONTRIBUTING.md`, so a new file under
//! `gates/` was a file whose writer nobody had to name. This gate is that list, derived
//! from the tree on every run.
//!
//! HOW A WRITER IS DERIVED, and it is a search and not a judgement: a file under `gates/`
//! is written by the module that names its path and has a `--write` mode, preferring the
//! module named after the file (`trust.tsv` is `trust.rs`). When no module names the path
//! and writes, the file is written by a person, and `gates/writers.tsv` carries the reason
//! it has to be - an input list, or a column of reasons a writer would have to invent.
//!
//! WHAT IT REFUSES: a file under `gates/` with no row in the ledger; a row that names no
//! writer; a command the tree does not offer for that file; a hand row with no reason; and
//! a row for a file that is gone. The first one is the point - a new file in `gates/`
//! cannot land without saying who writes it, and the failure names the file, the modules
//! that read it, and the commands the tree offers.
//!
//! WHAT IT CANNOT DECIDE, said here rather than discovered later: a module can name a path
//! because it reads the file, and a module can have a `--write` mode for a different file,
//! so `decisions --write` is offered for `gates/tautologies.tsv` and does not write it. The
//! ledger's note says which one it is, and the row is a person's decision among the
//! commands the tree offers. What the gate guarantees is that no file is unaccounted for,
//! not that a wrong command was caught - and the check that reads the file is the one that
//! catches a row whose contents went stale.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const GATES: &str = "gates";
const LEDGER: &str = "gates/writers.tsv";
const XTASK: &str = "crates/xtask/src";
const OTHER: &str = "crates/burhan/src";
/// What a module has to say to be a module that writes its file.
const WRITES: [&str; 3] = ["\"--write\"", "--write-probes", "\"--apply\""];

/// A name without its separators: `test-count.tsv` is written by `test_count.rs`, and the
/// dash is not a difference.
fn flat(name: &str) -> String {
    name.chars().filter(|c| *c != '-' && *c != '_').collect()
}

struct Row {
    path: String,
    writer: String,
    note: String,
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|entry| entry.path()).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            walk(&path, out);
        } else {
            out.push(path);
        }
    }
}

fn gate_files() -> Result<Vec<String>, String> {
    let mut paths = Vec::new();
    walk(Path::new(GATES), &mut paths);
    if paths.is_empty() {
        return Err(format!("{GATES}: no files"));
    }
    Ok(paths
        .into_iter()
        .filter_map(|path| path.to_str().map(|s| s.to_string()))
        .filter(|path| path != LEDGER)
        .collect())
}

/// Every module's name and source: the search space for the writer.
fn modules() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for root in [XTASK, OTHER] {
        let mut paths = Vec::new();
        walk(Path::new(root), &mut paths);
        for path in paths {
            if path.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&path) else { continue };
            let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else { continue };
            let name = match path.components().any(|c| c.as_os_str() == "bin") {
                true => format!("bin/{stem}"),
                false => stem.to_string(),
            };
            out.push((name, text));
        }
    }
    out
}

/// The subcommand each xtask module answers to, read from the dispatch in `main.rs`.
fn dispatch() -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let Ok(text) = std::fs::read_to_string(Path::new(XTASK).join("main.rs")) else { return out };
    for line in text.lines() {
        let line = line.trim();
        let Some(rest) = line.strip_prefix("Some(\"") else { continue };
        let Some((name, after)) = rest.split_once("\")") else { continue };
        let Some(call) = after.split_once("std::process::exit(") else { continue };
        let Some((module, _)) = call.1.split_once("::") else { continue };
        let module = module.trim();
        if !module.is_empty() {
            out.insert(module.to_string(), name.to_string());
        }
    }
    out
}

/// The command that runs a module, in the shape a reader can paste.
fn command(module: &str, dispatch: &BTreeMap<String, String>) -> String {
    if let Some(name) = dispatch.get(module) {
        return format!("cargo xtask {name} --write");
    }
    let stem = module.strip_prefix("bin/").unwrap_or(module);
    format!("cargo run -p burhan --bin {stem} -- --write-probes")
}

/// The commands the tree offers for a file: every module that names its path and has a
/// write mode. A file named after its module is derived on its own; a file that two
/// modules name, or that no module is named after, is a decision and the ledger holds it.
fn offered(path: &str, modules: &[(String, String)], dispatch: &BTreeMap<String, String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for (name, text) in modules {
        if !text.contains(path) || !WRITES.iter().any(|mark| text.contains(mark)) {
            continue;
        }
        let command = command(name, dispatch);
        if !out.contains(&command) {
            out.push(command);
        }
    }
    out
}

/// The writer the tree derives for a file: the module named after it, when that module
/// names the path and writes. `None` means a person has to say which command it is, and
/// the row the ledger holds is that decision.
fn writer(path: &str, modules: &[(String, String)], dispatch: &BTreeMap<String, String>) -> Option<String> {
    let stem = flat(Path::new(path).file_stem().and_then(|s| s.to_str()).unwrap_or(""));
    modules
        .iter()
        .filter(|(name, text)| {
            flat(name.trim_start_matches("bin/")) == stem
                && text.contains(path)
                && WRITES.iter().any(|mark| text.contains(mark))
        })
        .map(|(name, _)| command(name, dispatch))
        .next()
}

/// The modules that read a file without writing it, named in the failure so the reader
/// knows where to look for the command that should.
fn readers(path: &str, modules: &[(String, String)]) -> Vec<String> {
    modules
        .iter()
        .filter(|(_, text)| text.contains(path))
        .map(|(name, _)| name.clone())
        .collect()
}

fn ledger() -> Result<Vec<Row>, String> {
    let Ok(text) = std::fs::read_to_string(LEDGER) else { return Ok(Vec::new()) };
    let mut out = Vec::new();
    for line in text.lines() {
        if line.trim_start().starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 3 {
            return Err(format!("{LEDGER}: `{line}` is not path, writer, note"));
        }
        out.push(Row {
            path: fields[0].trim().to_string(),
            writer: fields[1].trim().to_string(),
            note: fields[2].trim().to_string(),
        });
    }
    Ok(out)
}

pub fn run(args: &[String]) -> i32 {
    let write = args.iter().any(|a| a == "--write");
    if !write && !args.iter().all(|a| a == "--check") {
        eprintln!("writers: the modes are --check and --write");
        return 2;
    }
    let files = match gate_files() {
        Ok(files) => files,
        Err(error) => {
            eprintln!("writers: {error}");
            return 2;
        }
    };
    let modules = modules();
    if modules.is_empty() {
        eprintln!("writers: no module source was read, so no writer can be named");
        return 2;
    }
    let dispatch = dispatch();
    let old = match ledger() {
        Ok(old) => old,
        Err(error) => {
            eprintln!("writers: {error}");
            return 2;
        }
    };
    if write {
        let mut body = String::from(
            "# Every file under `gates/`, and the command that writes it. `cargo xtask writers\n\
             # --write` derives this file from the tree: a module that names a path and has a\n\
             # write mode is its writer, preferring the module named after it. `hand` is a file\n\
             # a person writes, and the note says why a writer would be worse than the person.\n\
             # path<TAB>writer<TAB>note\n",
        );
        let mut written = 0usize;
        for path in &files {
            let derived = writer(path, &modules, &dispatch);
            let kept = old.iter().find(|row| &row.path == path);
            let (writer_cell, note) = match derived {
                Some(command) => (command, String::from("derived: the module named after the file names it and has a write mode")),
                None => match kept {
                    Some(row) if !row.writer.is_empty() => (row.writer.clone(), row.note.clone()),
                    _ => {
                        let offered = offered(path, &modules, &dispatch);
                        let note = match offered.is_empty() {
                            true => String::from("no module writes it: say why a person does"),
                            false => format!("a decision: the tree offers {}", offered.join(" and ")),
                        };
                        (String::new(), note)
                    }
                },
            };
            body.push_str(&format!("{path}\t{writer_cell}\t{note}\n"));
            written += 1;
        }
        if let Err(error) = std::fs::write(LEDGER, body) {
            eprintln!("writers: {LEDGER} cannot be written: {error}");
            return 2;
        }
        println!("writers: {written} file(s) under {GATES} written to {LEDGER}; run `--check` for the verdict");
        return 0;
    }
    let mut failures: Vec<String> = Vec::new();
    for path in &files {
        let derived = writer(path, &modules, &dispatch);
        let Some(row) = old.iter().find(|row| &row.path == path) else {
            let named = readers(path, &modules);
            let where_to_look = match named.is_empty() {
                true => "nothing in the tree names it at all, so it is either an input or a file that left its reader behind".to_string(),
                false => format!("read by {}", named.join(", ")),
            };
            let expected = match &derived {
                Some(command) => format!("the command that should write it is `{command}`"),
                None => "no module writes it, so the row says `hand` and the note says why a person writes it".to_string(),
            };
            failures.push(format!(
                "{path} is not in {LEDGER} - {where_to_look}; {expected}"
            ));
            continue;
        };
        let options = offered(path, &modules, &dispatch);
        match row.writer.as_str() {
            "" => {
                let offered = match options.is_empty() {
                    true => "no module names it and writes, so the row says `hand` and the note says why a person writes it".to_string(),
                    false => format!("the commands the tree offers are {}", options.join(" and ")),
                };
                failures.push(format!(
                    "{path} is in {LEDGER} with no writer named - {offered}"
                ));
            }
            "hand" if row.note.is_empty() => failures.push(format!(
                "{path} is written by hand and {LEDGER} gives no reason; say why a writer would be worse than the person"
            )),
            "hand" => {}
            named if !options.iter().any(|command| command == named) => {
                let offered = match options.is_empty() {
                    true => "no module names it and writes".to_string(),
                    false => format!("the tree offers {}", options.join(" and ")),
                };
                failures.push(format!(
                    "{path} is recorded as written by `{named}` and that command does not write it - {offered}"
                ));
            }
            _ => {}
        }
        let _ = &derived;
    }
    for row in &old {
        if !files.iter().any(|path| path == &row.path) {
            failures.push(format!("{LEDGER} has a row for `{}`, which is not under {GATES}", row.path));
        }
    }
    let hand = old.iter().filter(|row| row.writer == "hand").count();
    let derived = files
        .iter()
        .filter(|path| writer(path, &modules, &dispatch).is_some())
        .count();
    for failure in failures.iter().take(30) {
        println!("writers: {failure}");
    }
    println!(
        "writers: {} file(s) under {GATES}, {derived} derived from the module named after them, {} named in the ledger by a person, {hand} by hand with a reason, {} unaccounted",
        files.len(),
        old.len().saturating_sub(hand).saturating_sub(derived),
        failures.len()
    );
    if failures.is_empty() {
        0
    } else {
        1
    }
}
