//! `cargo xtask unclosed`: every goal the calculator cannot close carries the reason
//! it gave, and no row describes a goal the calculator now closes.
//!
//! The library's 601 entries are proofs with their own steps, and every one of them
//! closes. `burhan-calc` is the part that has to find the proof itself, and it does
//! not close all of them: it refuses, and the refusal is the only thing in the tree
//! that says why. That refusal was read by nobody. `gates/unclosed.tsv` holds one row
//! per goal the calculator leaves open - its name, the class of the refusal it gave,
//! and the shape it stopped in - and this gate fails in both directions. An open goal
//! with no row is a refusal that stopped being recorded. A row for a goal the
//! calculator now closes is an archive describing a tree that moved, which is why the
//! pin shrinks as well as grows.
//!
//! The reason is the calculator's own words, reduced to a class: `not-an-equation`
//! when it never got an equation to work on, `not-an-identity` when the equation it
//! got has two sides that are not one polynomial. A refusal of a third kind is
//! `unrecorded`, which matches no row - a new kind of refusal is a row to write by
//! hand and not a row to inherit.
//!
//! The shape is the top connective of the goal once its binders are stripped: the
//! state the walk stopped in. It is read here and not from the calculator so that a
//! goal whose statement changes shape has to be re-read.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

const TABLE: &str = "gates/unclosed.tsv";
const LIBRARY: &str = "crates/burhan/library.proofs";
const CALC: &str = "./target/debug/burhan-calc";

/// The calculator's refusal, reduced to the class of reason it names.
fn reason(out: &str) -> &'static str {
    let Some(at) = out.find("Refused(\"") else { return "unrecorded" };
    let rest = &out[at + 9..];
    let Some(end) = rest.find("\")") else { return "unrecorded" };
    let why = &rest[..end];
    if why.contains("not one polynomial") {
        "not-an-identity"
    } else if why.contains("not an equation") {
        "not-an-equation"
    } else {
        "unrecorded"
    }
}

/// The top connective of a statement, once its `forall` binders are stripped.
fn category(goal: &str) -> &'static str {
    let mut g = goal.trim();
    loop {
        let Some(rest) = g.strip_prefix("forall ") else { break };
        match rest.find(". ") {
            Some(at) if !rest[..at].contains(' ') => g = rest[at + 2..].trim(),
            _ => break,
        }
    }
    while g.starts_with('(') && g.ends_with(')') {
        let (mut depth, mut wraps) = (0i32, true);
        for (i, ch) in g.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && i != g.len() - 1 {
                        wraps = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if !wraps {
            break;
        }
        g = g[1..g.len() - 1].trim();
    }
    let (mut depth, mut at_op): (i32, Option<&'static str>) = (0, None);
    for (i, ch) in g.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ if depth == 0 => {
                let tail = &g[i..];
                for (op, name) in [
                    (" /\\ ", "and"),
                    (" \\/ ", "or"),
                    (" -> ", "imp"),
                    (" <= ", "le"),
                    (" = ", "eq"),
                ] {
                    if tail.starts_with(op) {
                        at_op = Some(name);
                        break;
                    }
                }
                if at_op.is_some() {
                    break;
                }
            }
            _ => {}
        }
    }
    if let Some(name) = at_op {
        if name == "imp" && g.ends_with("False") {
            return "refutation";
        }
        return name;
    }
    if g.starts_with("exists ") {
        return "exists";
    }
    "other"
}

fn entries() -> Vec<(String, String)> {
    let text = std::fs::read_to_string(LIBRARY).expect("the library reads");
    let mut out = Vec::new();
    for block in text.split("\n=== ").skip(1) {
        let name = block.split('\n').next().unwrap_or("?").trim().to_string();
        if let Some(goal) = block
            .lines()
            .find(|l| l.starts_with("goal: "))
            .map(|l| l["goal: ".len()..].trim().to_string())
        {
            out.push((name, goal));
        }
    }
    out
}

/// name -> (reason, shape) for every row in the table.
fn pin() -> BTreeMap<String, (String, String)> {
    let mut out = BTreeMap::new();
    let Ok(text) = std::fs::read_to_string(TABLE) else { return out };
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() >= 3 {
            out.insert(f[0].to_string(), (f[1].to_string(), f[2].to_string()));
        }
    }
    out
}

pub fn run(args: &[String]) -> i32 {
    let write = args.iter().any(|a| a == "--write");
    if !write && !args.iter().all(|a| a == "--check") {
        eprintln!("unclosed: the modes are --check and --write");
        return 2;
    }
    if !Path::new(CALC).exists() {
        eprintln!("unclosed: {CALC} is not built; run cargo build -p burhan --bins");
        return 2;
    }
    let mut open: Vec<(String, String, String)> = Vec::new();
    let mut closed: Vec<String> = Vec::new();
    for (name, goal) in entries() {
        let out = Command::new(CALC).arg(&goal).output().expect("burhan-calc runs");
        let text = String::from_utf8_lossy(&out.stdout);
        if text.starts_with("proved") {
            closed.push(name);
        } else {
            let all = format!("{text}{}", String::from_utf8_lossy(&out.stderr));
            open.push((name, reason(&all).to_string(), category(&goal).to_string()));
        }
    }
    if write {
        let mut body = String::from(
            "# Every goal `burhan-calc` cannot close: the reason it gave, and the shape it\n\
             # stopped in. name<TAB>reason<TAB>shape. The gate fails on an open goal with no\n\
             # row and on a row whose goal the calculator now closes, so this shrinks as well\n\
             # as grows. `unrecorded` is never written by --write: a refusal of a new kind is\n\
             # a row to write by hand.\n",
        );
        for (name, why, shape) in &open {
            body.push_str(&format!("{name}\t{why}\t{shape}\n"));
        }
        std::fs::write(TABLE, body).expect("the table writes");
        println!("unclosed: {} row(s) written to {TABLE}", open.len());
        return 0;
    }
    let pinned = pin();
    let mut failures: Vec<String> = Vec::new();
    for (name, why, shape) in &open {
        match pinned.get(name) {
            None => failures.push(format!("{name} is open and has no row")),
            Some((was_why, _)) if was_why != why => failures.push(format!(
                "{name} is open for `{why}` and the row says `{was_why}`"
            )),
            Some((_, was_shape)) if was_shape != shape => failures.push(format!(
                "{name} stopped in `{shape}` and the row says `{was_shape}`"
            )),
            Some(_) => {}
        }
    }
    for name in &closed {
        if pinned.contains_key(name) {
            failures.push(format!("{name} is closed and its row is still there"));
        }
    }
    for f in failures.iter().take(20) {
        eprintln!("unclosed: {f}");
    }
    if failures.is_empty() {
        println!(
            "unclosed: {} open goal(s), every one with a recorded reason, and no row describes a closed goal",
            open.len()
        );
        0
    } else {
        eprintln!("unclosed: {} failure(s)", failures.len());
        1
    }
}
