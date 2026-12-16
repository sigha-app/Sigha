//! The route minimiser: one command that solves a statement and prints the proof.
//!
//! `cargo xtask routes --statement "a + 0 = a"` (or `--file PATH`, one statement a
//! line) prints, for each statement, the derivation the run built and the numbers
//! that derivation carries. The proof comes out of the run rather than out of a
//! write-up, which is the whole point of the command: a route nobody can print is
//! a route nobody can check.
//!
//! The ranking unit is the owner's: the distinct variables the goal leaves open,
//! fewest first, then `steps`. The count comes from the statement the parse holds,
//! not from the trust vocabulary (which counts functions per crate) and not from
//! `rule_uses` (which gives names by use). A statement whose variables cannot be
//! read prints `unset` with the reason rather than a number this command made up.
//!
//! Exit code: 0 when every statement closed, 1 when one did not, 2 on a bad
//! argument. A statement that does not close is printed with the goal that stayed
//! open, because that is the answer to the question the command was asked.

use std::path::{Path, PathBuf};

use burhan::calc::{answer, statement as parse, Answer};
use burhan::kernel::Prop;

pub fn run(args: &[String]) -> i32 {
    let mut statements: Vec<String> = Vec::new();
    let mut root = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--statement" => {
                i += 1;
                match args.get(i) {
                    Some(text) => statements.push(text.clone()),
                    None => {
                        eprintln!("routes: --statement needs a statement");
                        return 2;
                    }
                }
            }
            "--file" => {
                i += 1;
                let Some(path) = args.get(i) else {
                    eprintln!("routes: --file needs a path");
                    return 2;
                };
                match std::fs::read_to_string(path) {
                    Ok(text) => {
                        for line in text.lines() {
                            let line = line.trim();
                            if line.is_empty() || line.starts_with('#') {
                                continue;
                            }
                            statements.push(line.to_string());
                        }
                    }
                    Err(e) => {
                        eprintln!("routes: {path}: {e}");
                        return 2;
                    }
                }
            }
            "--root" => {
                i += 1;
                match args.get(i) {
                    Some(dir) => root = PathBuf::from(dir),
                    None => {
                        eprintln!("routes: --root needs a directory");
                        return 2;
                    }
                }
            }
            other => {
                eprintln!("routes: unknown argument `{other}`");
                eprintln!("usage: cargo xtask routes --statement <text> [--statement <text>]... | --file <path> [--root DIR]");
                return 2;
            }
        }
        i += 1;
    }
    if statements.is_empty() {
        eprintln!("routes: nothing to solve; pass --statement or --file");
        return 2;
    }
    let tree = tree_sha(&root);
    let mut open = 0usize;
    for text in &statements {
        println!("statement\t{text}");
        println!("tree\t{tree}");
        match parse(text) {
            Ok(prop) => {
                let variables = goal_variables(&prop);
                println!("unknowns\t{}", variables.len());
                println!("variables\t{}", variables.join(", "));
            }
            Err(reason) => {
                println!("unknowns\tunset ({reason})");
            }
        }
        match answer(text) {
            Ok(Answer::Proved(proved)) => {
                println!("closed\t{}", proved.engine.name());
                println!("steps\t{}", proved.report.steps);
                println!("occurrences\t{}", proved.report.kernel_steps);
                println!("derivation_state\temittable");
                println!("derivation");
                for line in proved.artifact.lines() {
                    println!("  {line}");
                }
            }
            Ok(Answer::Unclosed(unclosed)) => {
                open += 1;
                println!("closed\tno");
                println!("after\t{}", unclosed.after);
                println!("open goal\t{}", unclosed.goal);
            }
            Err(message) => {
                open += 1;
                println!("closed\tno");
                println!("error\t{message}");
            }
        }
        println!();
    }
    if open > 0 {
        println!("routes: {open} of {} did not close", statements.len());
        return 1;
    }
    println!("routes: {} of {} closed", statements.len(), statements.len());
    0
}

/// The distinct variables the goal names, in the order the parse bound them.
///
/// The statement the calculator holds has its free names bound as natural
/// numbers in the order they appear, so the binders are the variables the goal
/// is about. A name bound twice counts once: the rule counts distinct variables.
fn goal_variables(prop: &Prop) -> Vec<String> {
    fn walk(prop: &Prop, out: &mut Vec<String>) {
        match prop {
            Prop::All(name, body) => {
                if !out.iter().any(|seen| seen == name) {
                    out.push(name.clone());
                }
                walk(body, out);
            }
            Prop::AllOf(_, names, body) => {
                for name in names {
                    if !out.iter().any(|seen| seen == name) {
                        out.push(name.clone());
                    }
                }
                walk(body, out);
            }
            Prop::Imp(a, b) | Prop::Or(a, b) | Prop::And(a, b) => {
                walk(a, out);
                walk(b, out);
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(prop, &mut out);
    out
}

/// The tree the run happened on, so a number printed here can be traced to it.
fn tree_sha(root: &Path) -> String {
    let output = std::process::Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["rev-parse", "HEAD"])
        .output();
    match output {
        Ok(out) if out.status.success() => {
            String::from_utf8_lossy(&out.stdout).trim().to_string()
        }
        _ => "unknown".to_string(),
    }
}
