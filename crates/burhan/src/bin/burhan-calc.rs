//! burhan-calc "<statement>": prove a statement and print the numbered steps.
//!
//! The exit code is the verdict, and it is the same one `burhan-calc` uses: 0
//! when the statement is proved and its steps replay against the kernel, 1 when
//! nothing closed it, 2 when the statement could not be read or a step the
//! kernel refused stopped the run.
//!
//! Two modes besides the one the command exists for:
//!
//! - `--artifact` prints the artifact text and nothing else, so a caller can keep
//!   it, diff it, or hand it back to `--check` in a second process;
//! - `--check <file>` replays a text and says what it proves: an artifact through
//!   `artifact::check`, a `script 1` text through the interpreter that ran it. That is
//!   the independent half of the measurement: the steps a run printed are
//!   checked again by a process that never saw the proof.
//! - `--check --layer <file>` is the same replay in the environment that holds the
//!   layer, `Env::nat_with_layer()`, the way `burhan-script --layer` runs it. Without
//!   the flag an entry whose header says `layer: on` cannot be replayed from outside at
//!   all, and its only reader was the command that ran it.
use std::process::ExitCode;

fn usage() {
    eprintln!("usage: burhan-calc \"<statement>\"");
    eprintln!("       burhan-calc --artifact \"<statement>\"   print the artifact text only");
    eprintln!("       burhan-calc --check <file>              replay an artifact text");
    eprintln!("       burhan-calc --check --layer <file>      replay it in the environment that holds the layer");
    eprintln!("       burhan-calc --tactics                   every tactic word, with its doc line");
    eprintln!("       burhan-calc --simplify \"<term>\"       the canonical form, add and mul only");
    eprintln!("       burhan-calc --schema \"<template>\" n1 n2 ...   the template at each number, one row each");
    eprintln!();
    eprintln!("a statement is the statement position of the source language, with every free");
    eprintln!("name a natural-number variable: a + b = b + a is forall a. forall b. a + b = b + a");
}

/// `--schema "<template>" n1 n2 ...`: fill the `#` hole in the template with each
/// number and answer the sentence that comes out.
///
/// THE SUBSTITUTION IS IN THE TEXT AND NOT IN THE TERMS: `#` is replaced by the
/// decimal spelling before the sentence is read, so nothing here builds a `Term`,
/// and the kernel is not touched. A template is a law written once and a row is
/// one instance of it - which is what makes a schema counted rather than asserted.
///
/// One row per number: the number, `proved` or `unclosed`, the steps, the engine.
/// An unclosed row carries the calculator's own report of the first goal nobody
/// closed, indented under it. The last line is `k/m closed`, and the exit code is
/// 0 when every row closed, 1 when one did not, 2 when the template or the usage
/// is wrong.
fn schema(template: &str, numbers: &[&str]) -> ExitCode {
    let mut closed = 0usize;
    for raw in numbers {
        let Ok(n) = raw.parse::<u128>() else {
            eprintln!("schema: `{raw}` is not a decimal number");
            return ExitCode::from(2);
        };
        let text = template.replace('#', &n.to_string());
        match burhan::calc::answer(&text) {
            Ok(answer) => match &answer {
                burhan::calc::Answer::Proved(proved) => {
                    closed += 1;
                    println!(
                        "{n}\tproved\t{}\t{}",
                        proved.report.steps,
                        proved.engine.name()
                    );
                }
                burhan::calc::Answer::Unclosed(_) => {
                    println!("{n}\tunclosed\t-\t-");
                    for line in burhan::calc::render(&answer).lines() {
                        // The search line is a diagnostic and can run to
                        // kilobytes; the row is the verdict and the goal below
                        // it is what the caller reads. Truncation is marked.
                        // The cut is at a character boundary, not at byte 160: a
                        // line with a multi-byte character in it would panic on a
                        // byte slice, and the report below is the one thing this
                        // row exists to carry.
                        if line.starts_with("search: ") && line.len() > 160 {
                            let cut = line
                                .char_indices()
                                .map(|(at, _)| at)
                                .take_while(|at| *at <= 160)
                                .last()
                                .unwrap_or(0);
                            println!("\t{} ... (truncated, {} bytes)", &line[..cut], line.len());
                        } else {
                            println!("\t{line}");
                        }
                    }
                }
            },
            Err(error) => {
                println!("{n}\terror\t-\t-");
                println!("\t{error}");
            }
        }
    }
    println!("{closed}/{} closed", numbers.len());
    if closed == numbers.len() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        usage();
        return ExitCode::from(2);
    }
    if args[0] == "--tactics" {
        // The words a script may write, read out of the enum that defines them.
        for (name, doc) in burhan::tactic_doc::table() {
            println!("{name}\t{doc}");
        }
        return ExitCode::SUCCESS;
    }
    if args[0] == "--check" {
        let mut layer = false;
        let mut path: Option<&str> = None;
        for a in &args[1..] {
            match a.as_str() {
                "--layer" => layer = true,
                other if other.starts_with("--") => {
                    eprintln!("check: `{other}` is not an argument this takes");
                    return ExitCode::from(2);
                }
                other => path = Some(other),
            }
        }
        let Some(path) = path else {
            usage();
            return ExitCode::from(2);
        };
        return check(path, layer);
    }
    // `--layer` belongs to `--check` and nowhere else. Read as a statement it would be
    // a free name the calculator treats as a variable, so it would answer about a
    // sentence nobody wrote instead of saying the flag is in the wrong place.
    if args.iter().any(|a| a == "--layer") {
        eprintln!("layer: `--layer` goes with `--check <file>`: replay a `layer: on` entry with");
        eprintln!("       burhan-calc --check --layer <file>");
        return ExitCode::from(2);
    }
    if args[0] == "--schema" {
        let Some(template) = args.get(1) else {
            usage();
            return ExitCode::from(2);
        };
        if !template.contains('#') {
            eprintln!("schema: the template has no `#` hole to fill");
            return ExitCode::from(2);
        }
        let numbers: Vec<&str> = args[2..]
            .iter()
            .filter(|a| !a.starts_with("--"))
            .map(|a| a.as_str())
            .collect();
        if numbers.is_empty() {
            eprintln!("schema: no numbers given");
            return ExitCode::from(2);
        }
        return schema(template, &numbers);
    }
    if args[0] == "--simplify" {
        let text = args[1..].join(" ");
        if text.trim().is_empty() {
            usage();
            return ExitCode::from(2);
        }
        return match burhan::simplify::canonical(&text) {
            Ok(canonical) => {
                print!("{}", canonical.render());
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("simplify: {error}");
                ExitCode::from(2)
            }
        };
    }
    let artifact_only = args.iter().any(|a| a == "--artifact");
    let statement = args
        .iter()
        .filter(|a| !a.starts_with("--"))
        .map(|a| a.as_str())
        .collect::<Vec<_>>()
        .join(" ");
    if statement.trim().is_empty() {
        usage();
        return ExitCode::from(2);
    }
    match burhan::calc::answer(&statement) {
        Ok(answer) => {
            if artifact_only {
                match &answer {
                    burhan::calc::Answer::Proved(proved) => print!("{}", proved.artifact),
                    burhan::calc::Answer::Unclosed(_) => {
                        eprintln!("{}", burhan::calc::render(&answer));
                    }
                }
            } else {
                print!("{}", burhan::calc::render(&answer));
            }
            if answer.proved() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(message) => {
            eprintln!("burhan-calc: {message}");
            ExitCode::from(2)
        }
    }
}

/// Replay an artifact text the way `artifact::check` does, and print what it says.
fn check(path: &str, layer: bool) -> ExitCode {
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("cannot read {path}: {error}");
            return ExitCode::from(2);
        }
    };
    // A script proof is replayed by the interpreter that ran it, so the two
    // kinds of text are told apart by their own first word and neither is read
    // as the other.
    if text.trim_start().starts_with("script ") {
        let env = if layer { burhan::kernel::Env::nat_with_layer() } else { burhan::kernel::Env::nat() };
        return match burhan::kernel::run_script(&env, &text) {
            Ok(thm) => {
                println!("checked: script, {} steps", thm.steps());
                println!("conclusion: {}", burhan::show::show(thm.concl()));
                ExitCode::SUCCESS
            }
            Err(reason) => {
                println!("FAILED");
                println!("  {reason}");
                ExitCode::FAILURE
            }
        };
    }
    match burhan::artifact::check(&text) {
        Ok(report) => {
            println!(
                "checked: {} steps, {} kernel rule applications, {} assumption(s)",
                report.steps, report.kernel_steps, report.assumptions
            );
            println!("conclusion: {}", burhan::show::show(&report.conclusion));
            if !report.remaining_hypotheses.is_empty() {
                let open: Vec<String> = report
                    .remaining_hypotheses
                    .iter()
                    .map(burhan::show::show)
                    .collect();
                println!("remaining hypotheses: {}", open.join("; "));
            }
            ExitCode::SUCCESS
        }
        Err(failures) => {
            println!("FAILED");
            for failure in failures {
                println!("  {failure}");
            }
            ExitCode::FAILURE
        }
    }
}
