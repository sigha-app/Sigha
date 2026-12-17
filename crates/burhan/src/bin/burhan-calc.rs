//! burhan-calc "<statement>": prove a statement and print the numbered steps.
//!
//! The exit code is the verdict, and it is the same one `burhan-prove` uses: 0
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
use std::process::ExitCode;

fn usage() {
    eprintln!("usage: burhan-calc \"<statement>\"");
    eprintln!("       burhan-calc --artifact \"<statement>\"   print the artifact text only");
    eprintln!("       burhan-calc --check <file>              replay an artifact text");
    eprintln!("       burhan-calc --simplify \"<term>\"       the canonical form, add and mul only");
    eprintln!();
    eprintln!("a statement is the statement position of the source language, with every free");
    eprintln!("name a natural-number variable: a + b = b + a is forall a. forall b. a + b = b + a");
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        usage();
        return ExitCode::from(2);
    }
    if args[0] == "--check" {
        let Some(path) = args.get(1) else {
            usage();
            return ExitCode::from(2);
        };
        return check(path);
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
        .cloned()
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
fn check(path: &str) -> ExitCode {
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
        let env = burhan::kernel::Env::nat();
        return match burhan::kernel::run_script(&env, &text) {
            Ok(thm) => {
                println!("checked: script, {} steps", thm.steps());
                println!("conclusion: {}", burhan::peano::show(thm.concl()));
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
            println!("conclusion: {}", burhan::peano::show(&report.conclusion));
            if !report.remaining_hypotheses.is_empty() {
                let open: Vec<String> = report
                    .remaining_hypotheses
                    .iter()
                    .map(burhan::peano::show)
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
