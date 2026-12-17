//! Run one script through the kernel.
//!
//! `burhan-script <file>` reads a script in the surface `script::parse_text` accepts,
//! hands it to `kernel::run_script`, and prints the step count the theorem carries.
//! Exit 0 when the script closed its goal, 1 when the kernel refused it or a step was
//! left over, 2 when there is no file to read.
//!
//! `--show-goal` prints the goal the script states and then runs it one step at a
//! time, so a refusal names the step that refused and the message that came back. It
//! does not print the goal after each step: that state is built inside
//! `kernel::run_script` and is not reachable from here without changing the kernel,
//! and a diagnostic that pretended to show it would be worse than one that says what
//! it can see.
//!
//! It prints `Thm::steps` and not `distinct_steps`: `run_script` calls the kernel
//! directly and records no `Step`, and the recorder that counted distinct records is
//! gone with the trace. The number here is the weaker of the two and is labelled as
//! what it is.

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut show_goal = false;
    let mut path: Option<String> = None;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--show-goal" => show_goal = true,
            other if other.starts_with('-') => {
                eprintln!("usage: burhan-script [--show-goal] <file>");
                return ExitCode::from(2);
            }
            other => path = Some(other.to_string()),
        }
    }
    let Some(path) = path else {
        eprintln!("usage: burhan-script [--show-goal] <file>");
        return ExitCode::from(2);
    };
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("burhan-script: {path}: {error}");
            return ExitCode::from(2);
        }
    };
    let env = burhan::kernel::Env::nat();
    if !show_goal {
        return match burhan::kernel::run_script(&env, &text) {
            Ok(theorem) => {
                println!("{path}\tsteps={}", theorem.steps());
                ExitCode::SUCCESS
            }
            Err(why) => {
                eprintln!("{path}\t{why}");
                ExitCode::from(1)
            }
        };
    }
    let parsed = match burhan::script::parse_text(&text) {
        Ok(parsed) => parsed,
        Err(error) => {
            eprintln!("{path}\t{error:?}");
            return ExitCode::from(1);
        }
    };
    println!("goal: {}", burhan::artifact::show_prop(&parsed.goal));
    println!("steps: {}", parsed.steps.len());
    // The whole script first: if it closes, that is the answer and the prefix walk is
    // not needed.
    if let Ok(theorem) = burhan::kernel::run_script(&env, &text) {
        println!("closed\tsteps={}", theorem.steps());
        return ExitCode::SUCCESS;
    }
    // Otherwise the longest prefix that still applies is the one before the refusal,
    // and the refusal itself is the message to print.
    for n in 1..=parsed.steps.len() {
        let prefix = prefix_text(&text, n);
        match burhan::kernel::run_script(&env, &prefix) {
            Ok(theorem) => println!("step {n}: applied (prefix closes, steps={})", theorem.steps()),
            Err(why) => {
                if why.contains("ran out of steps") {
                    println!("step {n}: applied");
                } else {
                    println!("step {n}: refused: {why}");
                    return ExitCode::from(1);
                }
            }
        }
    }
    println!("every step applied and the goal is still open");
    ExitCode::from(1)
}

/// The script's header, goal and first `n` steps.
fn prefix_text(text: &str, n: usize) -> String {
    let mut out = String::new();
    let mut seen_steps = false;
    let mut taken = 0usize;
    for line in text.lines() {
        if line.trim() == "steps:" {
            seen_steps = true;
            out.push_str(line);
            out.push('\n');
            continue;
        }
        if seen_steps && line.trim().is_empty() {
            continue;
        }
        if seen_steps {
            if taken == n {
                break;
            }
            taken += 1;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}
