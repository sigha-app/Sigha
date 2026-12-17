//! Run one script through the kernel.
//!
//! `burhan-script <file>` reads a script in the surface `script::parse_text` accepts,
//! hands it to `kernel::run_script`, and prints the step count the theorem carries.
//! Exit 0 when the script closed its goal, 1 when the kernel refused it or a step was
//! left over, 2 when there is no file to read.
//!
//! `--show-goal` also prints the goal the script states and the goal each step is
//! about to attack. The interpreter reports that through
//! `kernel::run_script_traced`, so it is one run and the goal printed before a
//! refusal is the goal the refusing step saw. Before the traced entry point existed
//! this flag re-ran the whole script once per step and decided "applied" by matching
//! on a refusal message, which was both slow and a guess.
//!
//! It prints `Thm::steps` and not `distinct_steps`: `run_script` calls the kernel
//! directly and records no `Step`, and the recorder that counted distinct records is
//! gone with the trace. The number here is the weaker of the two and is labelled as
//! what it is.

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut show_goal = false;
    let mut census = false;
    let mut path: Option<String> = None;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--show-goal" => show_goal = true,
            "--census" => census = true,
            other if other.starts_with('-') => {
                eprintln!("usage: burhan-script [--show-goal] [--census] <file>");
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
    if show_goal {
        // The stated goal first: a script can fail before its first step, and then
        // there is no goal from the interpreter to print.
        match burhan::script::parse_text(&text) {
            Ok(parsed) => println!("goal: {}", burhan::artifact::show_prop(&parsed.goal)),
            Err(error) => {
                eprintln!("{path}\t{error:?}");
                return ExitCode::from(1);
            }
        }
    }
    let result = burhan::kernel::run_script_traced(&env, &text, &mut |number, goal| {
        if show_goal {
            println!("step {number} goal: {}", burhan::artifact::show_prop(goal));
        }
    });
    match result {
        Ok(theorem) => {
            // The whole measurement, not just the step count: the library file in
            // `gates/` is generated from this line, and a column with no source in a
            // run is a column nobody can check.
            println!("{path}\t{}", theorem.measure_line());
            if census {
                // The census is what an acceptance reads: a row that closed is not
                // a row that closed by the rule it was written for.
                let mut uses = theorem.rule_uses();
                uses.sort();
                let line: Vec<String> = uses
                    .iter()
                    .map(|(name, count)| format!("{name}={count}"))
                    .collect();
                println!("{path}\trules={}", line.join(","));
            }
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("{path}\t{why}");
            ExitCode::from(1)
        }
    }
}
