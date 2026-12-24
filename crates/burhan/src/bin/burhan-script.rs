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
    // Once, before anything reads the library: see `library::staleness`.
    burhan::library::refuse_if_stale();
    // `solve "<goal>"` is the other entry point: a statement instead of a file, the
    // tactic list instead of a script, and the derivation printed when it closes.
    let mut peek = std::env::args().skip(1);
    if peek.next().as_deref() == Some("solve") {
        let rest: Vec<String> = peek.collect();
        return solve(&rest.join(" "));
    }
    let mut show_goal = false;
    let mut show_frame = false;
    let mut census = false;
    // `--layer` builds the environment with the quotient's rules in it. An entry
    // that carries `layer: on` is run with this flag, and without it the entry's
    // steps refuse by name: the layer is off in `Env::nat()`.
    let mut layer = false;
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut path: Option<&str> = None;
    for arg in &args {
        match arg.as_str() {
            "--show-goal" => show_goal = true,
            "--show-frame" => show_frame = true,
            "--census" => census = true,
            "--layer" => layer = true,
            other if other.starts_with('-') => {
                eprintln!("usage: burhan-script [--show-goal] [--show-frame] [--census] <file>");
                return ExitCode::from(2);
            }
            other => path = Some(other),
        }
    }
    let Some(path) = path else {
        eprintln!("usage: burhan-script [--show-goal] <file>");
        return ExitCode::from(2);
    };
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("burhan-script: {path}: {error}");
            return ExitCode::from(2);
        }
    };
    let env = if layer {
        burhan::kernel::Env::nat_with_layer()
    } else {
        burhan::kernel::Env::nat()
    };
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
    // Two lines per step when the step moves: the goal it attacks and the goal it
    // leaves. The old label was `step N goal`, printed before the step, and it read
    // as the goal the step had produced - a lane reported `induction` as a silent
    // no-op on the strength of it. A step that leaves the goal and the hypotheses
    // byte-identical says so on its own line, because that is the case a reader
    // cannot tell from a label.
    // The frame is what a proof reads and what nothing printed until now: a lane
    // could see `forall a` disappear after `induction` and not see the hypothesis the
    // rule put in its place. The kernel's frame carries no names - a hypothesis is a
    // proposition - so they print by index, and the ones a step just added are marked
    // with the step that added them.
    let previous = std::cell::Cell::new(0usize);
    let attacked: std::cell::RefCell<Option<(usize, burhan::kernel::Prop, Vec<burhan::kernel::Prop>)>> =
        std::cell::RefCell::new(None);
    let mut on_goal = |number: usize, goal: &burhan::kernel::Prop, hyps: &[burhan::kernel::Prop]| {
        if show_goal {
            println!("step {number} attacks: {}", burhan::artifact::show_prop(goal));
        }
        if show_frame {
            println!("frame before step {number}: {} hypothesis(es)", hyps.len());
            let was = previous.get();
            for (index, hyp) in hyps.iter().enumerate() {
                let added = if index >= was {
                    format!("   <- added by step {}", number - 1)
                } else {
                    String::new()
                };
                println!("  [{index}] {}{added}", burhan::artifact::show_prop(hyp));
            }
            previous.set(hyps.len());
        }
        *attacked.borrow_mut() = Some((number, goal.clone(), hyps.to_vec()));
    };
    let mut on_after =
        |number: usize, goal: &burhan::kernel::Prop, hyps: &[burhan::kernel::Prop], closed: bool| {
            let before = attacked.borrow_mut().take();
            if show_goal {
                match (&before, closed) {
                    (_, true) => println!("step {number} closes the goal"),
                    // The goal is the same and the step closed nothing, which is what
                    // a `have` looks like from here: it opens a subgoal, that subgoal
                    // is closed inside the block, and the step returns to the goal it
                    // was opened under. THE HYPOTHESES ARE NOT COMPARED BY THE OLD
                    // MESSAGE AND THEY MOVED - the frame grew by one per `have` in the
                    // script that exposed this - so a line saying "and the hypotheses
                    // unchanged" was false about the frame at the moment it printed.
                    // Both readings are kept apart by the frame and not by the goal:
                    // a step that added hypotheses says how many, and only a step that
                    // moved neither says both are unchanged.
                    (Some((_, prior, prior_hyps)), false) if prior == goal => {
                        if prior_hyps == hyps {
                            println!("step {number} leaves the goal and the hypotheses unchanged")
                        } else if hyps.len() > prior_hyps.len() {
                            println!(
                                "step {number} leaves the goal unchanged and adds {} hypothesis(es)",
                                hyps.len() - prior_hyps.len()
                            )
                        } else if hyps.len() < prior_hyps.len() {
                            println!(
                                "step {number} leaves the goal unchanged and drops {} hypothesis(es)",
                                prior_hyps.len() - hyps.len()
                            )
                        } else {
                            println!(
                                "step {number} leaves the goal unchanged and changes the frame"
                            )
                        }
                    }
                    _ => println!("step {number} leaves: {}", burhan::artifact::show_prop(goal)),
                }
            }
            let _ = &before;
            if show_frame {
                // The frame after the step, on the same terms as the goal: the pair,
                // and a line of its own when nothing moved. Printing only the frame
                // before a step is the trap `step N goal` was one layer up - a reader
                // cannot tell a rule that fired from a display that did not move.
                match &before {
                    // A step that closed the goal and left the hypotheses alone used to
                    // print only this line, and it reads as a no-op: a lane reported
                    // `no_confusion` as silently doing nothing on the strength of it,
                    // when the step had closed an arm of a `cases` and the next step was
                    // standing in the other arm. The goal is part of the report and not
                    // an extra flag: whether the step closed is what a reader is asking.
                    Some((_, _, prior)) if prior.as_slice() == hyps => {
                        if closed {
                            println!(
                                "step {number} closes the goal and leaves the frame unchanged"
                            );
                        } else {
                            println!("step {number} leaves the frame unchanged");
                        }
                    }
                    _ => {
                        println!("frame after step {number}: {} hypothesis(es)", hyps.len());
                        let was = before.as_ref().map(|(_, _, prior)| prior.len()).unwrap_or(0);
                        for (index, hyp) in hyps.iter().enumerate() {
                            let added = if index >= was {
                                format!("   <- added by step {number}")
                            } else {
                                String::new()
                            };
                            println!(
                                "  [{index}] {}{added}",
                                burhan::artifact::show_prop(hyp)
                            );
                        }
                    }
                }
            }
        };
    let result =
        burhan::kernel::run_script_traced(&env, &text, &mut on_goal, &mut on_after);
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

/// `burhan-script solve "<goal>"`: state a statement, let the tactic list attack it, and
/// print the derivation the recorder holds for the proof it found.
///
/// The count and the census are read out of the recorded derivation and not off the
/// theorem's own counter, because a theorem counts the rules it was built from and the
/// recorder counts the steps it can show. When the derivation is incomplete this says so
/// and exits 1 rather than printing the part it could walk.
fn solve(text: &str) -> ExitCode {
    let goal = match burhan::script::parse_goal(text) {
        Ok(goal) => goal,
        Err(e) => {
            eprintln!("solve: the goal did not parse: {e:?}");
            return ExitCode::from(2);
        }
    };
    println!("statement: {}", burhan::artifact::show_prop(&goal));
    match burhan::attempt::attempt(burhan::tactics::Goal::new(goal)) {
        Ok(burhan::attempt::Attempt::Proved { thm, .. }) => match burhan::extract(&thm) {
            Ok(extracted) => {
                println!("steps: {}", extracted.total);
                let line: Vec<String> = extracted
                    .census
                    .iter()
                    .map(|(rule, count)| format!("{rule}={count}"))
                    .collect();
                println!("rules: {}", line.join(","));
                for step in &extracted.steps {
                    println!("{}\t{}\t{}", step.id, step.rule, step.conclusion);
                }
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("solve: the derivation is incomplete: {e:?}");
                ExitCode::from(1)
            }
        },
        Ok(other) => {
            println!("not closed: {other:?}");
            ExitCode::from(1)
        }
        Err(e) => {
            eprintln!("solve: {e:?}");
            ExitCode::from(1)
        }
    }
}
