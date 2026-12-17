//! The interpreter's splits, and the statement every script has to prove.
//!
//! Two defects lived here and neither was loud. A frame held one `Split`, so a
//! step that split inside a branch overwrote the split it was inside of and the
//! outer split's remaining branches were dropped with no error; `even_or_odd`
//! closed at 23 steps on a theorem that was its own induction step. And
//! `run_script` handed back whatever the walk built without comparing it to the
//! goal the script stated, so the walk's own confusion became a row that agreed
//! with itself.
//!
//! What holds both down: the splits are a stack, the walker refuses a theorem that
//! is not the goal it parsed, and the last test here reads every entry in the
//! library and compares the theorem each one builds with the goal it states, as
//! `Prop` values.

use burhan::kernel::*;

/// The library, as entries: name, its `state:` line, and the script without the
/// header lines the interpreter never sees.
fn entries() -> Vec<(String, String, String)> {
    let text = include_str!("../library.proofs");
    let mut out: Vec<(String, String, String)> = Vec::new();
    let mut name: Option<String> = None;
    let mut state = String::new();
    let mut body = String::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            if let Some(done) = name.take() {
                out.push((done, std::mem::take(&mut state), std::mem::take(&mut body)));
            }
            name = Some(rest.trim().to_string());
            continue;
        }
        if name.is_none() {
            continue;
        }
        if let Some(rest) = line.strip_prefix("state: ") {
            state = rest.trim().to_string();
            continue;
        }
        if line.starts_with("source: ") || line.starts_with("why: ") {
            continue;
        }
        body.push_str(line);
        body.push('\n');
    }
    if let Some(done) = name {
        out.push((done, state, body));
    }
    out
}

/// A split inside a branch must not drop the split it is inside of.
///
/// The script states `forall n. p n /\ p n` and splits twice: `cases` on the
/// variable, then `and_intro` on the conjunction. The outer split's induction step
/// is still owed when the inner split finishes, and the walk must say so instead of
/// answering with the branch it happened to close.
#[test]
fn a_split_inside_a_branch_keeps_the_split_it_is_inside_of() {
    let env = Env::nat();
    let short = "script 1\ngoal: forall n. (n = n) /\\ (n = n)\nsteps:\n  cases\n  and_intro\n  rfl\n  rfl\n";
    let refused = run_script(&env, short).expect_err("the induction step is still owed");
    assert!(
        refused.contains("ran out of steps"),
        "the refusal says the script is short: {refused}"
    );
    // The same script with the branch it dropped written out proves the statement
    // it states, so nothing was lost by the stack: the step was owed, not gone.
    let whole = "script 1\ngoal: forall n. (n = n) /\\ (n = n)\nsteps:\n  cases\n  and_intro\n  rfl\n  rfl\n  intros\n  and_intro\n  rfl\n  rfl\n";
    let proved = run_script(&env, whole).expect("both branches, both conjuncts");
    assert_eq!(
        proved.concl(),
        &Prop::All(
            "n".to_string(),
            Box::new(Prop::And(
                Box::new(Prop::Eq(Term::var("n"), Term::var("n"))),
                Box::new(Prop::Eq(Term::var("n"), Term::var("n")))
            ))
        ),
        "the theorem is the goal the script states"
    );
    println!("nested split {}", proved.measure_line());
}

/// A step after the goal is closed is a refusal, not a panic.
///
/// The walker used to take the frame off the stack with `expect("a frame is always
/// current")` and panic on the step after the answer had been handed out. A checker
/// that panics is a checker that stopped checking.
#[test]
fn a_step_after_the_goal_is_closed_is_a_refusal() {
    let env = Env::nat();
    let script = "script 1\ngoal: forall n. n = n\nsteps:\n  cases\n  rfl\n  intros\n  rfl\n  rfl\n";
    let refused = run_script(&env, script).expect_err("there is nothing left to prove");
    assert!(
        refused.contains("comes after the goal was closed"),
        "the refusal names the step: {refused}"
    );
}

/// Every entry in the library builds the goal it states.
///
/// The audit as a test: the entry's `state:` line says whether it closes, the
/// walker has to agree, and the theorem it builds is compared with the goal as a
/// `Prop` - not with a step count and not with the state the row records.
#[test]
fn every_entry_builds_the_goal_it_states() {
    let env = Env::nat();
    let (mut built, mut refused) = (0usize, 0usize);
    let mut problems: Vec<String> = Vec::new();
    for (name, state, body) in entries() {
        let says_closed = state.starts_with("closed");
        // Three entries are module-format texts (`burhan 1`), and the script reader
        // refuses them by name; that refusal is what their state line records.
        let parsed = match burhan::script::parse_text(&body) {
            Ok(parsed) => parsed,
            Err(why) => {
                refused += 1;
                if says_closed {
                    problems.push(format!("{name}: says `{state}` and does not parse: {why}"));
                }
                continue;
            }
        };
        match run_script(&env, &body) {
            Ok(theorem) => {
                built += 1;
                if theorem.concl() != &parsed.goal {
                    problems.push(format!(
                        "{name}: states `{}` and builds `{}`",
                        burhan::peano::show(&parsed.goal),
                        burhan::peano::show(theorem.concl())
                    ));
                }
                if !theorem.hyps().is_empty() {
                    problems.push(format!(
                        "{name}: builds a theorem with {} hypothesis(es) left open",
                        theorem.hyps().len()
                    ));
                }
                if !says_closed {
                    problems.push(format!("{name}: builds a theorem and its state line is `{state}`"));
                }
            }
            Err(why) => {
                refused += 1;
                if says_closed {
                    problems.push(format!("{name}: says `{state}` and refuses: {why}"));
                }
            }
        }
    }
    assert!(
        problems.is_empty(),
        "{} entry(ies) do not build the goal they state:\n{}",
        problems.len(),
        problems.join("\n")
    );
    println!("{built} entries build the goal they state, {refused} refuse and say so");
}
