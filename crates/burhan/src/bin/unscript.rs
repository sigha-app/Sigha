//! `unscript "<goal>"`: the derivation a proof made, and the script it implies.
//!
//! THE GOAL IS NOT THE ORIGINAL SCRIPT. An artifact records the rule, its arguments and
//! its premises; it does not record which tactic produced them, and several tactics
//! produce the same rule call - `intros` is a chain of `all_intro`, `identity` is a chain
//! of rewrites closed by `eq_refl`. What this tool aims at is a script that reproduces
//! the same DERIVATION, so a machine-found proof can be read and edited by a person.
//!
//! The artifact is read in dependency order, which is innermost-first: the intro chain is
//! printed `c, b, a` where a script writes `intros` once for all three, so the mapping
//! reverses a run of `all_intro` into one `intros`. Where the mapping is ambiguous the
//! tool emits the shortest tactic that reproduces the rule and says so in its output.
//!
//!     unscript --artifact "<goal>"   print the derivation the tactic list produced
//!     unscript "<goal>"              print the script the derivation implies, and check it

use std::borrow::Cow;
use std::process::ExitCode;

/// One step of an artifact: `step <id> <rule> <args...> <premises...> <conclusion>`.
struct Step<'a> {
    id: &'a str,
    rule: &'a str,
    args: Vec<&'a str>,
}

fn parse(artifact: &str) -> Vec<Step<'_>> {
    let mut out = Vec::new();
    for line in artifact.lines() {
        let mut fields = line.split('\t');
        if fields.next() != Some("step") {
            continue;
        }
        let id = fields.next().unwrap_or("");
        let rule = fields.next().unwrap_or("");
        // Everything after the rule is arguments and premises mixed with the conclusion;
        // an argument is a `s<n>` premise id or a bare term. The premise ids are what the
        // mapping needs, and a term argument is kept whole.
        let args: Vec<&str> = fields
            .map(|f| f.trim())
            .filter(|f| !f.is_empty() && !f.starts_with('(') && !f.starts_with("(all "))
            .collect();
        out.push(Step { id, rule, args });
    }
    out
}

/// The script a derivation implies, one line per tactic.
fn script(goal: &str, steps: &[Step<'_>]) -> (String, Vec<String>) {
    let mut lines: Vec<Cow<'_, str>> = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    // The artifact is printed in dependency order, so a chain of `all_intro` arrives
    // innermost first and a script writes it as one `intros` before everything else.
    let intros = steps.iter().filter(|s| s.rule == "all_intro").count();
    if intros > 0 {
        lines.push(Cow::Borrowed("intros"));
    }
    for step in steps.iter().filter(|s| s.rule != "all_intro") {
        match step.rule {
            "identity" => lines.push(Cow::Borrowed("identity")),
            "eq_refl" => lines.push(Cow::Borrowed("rfl")),
            "all_elim" => {
                let term = step
                    .args
                    .iter()
                    .find(|a| !a.starts_with('s') || a.len() != 2)
                    .copied()
                    .unwrap_or_default();
                if term.is_empty() {
                    notes.push(format!(
                        "step {} is `all_elim` with no term I can read: emitted `all_elim` alone",
                        step.id
                    ));
                }
                let mut line = format!("all_elim {term}");
                let end = line.trim_end().len();
                line.truncate(end);
                lines.push(Cow::Owned(line));
            }
            other => {
                notes.push(format!(
                    "step {} is `{other}`, which this mapping does not cover: skipped",
                    step.id
                ));
            }
        }
    }
    let mut text = format!("script 1\ngoal: {goal}\nsteps:\n");
    for line in &lines {
        text.push_str(&format!("  {line}\n"));
    }
    (text, notes)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut want_artifact = false;
    let mut rest: Vec<String> = Vec::new();
    for arg in args {
        if arg == "--artifact" {
            want_artifact = true;
        } else {
            rest.push(arg);
        }
    }
    let text = rest.join(" ");
    if text.trim().is_empty() {
        eprintln!("usage: unscript [--artifact] \"<goal>\"");
        return ExitCode::from(2);
    }
    let goal = match burhan::script::parse_goal(&text) {
        Ok(goal) => goal,
        Err(error) => {
            eprintln!("unscript: the goal did not parse: {error:?}");
            return ExitCode::from(2);
        }
    };
    let thm = match burhan::attempt::attempt(burhan::tactics::Goal::new(goal)) {
        Ok(burhan::attempt::Attempt::Proved { thm, .. }) => thm,
        Ok(other) => {
            eprintln!("unscript: the attempt stopped: {other:?}");
            return ExitCode::from(1);
        }
        Err(error) => {
            eprintln!("unscript: the kernel refused a step: {error:?}");
            return ExitCode::from(1);
        }
    };
    let artifact = match burhan::derivation(&thm) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("unscript: the derivation could not be emitted: {error}");
            return ExitCode::from(1);
        }
    };
    if want_artifact {
        println!("{artifact}");
        return ExitCode::SUCCESS;
    }
    let steps = parse(&artifact);
    let (script, notes) = script(&text, &steps);
    println!("{script}");
    println!("artifact: {} step(s), script: {} line(s)", steps.len(), script.lines().count() - 3);
    for note in &notes {
        println!("note: {note}");
    }
    // THE CHECK: the emitted script is run through the kernel on its own goal, and the
    // rules it spends are counted. A script that does not close is a mapping that is
    // wrong, and the tool says which line it stopped at rather than printing a script
    // that looks right.
    let env = burhan::kernel::Env::nat();
    match burhan::kernel::run_script(&env, &script) {
        Ok(thm) => {
            println!(
                "check: the script closes, {} kernel step(s) against the artifact's {}",
                thm.steps(),
                steps.len()
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            println!("check: the script does not close: {error}");
            ExitCode::from(1)
        }
    }
}
