//! What the witness generator computes for a library entry, and whether it is the
//! witness the entry itself writes.
//!
//!     witness-check --entry <name> [--emit-json]
//!
//! The number this prints is the only one worth quoting: the generator's own term
//! against the term the entry's script spends, on the entry's own goal text. A count
//! of "goals it handles" measured anywhere else is a count of something else.
//!
//! THIS IS A MEASUREMENT INSTRUMENT AND NOT PART OF THE API. It is the sibling of
//! `search`: a binary that answers a question about the tree and is not a thing the
//! library calls. There is still no `Engine::Search` and no search the engine runs on
//! its own - the tree states theorems and `run_script` runs a script it is given - and
//! nothing here changes that. What it adds is the one number a writer's claim has to
//! be checked against: the witness it computes, against the witness the entry spends,
//! per entry, with exit 0 for the same term, 1 for a different one and 2 for a name
//! that is not in the library.

use std::process::ExitCode;

use burhan::kernel::Term;
use burhan::source::Tactic;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        eprintln!("usage: witness-check --entry <name> [--emit-json]");
        eprintln!("       prints the goal, the frame, the computed witness, the entry's own");
        eprintln!("       witness, and whether the two are the same term");
        return ExitCode::from(2);
    }
    let mut entry: Option<String> = None;
    let mut json = false;
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--entry" => {
                index += 1;
                let Some(name) = args.get(index) else {
                    eprintln!("witness-check: --entry wants a name");
                    return ExitCode::from(2);
                };
                entry = Some(name.clone());
            }
            "--emit-json" => json = true,
            other => {
                eprintln!("witness-check: unknown argument `{other}`");
                return ExitCode::from(2);
            }
        }
        index += 1;
    }
    let Some(name) = entry else {
        eprintln!("witness-check: --entry is required");
        return ExitCode::from(2);
    };
    let text = include_str!("../../library.proofs");
    let Some(body) = text.split("=== ").skip(1).find(|block| {
        block
            .lines()
            .next()
            .map(|line| line.trim() == name)
            .unwrap_or(false)
    }) else {
        eprintln!("witness-check: no entry named `{name}`");
        return ExitCode::from(2);
    };
    let Some(goal_line) = body.lines().find(|line| line.starts_with("goal: ")) else {
        eprintln!("witness-check: `{name}` has no goal line");
        return ExitCode::from(2);
    };
    let goal_text = goal_line.trim_start_matches("goal: ").trim();
    let Ok(goal) = burhan::script::parse_goal(goal_text) else {
        eprintln!("witness-check: `{name}`'s goal does not parse");
        return ExitCode::from(2);
    };
    // The frame: every hypothesis the goal states, in order.
    let mut frame: Vec<String> = Vec::new();
    let mut rest = &goal;
    while let burhan::kernel::Prop::All(_, inner) = rest {
        rest = inner;
    }
    while let burhan::kernel::Prop::Imp(head, next) = rest {
        frame.push(burhan::show::show(head));
        rest = next;
    }
    let computed = burhan::witness::witness(&goal);
    // The entry's own witness: the first `exists` its script spends.
    let script_text = format!("script 1\n{goal_line}\nsteps:\n{}", steps_of(body));
    let library_witness = burhan::script::parse_text(&script_text)
        .ok()
        .and_then(|script| {
            script.steps.iter().find_map(|tactic| match tactic {
                Tactic::Exists(term) => burhan::elaborate::expr(term).ok(),
                _ => {
                    rutrix_base::law!(catchall);
                    None
                }
            })
        });
    let show = |term: &Option<Term>| term.as_ref().map(burhan::show::show_term);
    // The same polynomial is the same witness even when the two are written in a
    // different order or with a product left unexpanded: `corner_mixed`'s entry
    // writes `3*(d*d) + 3*(d*b) + ...` where the generator writes `3*(b*d) + ...`.
    // So the comparison is on the canonical form and not on the term.
    // `render` prints the whole report - the input, the reduction, the canonical form
    // and the scope note - so the canonical line is what gets compared, not the report.
    let canonical = |term: &Term| {
        burhan::simplify::canonical(&burhan::show::show_term(term))
            .ok()
            .and_then(|form| {
                form.render()
                    .lines()
                    .find(|line| line.starts_with("canonical: "))
                    .map(|line| line.trim_start_matches("canonical: ").to_string())
            })
    };
    let canonical_of = |term: &Option<Term>| term.as_ref().and_then(&canonical);
    let (ours_canonical, theirs_canonical) = (canonical_of(&computed), canonical_of(&library_witness));
    let matches = match (&computed, &library_witness) {
        (Some(ours), Some(theirs)) => match (canonical(ours), canonical(theirs)) {
            (Some(a), Some(b)) => a == b,
            _ => ours == theirs,
        },
        _ => false,
    };
    if json {
        let quote = |value: &str| format!("\"{}\"", value.replace('\\', "\\\\").replace('"', "\\\""));
        let list = frame
            .iter()
            .map(|hypothesis| quote(hypothesis))
            .collect::<Vec<_>>()
            .join(",");
        let term = |value: &Option<String>| match value {
            Some(text) => quote(text),
            None => "null".to_string(),
        };
        println!(
            "{{\"entry\":{},\"goal\":{},\"frame\":[{}],\"witness\":{},\"library_witness\":{},\"matches\":{}}}",
            quote(&name),
            quote(goal_text),
            list,
            term(&show(&computed)),
            term(&show(&library_witness)),
            matches
        );
    } else {
        println!("entry:           {name}");
        println!("goal:            {goal_text}");
        for (position, hypothesis) in frame.iter().enumerate() {
            println!("frame[{position}]:      {hypothesis}");
        }
        println!("witness:         {:?}", show(&computed));
        println!("library witness: {:?}", show(&library_witness));
        println!("canonical:       {ours_canonical:?}");
        println!("library canon:   {theirs_canonical:?}");
        println!("matches:         {matches}");
    }
    // A non-zero exit when the generator has nothing or disagrees: a caller that
    // loops over entries wants the shell to be able to say which ones.
    if matches {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// The step lines of an entry, without its `steps:` header.
fn steps_of(body: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for line in body.lines() {
        if line.starts_with("steps:") {
            inside = true;
            continue;
        }
        if inside {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}
