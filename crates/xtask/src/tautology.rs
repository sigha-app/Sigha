//! `xtask tautology --check`: a statement that says nothing, caught by the gate.
//!
//! WHY THIS EXISTS: `probes`, `trust`, `tables` and `library-page` all measure that a
//! proof closes and what it costs. None of them measures whether the statement says
//! anything, so `h(g(f(i))) = h(g(f(i)))` passed every gate twice in one night: five
//! steps, four aux vars, a green run, and a row that proves `P = P`.
//!
//! WHAT IT REFUSES, and it is deliberately narrow: a closed entry whose conclusion is an
//! equation whose two sides are the SAME TERM, or an implication whose premise and
//! conclusion are the same proposition. It does not normalise algebraically, because
//! `a + b = b + a` is a theorem and a normaliser would call it a tautology; it compares
//! the terms as they are written, after the binders are stripped. A statement that is
//! empty for a reason a comparison cannot see is a reader's judgement and not this
//! gate's, and the gate does not pretend otherwise.

use std::path::Path;

const LIBRARY: &str = "crates/burhan/library.proofs";
const ALLOWED: &str = "gates/tautologies.tsv";

struct Entry {
    name: String,
    state: String,
    goal: String,
}

fn entries(text: &str) -> Vec<Entry> {
    let mut out = Vec::new();
    for block in text.split("\n=== ").skip(1) {
        let mut name = block.lines().next().unwrap_or("").trim().to_string();
        if name.is_empty() {
            continue;
        }
        let mut state = String::new();
        let mut goal = String::new();
        for line in block.lines() {
            if let Some(rest) = line.strip_prefix("state: ") {
                state = rest.split_whitespace().next().unwrap_or("").to_string();
            } else if let Some(rest) = line.strip_prefix("goal: ") {
                goal = rest.trim().to_string();
            }
        }
        if goal.is_empty() {
            continue;
        }
        name.shrink_to_fit();
        out.push(Entry { name, state, goal });
    }
    out
}

/// The two sides a statement compares, once the binders are gone: an equation's two
/// terms, or an implication's premise and conclusion.
enum Sides {
    Eq(burhan::kernel::Term, burhan::kernel::Term),
    Imp(burhan::kernel::Prop, burhan::kernel::Prop),
}

fn sides(prop: &burhan::kernel::Prop) -> Option<Sides> {
    use burhan::kernel::Prop;
    let mut p = prop;
    loop {
        match p {
            Prop::All(_, body) => p = body,
            Prop::Imp(a, b) => return Some(Sides::Imp((**a).clone(), (**b).clone())),
            Prop::Eq(l, r) => return Some(Sides::Eq(l.clone(), r.clone())),
            _ => return None,
        }
    }
}

pub fn run(args: &[String]) -> i32 {
    if !args.iter().any(|a| a == "--check") {
        eprintln!("usage: xtask tautology --check");
        return 2;
    }
    let root = match Path::new(LIBRARY).exists() {
        true => Path::new(".").to_path_buf(),
        false => match std::env::current_dir() {
            Ok(dir) => dir,
            Err(error) => {
                eprintln!("tautology: {error}");
                return 2;
            }
        },
    };
    let path = root.join(LIBRARY);
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("tautology: {}: {error}", path.display());
            return 2;
        }
    };
    // The rows that are tautologies on purpose, with the reason each one carries.
    let allowed: Vec<(String, String)> = match std::fs::read_to_string(ALLOWED) {
        Ok(text) => text
            .lines()
            .filter(|line| !line.trim_start().starts_with('#') && !line.trim().is_empty())
            .map(|line| {
                let mut parts = line.splitn(2, '\t');
                (
                    parts.next().unwrap_or("").trim().to_string(),
                    parts.next().unwrap_or("").trim().to_string(),
                )
            })
            .collect(),
        Err(error) => {
            eprintln!("tautology: {ALLOWED}: {error}");
            return 2;
        }
    };
    for (name, reason) in &allowed {
        if reason.is_empty() {
            println!("tautology: `{name}` is in {ALLOWED} with no reason");
            return 1;
        }
    }
    let all = entries(&text);
    let closed: Vec<&Entry> = all.iter().filter(|e| e.state == "closed").collect();
    let mut caught: Vec<(String, String)> = Vec::new();
    let mut unreadable: Vec<(String, String)> = Vec::new();
    for entry in &closed {
        let prop = match burhan::script::parse_goal(&entry.goal) {
            Ok(prop) => prop,
            Err(error) => {
                unreadable.push((entry.name.clone(), format!("{error:?}")));
                continue;
            }
        };
        match sides(&prop) {
            Some(Sides::Eq(left, right)) if left == right => {
                caught.push((entry.name.clone(), burhan::artifact::show_term(&left)));
            }
            Some(Sides::Imp(a, b)) if a == b => {
                caught.push((entry.name.clone(), burhan::artifact::show_prop(&a)));
            }
            _ => {}
        }
    }
    // A catch that is not in the file is the defect this gate exists for; a row in the
    // file that is no longer caught is a reason that has gone stale.
    let mut new: Vec<String> = Vec::new();
    for (name, term) in &caught {
        if allowed.iter().any(|(allowed_name, _)| allowed_name == name) {
            continue;
        }
        new.push(name.clone());
        println!("tautology: `{name}` says `{term}` on both sides, and it is not in {ALLOWED}");
    }
    let mut stale: Vec<String> = Vec::new();
    for (name, _) in &allowed {
        if !caught.iter().any(|(caught_name, _)| caught_name == name) {
            stale.push(name.clone());
            println!("tautology: `{name}` is in {ALLOWED} and no longer reads as a tautology");
        }
    }
    for (name, error) in &unreadable {
        println!("tautology: `{name}` could not be read: {error}");
    }
    println!(
        "tautology: {} closed entries, {} tautologies ({} on purpose, {} new), {} unreadable",
        closed.len(),
        caught.len(),
        allowed.len(),
        new.len(),
        unreadable.len()
    );
    if new.is_empty() && stale.is_empty() && unreadable.is_empty() {
        0
    } else {
        1
    }
}
