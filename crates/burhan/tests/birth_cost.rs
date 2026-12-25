//! A new entry was born today, so its birth cost is the numbers it states.
//!
//! The library test checks that no entry was born cheaper than it is now, which
//! catches a birth cost that was never filled in. It cannot catch a birth cost
//! that is merely wrong in the other direction - an entry born at ten steps and
//! stating ten, but written down as twelve - because twelve is still not less
//! than ten. This test closes that: an entry `main` does not carry is new, and a
//! new entry's `cost_at_birth` has to be its `state:` to the letter.
//!
//! WHAT THIS DOES NOT SAY: nothing about an entry that `main` already carries.
//! Seventeen entries on `main` have no `cost_at_birth` line at all and their
//! absence is history, not a claim; inventing a birth cost for them would be the
//! same guess this test exists to refuse. The rule for those is in the library
//! test: the next time one is touched, the line is written from its numbers at
//! that moment and its `source:` says it arrived late.

use std::collections::BTreeMap;
use std::process::Command;

/// The three numbers an entry states, and the three it was born at.
type Numbers = (usize, usize, usize);

/// `name -> (state, birth)` for every entry that carries a `state:` line.
fn numbers(library: &str) -> BTreeMap<String, (Numbers, Option<Numbers>)> {
    let mut out = BTreeMap::new();
    for entry in library.split("=== ").skip(1) {
        let Some(name) = entry.lines().next().map(str::trim) else {
            continue;
        };
        if name.is_empty() {
            continue;
        }
        let mut state = None;
        let mut birth = None;
        for line in entry.lines() {
            if line.starts_with("state:") {
                state = three(line);
            }
            if let Some(rest) = line.strip_prefix("cost_at_birth:") {
                birth = three(rest);
            }
        }
        if let Some(state) = state {
            out.insert(name.to_string(), (state, birth));
        }
    }
    out
}

/// The three numbers on a line, whichever spelling of the keys it uses.
fn three(line: &str) -> Option<Numbers> {
    let (mut s, mut a, mut w) = (None, None, None);
    for tok in line.split_whitespace() {
        if let Some(v) = tok.strip_prefix("steps=") {
            s = v.parse().ok();
        }
        if let Some(v) = tok
            .strip_prefix("aux_vars=")
            .or_else(|| tok.strip_prefix("aux="))
        {
            a = v.parse().ok();
        }
        if let Some(v) = tok
            .strip_prefix("witness_vars=")
            .or_else(|| tok.strip_prefix("witness="))
        {
            w = v.parse().ok();
        }
    }
    match (s, a, w) {
        (Some(s), Some(a), Some(w)) => Some((s, a, w)),
        _ => None,
    }
}

/// `main`'s library, as the file itself rather than as a count.
///
/// `origin/main` first because a clone has one and a detached checkout may not;
/// `main` second for a repository whose remote is spelled differently. A branch
/// with neither cannot be compared, and the test says so instead of passing.
fn main_library() -> Option<String> {
    for rev in ["origin/main", "main"] {
        let out = Command::new("git")
            .args(["show", &format!("{rev}:crates/burhan/library.proofs")])
            .output()
            .ok()?;
        if out.status.success() {
            return Some(String::from_utf8_lossy(&out.stdout).into_owned());
        }
    }
    None
}

#[test]
fn a_new_entry_was_born_at_the_numbers_it_states() {
    let Some(old) = main_library() else {
        panic!(
            "no `origin/main` and no `main` in this checkout, so a new entry cannot be told \
             from an old one. The test refuses rather than passing: a branch nobody can \
             compare is a branch whose birth costs nobody checked"
        );
    };
    let before = numbers(&old);
    let now = numbers(include_str!("../library.proofs"));
    let mut wrong: Vec<String> = Vec::new();
    let mut checked = 0usize;
    for (name, (state, birth)) in &now {
        if before.contains_key(name) {
            continue;
        }
        checked += 1;
        match birth {
            Some(birth) if birth == state => {}
            Some(birth) => wrong.push(format!(
                "{name} is new and was born at steps={} aux={} witness={} while it states \
                 steps={} aux={} witness={}",
                birth.0, birth.1, birth.2, state.0, state.1, state.2
            )),
            None => wrong.push(format!("{name} is new and carries no `cost_at_birth:` line")),
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {} new entries were not born at the numbers they state:\n  {}",
        wrong.len(),
        checked,
        wrong.join("\n  ")
    );
}
