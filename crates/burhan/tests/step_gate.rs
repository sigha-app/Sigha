//! No entry that was already in the library is allowed to get longer.
//!
//! A step count is the one number in this tree that a change can quietly move. Adding
//! an entry is visible in the header and in the diff; an entry that costs ten more
//! steps after a kernel change is one line in a file nobody diffs, and the counter is
//! only worth what it is checked against. So the check is here and it compares to
//! `main`: an entry that `main` carries and this branch carries with a bigger number
//! fails the branch, and an entry that `main` does not carry is new and is allowed to
//! cost anything.
//!
//! THE HEADER IS NOT THE REFERENCE. `# N entries.` says how many there are and nothing
//! about what they cost; a branch can add an entry, update the header, and leave every
//! existing count worse. `main` is the reference because `main` is what the numbers
//! were measured against when they were written down.

use std::collections::BTreeMap;
use std::process::Command;

/// The entries of a library file as `name -> steps`, in file order.
fn counts(library: &str) -> BTreeMap<String, u64> {
    let mut out = BTreeMap::new();
    let mut name: Option<String> = None;
    for line in library.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            name = Some(rest.trim().to_string());
            continue;
        }
        if let Some(rest) = line.strip_prefix("state: ") {
            let Some(entry) = &name else { continue };
            for field in rest.split_whitespace() {
                if let Some(steps) = field.strip_prefix("steps=") {
                    if let Ok(n) = steps.parse::<u64>() {
                        out.insert(entry.clone(), n);
                    }
                }
            }
        }
    }
    out
}

/// `main`'s library, as the file itself rather than as a count.
///
/// `origin/main` first because a clone has one and a detached checkout may not; `main`
/// second for a repository whose remote is spelled differently. A branch with neither
/// cannot be compared, and the test says so instead of passing quietly.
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

/// The entries that cost more than they did, as the lines the failure prints.
fn grew(before: &str, after: &str) -> Vec<String> {
    let before = counts(before);
    let after = counts(after);
    let mut out = Vec::new();
    for (name, old_steps) in &before {
        let Some(new_steps) = after.get(name) else {
            // Removed: allowed, and not this test's business.
            continue;
        };
        if new_steps > old_steps {
            out.push(format!(
                "{name}: {old_steps} -> {new_steps} steps (+{})",
                new_steps - old_steps
            ));
        }
    }
    out
}

#[test]
fn the_gate_reads_a_growth_and_ignores_the_rest() {
    let before = "=== a\nstate: closed steps=10 aux_vars=1 witness_vars=0\n=== b\nstate: closed steps=5 aux_vars=0 witness_vars=0\n";
    // `a` grew, `b` shrank, `c` is new: one line, and it names `a`.
    let after = "=== a\nstate: closed steps=14 aux_vars=1 witness_vars=0\n=== b\nstate: closed steps=2 aux_vars=0 witness_vars=0\n=== c\nstate: closed steps=99 aux_vars=0 witness_vars=0\n";
    assert_eq!(grew(before, after), vec!["a: 10 -> 14 steps (+4)".to_string()]);
    // A deleted entry is not a growth.
    let deleted = "=== a\nstate: closed steps=10 aux_vars=1 witness_vars=0\n";
    assert!(grew(before, deleted).is_empty());
}

#[test]
fn no_entry_that_main_carries_got_longer() {
    let Some(old) = main_library() else {
        panic!(
            "no `origin/main` and no `main` in this checkout, so the step counts cannot be \
             compared. The gate refuses rather than passing: a branch nobody can compare is \
             a branch whose numbers nobody checked"
        );
    };
    let now = include_str!("../library.proofs");
    let grew = grew(&old, now);
    assert!(
        grew.is_empty(),
        "{} entries got longer than `main` carries them:\n  {}",
        grew.len(),
        grew.join("\n  ")
    );
}
