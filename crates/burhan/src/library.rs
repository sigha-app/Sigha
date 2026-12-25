//! One entry of `crates/burhan/library.proofs`, read by name.
//!
//! The library is the single source of every proof in this tree: an entry is a
//! script, and a test that runs a proof reads it here rather than carrying a second
//! copy of the text.
//!
//! What was here before this was a `rows()` index - every registered theorem
//! rebuilt through the kernel, with its module, its occurrence count and its place
//! in the call graph. It walked `catalogue::MODULES`, and the `derived()` lists
//! those modules registered left with the hand-built theorems at 333e7b89, so it
//! returned an empty vector and `examples/library.rs` wrote a file of zero rows. An
//! index that is empty looks like coverage and is not, so both went.

/// Whether what follows an entry's name is the end of that line.
///
/// `\n` alone is not the test: a Windows checkout of this file carries CRLF, and a
/// reader that insisted on `\n` found no entry at all there. That is the failure
/// three tests had on the Windows job - the entry is compiled in with
/// `include_str!`, so the bytes are the checkout's, and the checkout's line
/// endings are the platform's. Both are the end of the line, so both are accepted
/// here rather than in each reader.
fn starts_an_entry(rest: &str) -> bool {
    rest.starts_with('\n') || rest.starts_with("\r\n")
}

/// Whether a line of an entry is a header the interpreter never sees.
///
/// The set is one list in one place, because a line that one reader strips and another
/// passes to the interpreter is a script that builds in one tool and not the other. The
/// `born:`, `cost_at_birth:` and `lib:` lines are `xtask provenance`'s, and `kind:` says
/// whether a proof is a target or support, or `unrecorded` when its author never said.
pub fn is_header_line(line: &str) -> bool {
    const HEADERS: [&str; 8] = [
        "source: ",
        "state: ",
        "why: ",
        "layer: ",
        "born: ",
        "cost_at_birth: ",
        "lib: ",
        "kind: ",
    ];
    HEADERS.iter().any(|h| line.starts_with(h))
}

/// One entry's script, by name: the body the interpreter runs, without the header
/// lines (`===`, `source:`, `state:`, `why:`, and the provenance lines) it never sees.
pub fn script(name: &str) -> Option<String> {
    script_in(include_str!("../library.proofs"), name)
}

/// The same read over a library handed in, which is what makes the CRLF case
/// testable: `include_str!` bakes in one checkout's line endings, and the case
/// that broke is the other checkout's.
pub fn script_in(library: &str, name: &str) -> Option<String> {
    let entry = library
        .split("=== ")
        .find(|e| e.starts_with(name) && starts_an_entry(&e[name.len()..]))?;
    let body: Vec<&str> = entry.lines().skip(1).filter(|l| !is_header_line(l)).collect();
    Some(body.join("\n") + "\n")
}

/// Whether an entry asked for the layer: the `layer: on` header line.
///
/// The layer is not in the environment the library is checked in, so an entry
/// that uses a rule of `LAYER` has to say so, and this is where it says it. The
/// word is the whole of the flag: an entry without the line runs in `Env::nat()`,
/// where the twenty-four rules are and the layer is off.
pub fn layer_on(name: &str) -> bool {
    layer_on_in(include_str!("../library.proofs"), name)
}

/// The same read over a library handed in.
pub fn layer_on_in(library: &str, name: &str) -> bool {
    let Some(entry) = library
        .split("=== ")
        .find(|e| e.starts_with(name) && starts_an_entry(&e[name.len()..]))
    else {
        return false;
    };
    entry.lines().any(|l| l.trim() == "layer: on")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The header states how many entries the file carries, and nothing generates
    /// that number.
    ///
    /// It is the one number in this tree a command does not write: the generators
    /// read `library.proofs` and never count its header, so a rebase that keeps
    /// both sides' entries leaves the header stating the old count and every gate
    /// still green. It read 650 against a tree of 650 here, and the number had been
    /// typed by hand to get there.
    #[test]
    fn the_header_states_the_number_of_entries_the_file_carries() {
        let library = include_str!("../library.proofs");
        let stated: usize = library
            .lines()
            .filter_map(|line| line.strip_prefix("# "))
            .filter_map(|rest| rest.strip_suffix(" entries."))
            .filter_map(|count| count.parse().ok())
            .next()
            .expect("the header states `# N entries.`");
        let carried = library.lines().filter(|line| line.starts_with("=== ")).count();
        assert_eq!(
            stated, carried,
            "the header states {stated} entries and the file carries {carried}"
        );
    }

    /// A Windows checkout of this file carries CRLF, `include_str!` bakes in the
    /// checkout, and a reader that insisted on `\n` after the name found no entry
    /// at all there. Three tests failed on the Windows job for that and nothing
    /// else, and the same three passed on linux in the same run.
    #[test]
    fn an_entry_is_found_through_a_crlf_copy() {
        let library = include_str!("../library.proofs");
        let crlf = library.replace("\r\n", "\n").replace('\n', "\r\n");
        assert!(crlf.contains("\r\n"), "the copy is the CRLF one");
        let entry = script_in(&crlf, "add_zero").expect("the entry is found through CRLF");
        assert!(
            entry.contains("goal: forall a. a + 0 = a"),
            "the body is the entry's own: {entry}"
        );
        assert!(
            !entry.contains('\r'),
            "no carriage return reaches the interpreter: {entry:?}"
        );
    }

    /// A name that is the start of another entry's name is not that entry: the
    /// reader matches a name up to the end of its line, not a prefix.
    #[test]
    fn a_name_that_is_a_prefix_of_another_is_not_that_entry() {
        let library = include_str!("../library.proofs");
        assert!(script_in(library, "add_zero").is_some());
        assert!(script_in(library, "add_ze").is_none(), "a prefix is not a name");
    }
}

/// The four entries the clause gadget adds close, and at the numbers their own
/// `state:` lines claim.
///
/// Run through `run_script` on `Env::nat()`, which is the path the library takes:
/// the definitions are expanded there and not by the script parser, so a goal written
/// with `ClauseEq` closes here and is refused by `burhan-script`, which reads no
/// definitions. That difference is why this is a test and not a command line.
#[test]
fn the_clause_gadget_entries_close_at_their_numbers() {
    let env = crate::kernel::Env::nat();
    for (name, steps) in [
        ("gadget_unique", 13usize),
        ("clause_eq_points", 15),
        ("composition_two_clauses", 7),
        ("size_two_clauses", 3),
        ("nat_no_zero_divisors", 33),
        ("sum_one", 63),
        ("nat_one_divisors", 118),
        ("row_bound", 47),
    ] {
        let text = script(name).unwrap_or_else(|| panic!("the library has no `{}` entry", name));
        let closed = crate::kernel::run_script(&env, &text)
            .unwrap_or_else(|e| panic!("the entry `{}` was refused: {}", name, e));
        assert_eq!(closed.steps(), steps, "the entry `{}` closes at another count", name);
    }
}

/// Every entry closes, and at the three numbers its `state:` line states.
///
/// The suite pinned eight entries - `the_clause_gadget_entries_close_at_their_numbers` -
/// and the header count, so a change to the kernel could leave the library broken and
/// every gate green: measured on `fix/rewrite-chain-scan`, a one-line change to
/// `rewrite_chain` broke `le_trans_gap`, `eisenstein_gaussian_prime_remainder_law` and
/// `gaussian_prime_three_mod_four_is_not_two_squares` while all 288 tests passed. A
/// number in the library is a claim about what the kernel does with that script, and a
/// claim nothing checks is a comment.
///
/// There is no list of exceptions: an entry either runs and matches, or the test names
/// it. The one entry that asks for the layer (`layer: on`) runs in `Env::nat_with_layer`,
/// which is the environment its `closed-layer` state says it closed in.
#[test]
fn every_entry_closes_at_the_numbers_it_states() {
    let library = include_str!("../library.proofs");
    let plain = crate::kernel::Env::nat();
    let layered = crate::kernel::Env::nat_with_layer();
    let mut wrong: Vec<String> = Vec::new();
    let mut checked = 0usize;
    for entry in library.split("=== ").skip(1) {
        let Some(name) = entry.lines().next().map(str::trim) else {
            continue;
        };
        if name.is_empty() {
            continue;
        }
        let mut claimed: Option<(usize, usize, usize)> = None;
        for line in entry.lines() {
            if let Some(rest) = line.strip_prefix("state:") {
                let (mut s, mut a, mut w) = (None, None, None);
                for tok in rest.split_whitespace() {
                    if let Some(v) = tok.strip_prefix("steps=") {
                        s = v.parse().ok();
                    }
                    if let Some(v) = tok.strip_prefix("aux_vars=") {
                        a = v.parse().ok();
                    }
                    if let Some(v) = tok.strip_prefix("witness_vars=") {
                        w = v.parse().ok();
                    }
                }
                if let (Some(s), Some(a), Some(w)) = (s, a, w) {
                    claimed = Some((s, a, w));
                }
            }
        }
        let Some(text) = script_in(library, name) else {
            wrong.push(format!("{name}: the library hands back no script for it"));
            continue;
        };
        let env = if layer_on_in(library, name) { &layered } else { &plain };
        match crate::kernel::run_script(env, &text) {
            Ok(closed) => {
                let got = (closed.steps(), closed.aux_vars(), closed.witness_vars());
                match claimed {
                    Some(claim) if claim == got => checked += 1,
                    Some(claim) => wrong.push(format!(
                        "{name}: states steps={} aux={} witness={}, measures steps={} aux={} witness={}",
                        claim.0, claim.1, claim.2, got.0, got.1, got.2
                    )),
                    None => wrong.push(format!("{name}: no state line with the three numbers")),
                }
            }
            Err(e) => wrong.push(format!("{name}: refused: {e}")),
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {} entries do not close at their numbers:\n{}",
        wrong.len(),
        checked + wrong.len(),
        wrong.join("\n")
    );
    assert!(checked > 0, "the library handed back no entries to check");
}
