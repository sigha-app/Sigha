//! How much of the library a person can actually reach.
//!
//! The library is a file of entries and the counter counts entries and steps, so a
//! row that nothing calls still counts. This file measures the other number: the
//! entries reachable from a root, where a root is an entry named in code outside
//! `library.proofs` - a test, a binary, a table in `library.rs` - and reachability
//! is the transitive closure of the citations inside the library (`cite`,
//! `exact_law`, `peel`, `elim`).
//!
//! THE NUMBERS ARE STATED AND ASSERTED, NOT PRINTED AND FORGOTTEN. A library that
//! grows by one entry changes the totals, and a connected number that moves without
//! anyone deciding it should is the failure this file exists to catch: update the
//! constants below in the change that moves them, and say in the commit why the
//! connected part grew or shrank.
//!
//! THE ROOTS ARE READ, NOT LISTED. Hard-coding the 52 names would make this a
//! second copy of a fact the tree already carries, and the copy would be the one
//! that goes stale. The scan reads the workspace the test is built in, so a file
//! that starts naming an entry is a root the day it lands.
//!
//! WHAT THIS DOES NOT SAY: a name in a comment is not a use, and the scan skips
//! comment lines for that reason; it does not read a name built at run time from
//! pieces, and it does not know that a `spot` table naming an entry is a check of
//! that entry rather than a call of it. Both directions are counted as a root,
//! which is the conservative side for a reachability number.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Measured on `6b2867c7` with the six `gf7_times_omega_at_*`, the eight `exprep_*`,
/// `pow_two_of_sum`, the five `cosine_sixty_*`, the four mod-twelve entries, the five
/// remainder-family entries, the three root identities, the four `divmod_*`/`bezout_*`
/// entries, `divmod_pow_zero` and the three that give a unit's order its least exponent in
/// the library.
///
/// THE CONNECTED PART DOES NOT MOVE IN THIS ONE. Nothing in code names any of the three new
/// entries, and no entry the connected part already carries cites them: `divmod_pow_one_dec`
/// cites `euclidean_division` and `divmod_remainder_unique`, `divmod_pow_search` cites
/// `divmod_pow_one_dec`, and `divmod_pow_least` cites `divmod_pow_search` - reachability
/// runs from a root down through citations, so an entry that cites a connected entry does
/// not join it. 99 entries and 7,067 steps stay as they are.
///
/// MEASURED AGAIN ON `c0170c0` AFTER THE TEST CUT, AND THE CONNECTED PART SHRANK WITH THE ROOTS.
/// Twenty-two roots left in the same change: the seven clause-gadget entries the library test named
/// (`clause_eq_points`, `composition_two_clauses`, `gadget_unique`, `nat_no_zero_divisors`,
/// `nat_one_divisors`, `size_two_clauses`, `sum_one`), the fourteen covering-family entries the
/// witness tests named (`corner_arm_a` through `corner_arm_d`, `corner_bound`, `corner_mixed`,
/// `corner_region`, `covering_norm_witness`, `edge_branch_b`, `edge_branch_d`, `norm_witness`,
/// `parallelogram_bound`, `square_bound_pair`, `square_pair_bound`), and `even_or_odd`.
///
/// NOT ONE ENTRY LEFT THE LIBRARY. All 765 are still there and still close at the numbers they
/// state, and each of the twenty-two is still closed by the library run itself - what went is the
/// only line of code outside the library that named it. So 74 roots are 52, and the connected part
/// follows them down: 99 entries are 86 and 7,067 steps are 6,640. The assertion is not weaker for
/// it: a name that comes back into code moves these numbers up again, and the next change has to
/// update them and say why.
///
/// One entry has been added since, `gram_det_three_quarters` (4*det = 3 = |D|). It is an index
/// over roots the library already carried, so it is one entry and three steps against the same 52
/// roots: 766 and 41,482.
///
/// THE SIGNED CHANNELS CHANGE MOVES THE TOTALS AND NOTHING ELSE YET. It adds the entries that carry
/// one number on two channels, where subtraction on one is addition on the other: the library goes
/// from 766 entries and 41,482 steps to 788 and 41,781. The roots are read from the tree, so any
/// name the change puts in code is a root the day it lands.
/// THE DIMENSION LAW AT d=3 MOVES THE TOTALS. It adds the bound for every cell without a
/// classification, the entries that refuse the floor of 2.0314 as a proof step, and the
/// arithmetic ones that follow them: the library goes from 792 entries and 41,836 steps to
/// 809 and 42,055.
const ENTRIES: usize = 823;
const STEPS: usize = 42_388;
const ROOTS: usize = 52;
const CONNECTED_ENTRIES: usize = 86;
const CONNECTED_STEPS: usize = 6_640;

fn library() -> &'static str {
    include_str!("../library.proofs")
}

/// An entry: the steps it states, and the entries it cites.
struct Entry {
    steps: usize,
    cites: BTreeSet<String>,
}

fn identifiers(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let starts = bytes[i].is_ascii_alphabetic() || bytes[i] == b'_';
        if !starts {
            i += 1;
            continue;
        }
        let start = i;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        out.push(&text[start..i]);
    }
    out
}

fn entries(text: &str) -> BTreeMap<String, Entry> {
    let mut out = BTreeMap::new();
    let mut rest = text;
    // An entry begins with a line that is exactly `=== name`.
    while let Some(at) = rest.find("=== ") {
        let after = &rest[at + 4..];
        let Some(name_end) = after.find('\n') else { break };
        let name = after[..name_end].trim().to_string();
        if name.is_empty() || name.contains(' ') {
            rest = after;
            continue;
        }
        let body_start = name_end + 1;
        let next = after[body_start..]
            .find("\n=== ")
            .map(|i| body_start + i)
            .unwrap_or(after.len());
        let body = &after[body_start..next];
        let mut steps = 0usize;
        for line in body.lines() {
            if let Some(at) = line.find("steps=") {
                if line.trim_start().starts_with("state:") || line.trim_start().starts_with("cost_at_birth:") {
                    let digits: String = line[at + 6..].chars().take_while(|c| c.is_ascii_digit()).collect();
                    if let Ok(n) = digits.parse::<usize>() {
                        if line.trim_start().starts_with("state:") || steps == 0 {
                            steps = n;
                        }
                    }
                }
            }
        }
        let mut cites = BTreeSet::new();
        for line in body.lines() {
            let words = identifiers(line);
            for pair in words.windows(2) {
                if matches!(pair[0], "cite" | "exact_law" | "peel" | "elim") {
                    cites.insert(pair[1].to_string());
                }
            }
        }
        out.insert(name, Entry { steps, cites });
        rest = &after[next..];
    }
    out
}

fn repo_root() -> PathBuf {
    // crates/burhan -> crates -> the workspace root.
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("the crate sits two directories under the workspace root")
        .to_path_buf()
}

fn wanted(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("rs") | Some("toml") | Some("yml")
    )
}

fn skip_dir(path: &Path) -> bool {
    matches!(
        path.file_name().and_then(|n| n.to_str()),
        Some("target") | Some(".git") | Some("node_modules")
    )
}

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(read) = fs::read_dir(dir) else { return };
    for item in read.flatten() {
        let path = item.path();
        if path.is_dir() {
            if !skip_dir(&path) {
                collect(&path, out);
            }
        } else if wanted(&path) {
            out.push(path);
        }
    }
}

/// Every entry named on a line of code outside the library, comments skipped.
fn roots(library_path: &Path, names: &BTreeSet<String>) -> BTreeSet<String> {
    let mut files = Vec::new();
    collect(&repo_root(), &mut files);
    let mut out = BTreeSet::new();
    for file in files {
        if file == library_path {
            continue;
        }
        let Ok(text) = fs::read_to_string(&file) else { continue };
        for line in text.lines() {
            let trimmed = line.trim_start();
            if trimmed.starts_with("//") || trimmed.starts_with('#') || trimmed.starts_with("/*") {
                continue;
            }
            for word in identifiers(line) {
                if names.contains(word) {
                    out.insert(word.to_string());
                }
            }
        }
    }
    out
}

#[test]
fn the_connected_part_of_the_library_is_the_number_this_file_states() {
    let text = library();
    let entries = entries(text);
    let names: BTreeSet<String> = entries.keys().cloned().collect();
    let library_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("library.proofs");

    let total_steps: usize = entries.values().map(|e| e.steps).sum();
    assert_eq!(
        entries.len(),
        ENTRIES,
        "the library carries {} entries and this file states {ENTRIES}: update the constants and say why",
        entries.len()
    );
    assert_eq!(
        total_steps, STEPS,
        "the library states {total_steps} steps and this file states {STEPS}: update the constants and say why"
    );

    let roots = roots(&library_path, &names);
    let mut connected: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<String> = roots.iter().cloned().collect();
    while let Some(name) = stack.pop() {
        if !connected.insert(name.clone()) {
            continue;
        }
        if let Some(entry) = entries.get(&name) {
            for dep in &entry.cites {
                if names.contains(dep) && !connected.contains(dep) {
                    stack.push(dep.clone());
                }
            }
        }
    }
    let connected_steps: usize = connected
        .iter()
        .filter_map(|n| entries.get(n))
        .map(|e| e.steps)
        .sum();

    assert_eq!(
        roots.len(),
        ROOTS,
        "{} entries are named in code outside the library and this file states {ROOTS}: update the constants and say why",
        roots.len()
    );
    assert_eq!(
        connected.len(),
        CONNECTED_ENTRIES,
        "{} entries are reachable from a root and this file states {CONNECTED_ENTRIES}: update the constants and say why",
        connected.len()
    );
    assert_eq!(
        connected_steps, CONNECTED_STEPS,
        "the connected part states {connected_steps} steps and this file states {CONNECTED_STEPS}: update the constants and say why"
    );

    eprintln!(
        "connected: {} of {} entries, {} of {} steps ({} of {} roots named in code)",
        connected.len(),
        entries.len(),
        connected_steps,
        total_steps,
        roots.len(),
        entries.len()
    );
}
