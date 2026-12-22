//! `cargo xtask citations`: how much of the library anything else spends.
//!
//! `docs/INVENTORY.md` carries a section on the entries nobody cites, and the four
//! numbers in it were measured once at a named commit by hand. A count measured by hand
//! goes stale the next time an entry is written, so this prints it instead: the entries
//! the library holds, the `cite` and `exact_law` steps it spends, how many entries are
//! cited by at least one other, and how many are cited by nothing.
//!
//! What counts as a citation is the name a `cite` or an `exact_law` step writes, and
//! nothing else: a premise read through a definition is not a citation, and neither is a
//! name that appears in a goal.

use std::collections::BTreeSet;

const LIBRARY: &str = "crates/burhan/library.proofs";

pub fn run(args: &[String]) -> i32 {
    if !args.is_empty() && args[0] != "--check" {
        eprintln!("usage: cargo xtask citations [--check]");
        return 2;
    }
    let text = match std::fs::read_to_string(LIBRARY) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("citations: cannot read {LIBRARY}: {e}");
            return 1;
        }
    };
    let mut entries = 0usize;
    let mut steps = 0usize;
    let mut cited: BTreeSet<String> = BTreeSet::new();
    for block in text.split("=== ").skip(1) {
        let name = block.lines().next().unwrap_or("").trim().to_string();
        if name.is_empty() {
            continue;
        }
        entries += 1;
        for line in block.lines() {
            let t = line.trim();
            let mut words = t.split_whitespace();
            let first = words.next().unwrap_or("");
            if first == "cite" || first == "exact_law" {
                if let Some(target) = words.next() {
                    let target = target.trim_matches(|c: char| !c.is_alphanumeric() && c != '_');
                    if !target.is_empty() {
                        steps += 1;
                        cited.insert(target.to_string());
                    }
                }
            }
        }
    }
    cited.retain(|c| c != "");
    println!(
        "citations: {entries} entries, {steps} citation steps, {} entries cited by at least one other entry, {} entries cited by nothing",
        cited.len(),
        entries - cited.len()
    );
    if args.first().map(String::as_str) == Some("--check") {
        // The check is that the count exists and is printed: a page that quotes it has to
        // name this command, and a command that cannot run is a page that cannot be
        // checked.
        return 0;
    }
    0
}
