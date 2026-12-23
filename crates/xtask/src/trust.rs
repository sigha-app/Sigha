//! `cargo xtask trust`: two numbers and a ratchet that keeps both honest.
//!
//! A single "trust" number can be inflated by adding trivial library entries, so
//! this prints two and pins both in `gates/trust.tsv`:
//!
//! - **verified**: the library entries whose `state:` says `closed`. An entry that
//!   states a claim and closes it is the only thing here that counts as proof, so
//!   the number may only go up.
//! - **assumptions**: the kernel's rules, read off the three lists in `kernel.rs`
//!   (`ARITHMETIC`, `LOGIC`, `NUMERAL`). These are the steps the checker accepts
//!   without proving them, so the number may only go down.
//!
//! A ratio would hide both: deleting an entry and adding a rule leaves it where it
//! was. The ratchet refuses either move, and says which one it saw.
//!
//! The other two are the limits register, `gates/laws/limits.txt`, split by whether
//! anybody has looked at the row:
//!
//! - **named**: a row whose class says why it is safe - a `limit:` with its ceiling,
//!   a `guarded:`, a `witness:`, or a `none:` with a reason written after it.
//! - **unnamed**: a row classed `none: unrecorded`, which is a site in the code that
//!   nobody has examined. This is the debt, and it is pinned: a pull request that
//!   adds a comparison or a `checked_` call without a reason raises it and is
//!   refused. The way down is the way to a better number.
//!
//! A check that cannot find a number it needs refuses to run rather than printing a
//! zero: a zero is a claim.

use std::collections::BTreeMap;
use std::path::Path;

const LIBRARY: &str = "crates/burhan/library.proofs";
const LIMITS: &str = "gates/laws/limits.txt";
const RATCHET: &str = "gates/trust.tsv";

/// The class that says nobody examined a limits row. The word is the law's, not this
/// command's: `none: unrecorded` is what `cargo xtask laws` writes for a site no one
/// has read.
const UNRECORDED: &str = "none: unrecorded";

/// The three lists the kernel counts its rules by, in the order the file declares
/// them.

pub fn run(args: &[String]) -> i32 {
    let mut write = false;
    for a in args {
        match a.as_str() {
            "--write" => write = true,
            "--check" => write = false,
            "--help" | "-h" => {
                println!("usage: cargo xtask trust [--check | --write]");
                println!();
                println!("  --check  the default: the two numbers against gates/trust.tsv");
                println!("  --write  record them, refusing a value that moves the wrong way");
                return 0;
            }
            other => {
                eprintln!("trust: `{other}` is not an argument this takes");
                return 2;
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let (closed, entries, steps, aux, witness) = match library_counts(&root) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("trust: {e}");
            return 1;
        }
    };
    let rules = match kernel_rules(&root) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("trust: {e}");
            return 1;
        }
    };
    let (limit_sites, unrecorded) = match limit_counts(&root) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("trust: {e}");
            return 1;
        }
    };

    let named = limit_sites - unrecorded;
    println!("trust: proved {closed} library entries closed, of {entries}");
    // `introduced_vars` is the two columns added together and is not stored anywhere:
    // a third number in the file would be a number that could disagree with the two
    // it is made of.
    println!(
        "trust: steps {steps} over {entries} entries, aux_vars {aux}, witness_vars {witness}, introduced_vars {}",
        aux + witness
    );
    println!("trust: kernel rules {} named", rules.len());
    println!("trust: named {named} limits rows with a reason written on them");
    println!("trust: unnamed {unrecorded} limits rows nobody examined");
    println!("trust:   {}", rules.join(" "));
    // The per-crate split. Every number this counts lives in burhan today, and a
    // crate with no entries and no rules says zero rather than being left out: a
    // crate that is missing from the table reads as one nobody measured.
    let mut per_crate: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for dir in crate_dirs(&root) {
        per_crate.insert(dir.clone(), (0, 0));
    }
    per_crate.insert("burhan".to_string(), (closed, rules.len()));
    for (krate, (v, a)) in &per_crate {
        println!("trust: crate {krate} proved {v} kernel rules {a}");
    }
    println!("trust: limits {limit_sites} sites, {named} named + {unrecorded} unnamed");

    if write {
        let previous = ratchet(&root).unwrap_or_default();
        if let Some(p) = previous.get("proved") && closed < p.value {
            eprintln!(
                "trust: proved fell from {} to {closed}; a closed entry that left the library is a proof the tree no longer has, and recording it would hide that",
                p.value
            );
            return 1;
        }
        if let Some(p) = previous.get("kernel_rules") && rules.len() > p.value {
            eprintln!(
                "trust: kernel rules rose from {} to {}; a rule the checker accepts without proving it is a decision, not a measurement, and the row's reason has to be rewritten by hand",
                p.value,
                rules.len()
            );
            return 1;
        }
        if let Some(p) = previous.get("unnamed") && unrecorded > p.value {
            eprintln!(
                "trust: unnamed rose from {} to {unrecorded}; a limits row nobody examined is debt, and recording it would write the debt down as the baseline",
                p.value
            );
            return 1;
        }
        let reason = |name: &str, fallback: &str| -> String {
            previous
                .get(name)
                .map(|p| p.reason.clone())
                .unwrap_or_else(|| fallback.to_string())
        };
        let text = format!(
            "# The trust ratchet: seven numbers, each with the reason written on its row.\n\
             #\n\
             # `proved` may only go up, and `kernel_rules` and `unnamed` may only go down.\n\
             # `named` is not a ratchet: it may rise, but the recorded value must equal the\n\
             # measured one - a direction is not a value. `steps`, `aux_vars` and\n\
             # `witness_vars` are the same, recorded and compared for equality. The two\n\
             # variable columns are separate because they are different things: an `obtain`\n\
             # binds a variable the proof needed, and an `exists_intro` names the witness the\n\
             # goal quantifies. `introduced_vars` is their sum and is printed, never written\n\
             # down: a stored total is a third number that can disagree with the two it is\n\
             # made of. Every row carries the sentence that\n\
             # says what it holds, because a number that moves without one is a number that\n\
             # moved silently.\n\
             #\n\
             # One number alone can be gamed - add trivial entries, drop a rule - so all six\n\
             # are printed together and every direction is pinned. A row whose number has to\n\
             # move in the allowed direction is edited by hand, reason and all; `--write`\n\
             # records the counts and keeps each row's existing sentence.\n\
             # Written by `cargo xtask trust --write`.\n\
             proved\t{closed}\t{}\n\
             kernel_rules\t{}\t{}\n\
             named\t{named}\t{}\n\
             unnamed\t{unrecorded}\t{}\n\
             steps\t{steps}\t{}\n\
             aux_vars\t{aux}\t{}\n\
             witness_vars\t{witness}\t{}\n",
            reason("proved", "the library entries that state a claim and close it"),
            rules.len(),
            reason("kernel_rules", "every name the kernel asserts a conclusion for, plus every name the three lists give a script: the union `cargo xtask trust-rules` prints, with the place each name came from"),
            reason("named", "limits rows that carry a reason of their own"),
            reason("unnamed", "limits rows nobody has examined"),
            reason("steps", "the steps the library's proofs spend, summed over its entries"),
            reason("aux_vars", "the auxiliary variables the library's proofs introduce with `obtain`, summed over its entries"),
            reason("witness_vars", "the witnesses the library's proofs introduce with an `exists_intro` that names one or an `obtain` that is handed one, summed over its entries"),
        );
        if let Err(e) = std::fs::write(root.join(RATCHET), text) {
            eprintln!("trust: {RATCHET} could not be written: {e}");
            return 1;
        }
        println!(
            "trust: {RATCHET} recorded {closed} proved, {} kernel rules, {named} named, {unrecorded} unnamed",
            rules.len()
        );
        return 0;
    }

    let pins = match ratchet(&root) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("trust: {e}");
            return 1;
        }
    };
    for name in ["proved", "kernel_rules", "named", "unnamed", "steps", "aux_vars", "witness_vars"] {
        match pins.get(name) {
            Some(pin) => println!("trust: pin {name} {} - {}", pin.value, pin.reason),
            // A row that is not there yet is said to be missing rather than skipped:
            // `proved` and `kernel_rules` always have one, and the two totals were
            // added later, so a tree written before them has four rows and not six.
            None => println!("trust: pin {name} none - the file has no row for it yet"),
        }
    }
    let measured = Measured {
        proved: closed,
        rules: rules.len(),
        named,
        unnamed: unrecorded,
        steps,
        aux,
        witness,
    };
    if measured.proved > pins["proved"].value
        || measured.rules < pins["kernel_rules"].value
        || measured.unnamed < pins["unnamed"].value
    {
        println!(
            "trust: the tree is ahead of the pin; `cargo xtask trust --write` records {} proved, {} rules and {} unnamed",
            measured.proved, measured.rules, measured.unnamed
        );
    }
    let found = disagreements(&measured, &pins);
    for line in &found {
        eprintln!("{line}");
    }
    if !found.is_empty() {
        return 1;
    }
    println!("trust: all seven numbers hold against {RATCHET}");
    0
}

/// The closed entries and the total, from the library file.
///
/// An entry with no `state:` line is refused rather than counted as open: a proof
/// whose state nobody wrote is a proof nobody has read.
fn library_counts(root: &Path) -> Result<(usize, usize, u64, u64, u64), String> {
    let text = std::fs::read_to_string(root.join(LIBRARY))
        .map_err(|e| format!("{LIBRARY} could not be read: {e}"))?;
    let mut entries = 0;
    let mut closed = 0;
    let mut steps: u64 = 0;
    let mut aux: u64 = 0;
    let mut witness: u64 = 0;
    let mut seen_witness = false;
    let mut open: Option<String> = None;
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("=== ") {
            if let Some(prev) = open.take() {
                return Err(format!(
                    "{LIBRARY}: entry `{prev}` has no `state:` line, so whether it closed is a fact nobody wrote"
                ));
            }
            entries += 1;
            open = Some(name.trim().to_string());
            continue;
        }
        if let Some(state) = line.strip_prefix("state: ") {
            open = None;
            // The line carries the entry's counts after the state: `state: closed
            // steps=15 aux_vars=8`, so the state is the first word and not the line.
            if state.split_whitespace().next() == Some("closed") {
                closed += 1;
            }
            // The two sums the census did not carry: an entry can be replaced by a
            // cheaper one and the count of proofs does not move, so the totals are
            // the only numbers here that say whether the library got shorter.
            for word in state.split_whitespace() {
                if let Some(n) = word.strip_prefix("steps=") {
                    steps += n.parse::<u64>().map_err(|_| {
                        format!("{LIBRARY}: entry {entries} has `steps={n}`, which is not a number")
                    })?;
                }
                if let Some(n) = word.strip_prefix("aux_vars=") {
                    aux += n.parse::<u64>().map_err(|_| {
                        format!("{LIBRARY}: entry {entries} has `aux_vars={n}`, which is not a number")
                    })?;
                }
                // The witnesses: the variables an `exists_intro` names and an
                // `obtain` (`exists_elim`) is handed, which the goal quantifies and
                // the proof therefore had to introduce. The column has no default -
                // a state line without the word is refused below rather than
                // counted as zero.
                if let Some(n) = word.strip_prefix("witness_vars=") {
                    witness += n.parse::<u64>().map_err(|_| {
                        format!("{LIBRARY}: entry {entries} has `witness_vars={n}`, which is not a number")
                    })?;
                    seen_witness = true;
                }
            }
        }
    }
    if let Some(prev) = open {
        return Err(format!(
            "{LIBRARY}: entry `{prev}` has no `state:` line, so whether it closed is a fact nobody wrote"
        ));
    }
    if entries == 0 {
        return Err(format!("{LIBRARY} has no entries; a zero here is a claim"));
    }
    if !seen_witness {
        return Err(format!(
            "{LIBRARY}: entry {entries} has no `witness_vars=` on its state line, and a missing column read as zero is the silence this file exists against"
        ));
    }
    Ok((closed, entries, steps, aux, witness))
}

/// The rule names in the kernel's three lists, per list.
fn kernel_rules(root: &Path) -> Result<Vec<String>, String> {
    // One derivation, in one place: `trust-rules` prints the same names with the place
    // each came from, and this row records the count of that set. Two readers counted
    // this by hand and got two numbers; the number is the tool's now.
    let names = crate::trust_rules::walk(root)?;
    Ok(names.into_keys().collect())
}

/// The rows of the limits register, and how many of them nobody has examined.
fn limit_counts(root: &Path) -> Result<(usize, usize), String> {
    let text = std::fs::read_to_string(root.join(LIMITS))
        .map_err(|e| format!("{LIMITS} could not be read: {e}"))?;
    let mut sites = 0;
    let mut unrecorded = 0;
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        sites += 1;
        let class = line.rsplit('\t').next().unwrap_or("");
        // The class is `none: unrecorded` and nothing else: `none: <a reason>` is a
        // row somebody examined and wrote down, and counting it as unexamined would
        // report the tree worse than it is.
        if class.trim() == UNRECORDED {
            unrecorded += 1;
        }
    }
    if sites == 0 {
        return Err(format!("{LIMITS} has no rows; a zero here is a claim"));
    }
    Ok((sites, unrecorded))
}

/// One pinned number, with the reason written on its row.
///
/// The reason is not decoration: a pin that moves without one is a number changed
/// silently, and the row is where a reader finds out why the ceiling is where it is.
struct Pin {
    value: usize,
    reason: String,
}

/// What the tree measures: the six numbers `gates/trust.tsv` records.
struct Measured {
    proved: usize,
    rules: usize,
    named: usize,
    unnamed: usize,
    steps: u64,
    aux: u64,
    witness: u64,
}

/// Every way the recorded file disagrees with the tree, one line each.
///
/// Three of the numbers are ratchets: `proved` may only go up, `kernel_rules` and
/// `unnamed` only down, and a move in the direction a ratchet allows is not a
/// complaint. The other four are not ratchets. `named`, `steps`, `aux_vars` and
/// `witness_vars` may move either way, but the recorded value has to equal the measured one, because the
/// file is a measurement of a tree and a recorded number that disagrees with it is a
/// number about another tree.
///
/// `named` went unchecked until 21 December: it was printed and never compared, so
/// #17 added two limits rows that carry reasons and the file said 48 while the tree
/// said 51. A direction is not a value, and printing a number is not checking it.
fn disagreements(m: &Measured, pins: &BTreeMap<String, Pin>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let pin = |name: &str| pins.get(name).map(|p| p.value);
    if let Some(p) = pin("proved") && m.proved < p {
        out.push(format!(
            "trust: proved fell to {} from {p}: a closed entry that left the library is a proof the tree no longer has",
            m.proved
        ));
    }
    if let Some(p) = pin("kernel_rules") && m.rules > p {
        out.push(format!(
            "trust: kernel rules rose to {} from {p}: a rule the checker accepts without proving it is a decision, not a measurement",
            m.rules
        ));
    }
    if let Some(p) = pin("unnamed") && m.unnamed > p {
        out.push(format!(
            "trust: unnamed rose to {} from {p}: a limits row nobody examined is debt, and the ratchet does not take on more of it",
            m.unnamed
        ));
    }
    // The four totals. Either direction is a difference, not a direction: `--write`
    // is the only way past it.
    if let Some(p) = pin("named") && m.named != p {
        out.push(format!(
            "trust: named is {} in {RATCHET} and {} in the tree - a difference of {}; the count is not a ratchet, but the recorded value has to equal the measured one, and `cargo xtask trust --write` records this one",
            p,
            m.named,
            m.named as i64 - p as i64
        ));
    }
    if let Some(p) = pin("steps") && m.steps != p as u64 {
        out.push(format!(
            "trust: the library spends {} steps and the pin says {p} - a difference of {}; \n         the pin is a measurement of another tree, and `cargo xtask trust --write` records this one",
            m.steps,
            m.steps as i64 - p as i64
        ));
    }
    if let Some(p) = pin("aux_vars") && m.aux != p as u64 {
        out.push(format!(
            "trust: the library introduces {} aux vars and the pin says {p} - a difference of {}; \n         the pin is a measurement of another tree, and `cargo xtask trust --write` records this one",
            m.aux,
            m.aux as i64 - p as i64
        ));
    }
    if let Some(p) = pin("witness_vars") && m.witness != p as u64 {
        out.push(format!(
            "trust: the library introduces {} witness vars and the pin says {p} - a difference of {}; \n         the pin is a measurement of another tree, and `cargo xtask trust --write` records this one",
            m.witness,
            m.witness as i64 - p as i64
        ));
    }
    out
}

/// The pins, read as `name<TAB>number<TAB>reason` rows.
///
/// A row with no reason is refused: the whole point of writing the number down is
/// that the sentence next to it says what it is holding.
fn ratchet(root: &Path) -> Result<BTreeMap<String, Pin>, String> {
    let path = root.join(RATCHET);
    if !path.exists() {
        return Err(format!(
            "{RATCHET} is not in the tree; the ratchet pins the numbers or it pins nothing"
        ));
    }
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{RATCHET} could not be read: {e}"))?;
    let mut out: BTreeMap<String, Pin> = BTreeMap::new();
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let mut parts = line.splitn(3, '\t');
        let name = parts.next().unwrap_or("").trim().to_string();
        let value: usize = parts
            .next()
            .unwrap_or("")
            .trim()
            .parse()
            .map_err(|_| format!("{RATCHET}: `{name}` has no number"))?;
        let reason = parts.next().unwrap_or("").trim().to_string();
        if reason.is_empty() {
            return Err(format!(
                "{RATCHET}: `{name}` carries no reason; a number that moves without a sentence beside it is a number that moved silently"
            ));
        }
        match name.as_str() {
            "proved" | "kernel_rules" | "named" | "unnamed" | "steps" | "aux_vars" | "witness_vars" => {
                out.insert(name, Pin { value, reason });
            }
            other => return Err(format!("{RATCHET}: `{other}` is not a row this file knows")),
        }
    }
    for needed in ["proved", "kernel_rules", "unnamed"] {
        if !out.contains_key(needed) {
            return Err(format!(
                "{RATCHET} has no `{needed}` row; the ratchet pins proved, kernel_rules and unnamed"
            ));
        }
    }
    Ok(out)
}

/// The crate directories of the workspace, by name.
fn crate_dirs(root: &Path) -> Vec<String> {
    let mut out = Vec::new();
    if let Ok(entries) = std::fs::read_dir(root.join("crates")) {
        for e in entries.flatten() {
            if e.path().join("Cargo.toml").exists() && let Some(name) = e.file_name().to_str() {
                out.push(name.to_string());
            }
        }
    }
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The pins as `gates/trust.tsv` holds them on 21 December, with one row changed.
    fn pins_named_at(value: usize) -> BTreeMap<String, Pin> {
        let mut out = BTreeMap::new();
        for (name, n) in [
            ("proved", 605),
            ("kernel_rules", 33),
            ("named", value),
            ("unnamed", 212),
            ("steps", 37212),
            ("aux_vars", 2907),
            ("witness_vars", 1327),
        ] {
            out.insert(name.to_string(), Pin { value: n, reason: format!("{name} test row") });
        }
        out
    }

    fn measured_named(value: usize) -> Measured {
        Measured { proved: 605, rules: 33, named: value, unnamed: 212, steps: 37212, aux: 2907, witness: 1327 }
    }

    #[test]
    fn a_recorded_named_that_lags_the_tree_is_a_disagreement() {
        // The state #17 left behind: 51 rows carry a reason and the file says 48.
        let found = disagreements(&measured_named(51), &pins_named_at(48));
        assert_eq!(found.len(), 1, "{found:?}");
        let line = &found[0];
        assert!(line.contains("named"), "{line}");
        assert!(line.contains(" 48 ") && line.contains(" 51 "), "both numbers, not one: {line}");
        assert!(line.contains("--write"), "the way out is named: {line}");
    }

    #[test]
    fn a_recorded_named_that_leads_the_tree_is_the_same_disagreement() {
        // Equality is the rule, not a direction: a file that says 51 over a tree that
        // measures 48 is as wrong as the other way round.
        let found = disagreements(&measured_named(48), &pins_named_at(51));
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains("named"), "{}", found[0]);
    }

    #[test]
    fn a_recorded_named_that_matches_the_tree_is_no_disagreement() {
        assert!(disagreements(&measured_named(51), &pins_named_at(51)).is_empty());
    }

    #[test]
    fn a_ratchet_moving_the_way_it_allows_is_no_disagreement() {
        // named may rise on its own: the recorded value is what has to keep up.
        let mut measured = measured_named(51);
        measured.proved = 606;
        measured.rules = 32;
        measured.unnamed = 200;
        assert!(disagreements(&measured, &pins_named_at(51)).is_empty());
    }

    /// The count is the union of the call sites and the three lists, read from the
    /// source: a name the kernel asserts is counted whether or not a list names it, a
    /// name a list gives a script is counted whether or not the kernel asserts it, and
    /// the functions' own definitions are not call sites.
    #[test]
    fn the_rule_count_is_read_from_the_call_sites_and_the_lists() {
        let dir = std::env::temp_dir().join("trust-rules-from-call-sites");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("crates/burhan/src")).expect("the scratch tree");
        std::fs::write(
            dir.join("crates/burhan/src/kernel.rs"),
            r#"
fn conclude(env: &Env, rule: &'static str, premises: &[&Thm]) -> Result<Thm, Error> { todo!() }
fn conclude_citation(env: &Env, rule: &'static str, concl: Prop) -> Result<Thm, Error> { todo!() }
pub fn a_new_rule(env: &Env, t: &Thm) -> Result<Thm, Error> {
    conclude(env, "a_new_rule", &[t])
}
pub fn cited(env: &Env, p: Prop) -> Result<Thm, Error> {
    conclude_citation(env, "a_citation", p)
}
pub const ARITHMETIC: &[&str] = &["sym", "add_congr"];
pub const LOGIC: &[&str] = &["a_new_rule", "refl"];
pub const NUMERAL: &[&str] = &["eval"];
"#,
        )
        .expect("the fixture source");
        let names = kernel_rules(&dir).expect("the fixture reads");
        assert!(names.iter().any(|n| n == "a_new_rule"), "a call site is counted: {names:?}");
        assert!(names.iter().any(|n| n == "a_citation"), "a citation is an assertion point too");
        assert!(!names.iter().any(|n| n == "sym"), "a list's name is not a source, and is not counted");
        assert!(!names.iter().any(|n| n == "eval"));
        assert!(!names.iter().any(|n| n == "conclude"), "the function's own definition is not a call site");
        assert_eq!(names.len(), 2, "the two sources and nothing twice: {names:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
