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

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const LIBRARY: &str = "crates/burhan/library.proofs";
const KERNEL: &str = "crates/burhan/src/kernel.rs";
const LIMITS: &str = "gates/laws/limits.txt";
const RATCHET: &str = "gates/trust.tsv";

/// The class that says nobody examined a limits row. The word is the law's, not this
/// command's: `none: unrecorded` is what `cargo xtask laws` writes for a site no one
/// has read.
const UNRECORDED: &str = "none: unrecorded";

/// The three lists the kernel counts its rules by, in the order the file declares
/// them.
/// The rules that are in the script's vocabulary and are not assertion points: each of
/// them is built out of `refl` and `subst_eq` and concludes nothing the kernel has to
/// take on faith. They are named here so that a `conclude` call site added for one of
/// them is subtracted rather than counted, and the reason each is on the list is the
/// sentence beside it - a name without one would be a name nobody said why it is free.
const DERIVED: [(&str, &str); 5] = [
    ("sym", "a = b from b = a, by refl at the left side and subst_eq"),
    ("trans", "a = c from a = b and b = c, by subst_eq above its premises"),
    ("add_congr", "a + c = b + d from two equations, by refl at a + c and two subst_eq"),
    ("succ_congr", "S a = S b from a = b, by refl at S a and subst_eq"),
    ("witness_intro", "the existential at a computed witness, handed to identity"),
];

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
    let (closed, entries, steps, aux) = match library_counts(&root) {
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
    println!("trust: steps {steps} over {entries} entries, aux_vars {aux}");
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
            "# The trust ratchet: six numbers, each with the reason written on its row.\n\
             #\n\
             # `proved` may only go up, and `kernel_rules` and `unnamed` may only go down.\n\
             # `named` is not a ratchet: it may rise, but the recorded value must equal the\n\
             # measured one - a direction is not a value. `steps` and `aux_vars` are the\n\
             # same, recorded and compared for equality. Every row carries the sentence that\n\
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
             aux_vars\t{aux}\t{}\n",
            reason("proved", "the library entries that state a claim and close it"),
            rules.len(),
            reason(
                "kernel_rules",
                "the assertion points: every `conclude` call site in `kernel.rs` plus `assume`, minus the rules built from `refl` and `subst_eq` (`sym`, `trans`, `add_congr`, `succ_congr`, `witness_intro`), counted from the source rather than from a list - the lists counted the script vocabulary, which is not the same set and did not move when a rule was added",
            ),
            reason("named", "limits rows that carry a reason of their own"),
            reason("unnamed", "limits rows nobody has examined"),
            reason("steps", "the steps the library's proofs spend, summed over its entries"),
            reason("aux_vars", "the witnesses the library's proofs introduce, summed over its entries"),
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
    for name in ["proved", "kernel_rules", "named", "unnamed", "steps", "aux_vars"] {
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
    println!("trust: all six numbers hold against {RATCHET}");
    0
}

/// The closed entries and the total, from the library file.
///
/// An entry with no `state:` line is refused rather than counted as open: a proof
/// whose state nobody wrote is a proof nobody has read.
fn library_counts(root: &Path) -> Result<(usize, usize, u64, u64), String> {
    let text = std::fs::read_to_string(root.join(LIBRARY))
        .map_err(|e| format!("{LIBRARY} could not be read: {e}"))?;
    let mut entries = 0;
    let mut closed = 0;
    let mut steps: u64 = 0;
    let mut aux: u64 = 0;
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
    Ok((closed, entries, steps, aux))
}

/// The rule names in the kernel's three lists, per list.
fn kernel_rules(root: &Path) -> Result<Vec<String>, String> {
    let text = std::fs::read_to_string(root.join(KERNEL))
        .map_err(|e| format!("{KERNEL} could not be read: {e}"))?;
    let mut names: BTreeSet<String> = BTreeSet::new();
    // Every call of `conclude` or `conclude_citation` is the kernel asserting a
    // conclusion it did not derive: that is what a rule the checker accepts without
    // proving is, and the call site is where it happens. The name is the first string
    // after the opening parenthesis, because the rule is the second parameter of both.
    for marker in ["conclude(", "conclude_citation("] {
        let mut from = 0usize;
        while let Some(at) = text[from..].find(marker) {
            let open = from + at;
            from = open + marker.len();
            // The two functions' own definitions are not call sites.
            let line_start = text[..open].rfind('\n').map(|i| i + 1).unwrap_or(0);
            if text[line_start..open].trim_end().ends_with("fn") {
                continue;
            }
            let Some(q) = text[from..].find('"') else { continue };
            let lit = from + q + 1;
            let Some(end) = text[lit..].find('"') else { continue };
            let name = &text[lit..lit + end];
            if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                names.insert(name.to_string());
            }
        }
    }
    // `assume` builds its own theorem instead of calling `conclude`, and it is the one
    // rule that does: a hypothesis is not a conclusion the checker derived either.
    if text.contains("rules.insert(\"assume\"") {
        names.insert("assume".to_string());
    }
    for (derived, _) in DERIVED {
        names.remove(derived);
    }
    if names.is_empty() {
        return Err(format!(
            "{KERNEL} has no `conclude` call site, and a kernel with no assertion point is not a kernel with no rules"
        ));
    }
    Ok(names.into_iter().collect())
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
}

/// Every way the recorded file disagrees with the tree, one line each.
///
/// Three of the numbers are ratchets: `proved` may only go up, `kernel_rules` and
/// `unnamed` only down, and a move in the direction a ratchet allows is not a
/// complaint. The other three are not ratchets. `named`, `steps` and `aux_vars` may
/// move either way, but the recorded value has to equal the measured one, because the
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
    // The three totals. Either direction is a difference, not a direction: `--write`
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
            "proved" | "kernel_rules" | "named" | "unnamed" | "steps" | "aux_vars" => {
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
        ] {
            out.insert(name.to_string(), Pin { value: n, reason: format!("{name} test row") });
        }
        out
    }

    fn measured_named(value: usize) -> Measured {
        Measured { proved: 605, rules: 33, named: value, unnamed: 212, steps: 37212, aux: 2907 }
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

    /// The count is read from the call sites, and the list of derived rules is the only
    /// thing subtracted. A rule added to the kernel shows up before the pin can go
    /// stale, and a rule that proves itself stays out without the count needing a list
    /// of the vocabulary.
    #[test]
    fn the_rule_count_is_read_from_the_call_sites() {
        let dir = std::env::temp_dir().join("trust-rules-from-call-sites");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("crates/burhan/src")).expect("the scratch tree");
        std::fs::write(
            dir.join(KERNEL),
            r#"
fn conclude(env: &Env, rule: &'static str, premises: &[&Thm]) -> Result<Thm, Error> { todo!() }
fn conclude_citation(env: &Env, rule: &'static str, concl: Prop) -> Result<Thm, Error> { todo!() }
pub fn a_new_rule(env: &Env, t: &Thm) -> Result<Thm, Error> {
    conclude(env, "a_new_rule", &[t])
}
pub fn cited(env: &Env, p: Prop) -> Result<Thm, Error> {
    conclude_citation(env, "a_citation", p)
}
pub fn sym(env: &Env, t: &Thm) -> Result<Thm, Error> {
    subst_eq(env, t, &refl(env, &Term::lit(0))?, Side::Left, false)
}
pub fn assume(env: &Env, p: &Prop) -> Result<Thm, Error> {
    let mut rules = BTreeMap::new();
    rules.insert("assume", 1usize);
    todo!()
}
"#,
        )
        .expect("the fixture source");
        let names = kernel_rules(&dir).expect("the fixture reads");
        assert!(names.iter().any(|n| n == "a_new_rule"), "a new call site is counted: {names:?}");
        assert!(names.iter().any(|n| n == "a_citation"), "a citation is an assertion point too");
        assert!(names.iter().any(|n| n == "assume"), "`assume` builds its own theorem and is counted");
        assert!(!names.iter().any(|n| n == "sym"), "a rule that proves itself is not counted");
        assert!(!names.iter().any(|n| n == "conclude"), "the function's own definition is not a call site");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
