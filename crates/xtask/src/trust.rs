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
const KERNEL: &str = "crates/burhan/src/kernel.rs";
const LIMITS: &str = "gates/laws/limits.txt";
const RATCHET: &str = "gates/trust.tsv";

/// The class that says nobody examined a limits row. The word is the law's, not this
/// command's: `none: unrecorded` is what `cargo xtask laws` writes for a site no one
/// has read.
const UNRECORDED: &str = "none: unrecorded";

/// The three lists the kernel counts its rules by, in the order the file declares
/// them.
const RULE_LISTS: [&str; 3] = ["ARITHMETIC", "LOGIC", "NUMERAL"];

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
    println!("trust: kernel rules {} named", rules.values().sum::<usize>());
    println!("trust: named {named} limits rows with a reason written on them");
    println!("trust: unnamed {unrecorded} limits rows nobody examined");
    for (list, n) in &rules {
        println!("trust:   {list} {n}");
    }
    // The per-crate split. Every number this counts lives in burhan today, and a
    // crate with no entries and no rules says zero rather than being left out: a
    // crate that is missing from the table reads as one nobody measured.
    let mut per_crate: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for dir in crate_dirs(&root) {
        per_crate.insert(dir.clone(), (0, 0));
    }
    per_crate.insert("burhan".to_string(), (closed, rules.values().sum::<usize>()));
    for (krate, (v, a)) in &per_crate {
        println!("trust: crate {krate} proved {v} kernel rules {a}");
    }
    println!("trust: limits {limit_sites} sites, {named} named + {unrecorded} unnamed");

    if write {
        let previous = ratchet(&root).unwrap_or_default();
        if let Some(p) = previous.get("proved") {
            if closed < p.value {
                eprintln!(
                    "trust: proved fell from {} to {closed}; a closed entry that left the library is a proof the tree no longer has, and recording it would hide that",
                    p.value
                );
                return 1;
            }
        }
        if let Some(p) = previous.get("kernel_rules") {
            if rules.values().sum::<usize>() > p.value {
                eprintln!(
                    "trust: kernel rules rose from {} to {}; a rule the checker accepts without proving it is a decision, not a measurement, and the row's reason has to be rewritten by hand",
                    p.value,
                    rules.values().sum::<usize>()
                );
                return 1;
            }
        }
        if let Some(p) = previous.get("unnamed") {
            if unrecorded > p.value {
                eprintln!(
                    "trust: unnamed rose from {} to {unrecorded}; a limits row nobody examined is debt, and recording it would write the debt down as the baseline",
                    p.value
                );
                return 1;
            }
        }
        let reason = |name: &str, fallback: &str| -> String {
            previous
                .get(name)
                .map(|p| p.reason.clone())
                .unwrap_or_else(|| fallback.to_string())
        };
        let text = format!(
            "# The trust ratchet: four numbers, each with the reason written on its row.\n\
             #\n\
             # `proved` may only go up, `kernel_rules` and `unnamed` may only go down, and\n\
             # `named` is recorded and pinned nowhere: a row that stops being unnamed has\n\
             # improved, and one that gains a reason without leaving the register has moved\n\
             # nothing. Every row carries the sentence that says what it holds, because a\n\
             # number that moves without one is a number that moved silently.\n\
             #\n\
             # One number alone can be gamed - add trivial entries, drop a rule - so all four\n\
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
            rules.values().sum::<usize>(),
            reason("kernel_rules", "the rules the checker accepts without proving them"),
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
            rules.values().sum::<usize>()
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
    let pin_proved = pins["proved"].value;
    let pin_rules = pins["kernel_rules"].value;
    let pin_unnamed = pins["unnamed"].value;
    for name in ["proved", "kernel_rules", "named", "unnamed", "steps", "aux_vars"] {
        match pins.get(name) {
            Some(pin) => println!("trust: pin {name} {} - {}", pin.value, pin.reason),
            // A row that is not there yet is said to be missing rather than skipped:
            // `proved` and `kernel_rules` always have one, and the two totals were
            // added later, so a tree written before them has four rows and not six.
            None => println!("trust: pin {name} none - the file has no row for it yet"),
        }
    }
    let mut bad = 0;
    if closed < pin_proved {
        eprintln!(
            "trust: proved fell to {closed} from {pin_proved}: a closed entry that left the library is a proof the tree no longer has"
        );
        bad += 1;
    }
    if rules.values().sum::<usize>() > pin_rules {
        eprintln!(
            "trust: kernel rules rose to {} from {pin_rules}: a rule the checker accepts without proving it is a decision, not a measurement",
            rules.values().sum::<usize>()
        );
        bad += 1;
    }
    if unrecorded > pin_unnamed {
        eprintln!(
            "trust: unnamed rose to {unrecorded} from {pin_unnamed}: a limits row nobody examined is debt, and the ratchet does not take on more of it"
        );
        bad += 1;
    }
    if closed > pin_proved || rules.values().sum::<usize>() < pin_rules || unrecorded < pin_unnamed {
        println!(
            "trust: the tree is ahead of the pin; `cargo xtask trust --write` records {closed} proved, {} rules and {unrecorded} unnamed",
            rules.values().sum::<usize>()
        );
    }
    // The two totals the count cannot see: an entry can be replaced by a cheaper one
    // and `proved` does not move, so a tree whose proofs spend fewer steps than the pin
    // is a different tree and the pin has to be told which. Either direction is a
    // difference, not a direction: `--write` is the only way past it.
    if let Some(pin) = pins.get("steps") {
        if steps != pin.value as u64 {
            eprintln!(
                "trust: the library spends {steps} steps and the pin says {} - a difference of {}; \n         the pin is a measurement of another tree, and `cargo xtask trust --write` records this one",
                pin.value,
                steps as i64 - pin.value as i64
            );
            bad += 1;
        }
    }
    if let Some(pin) = pins.get("aux_vars") {
        if aux != pin.value as u64 {
            eprintln!(
                "trust: the library introduces {aux} aux vars and the pin says {} - a difference of {}; \n         the pin is a measurement of another tree, and `cargo xtask trust --write` records this one",
                pin.value,
                aux as i64 - pin.value as i64
            );
            bad += 1;
        }
    }
    if bad > 0 {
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
fn kernel_rules(root: &Path) -> Result<BTreeMap<String, usize>, String> {
    let text = std::fs::read_to_string(root.join(KERNEL))
        .map_err(|e| format!("{KERNEL} could not be read: {e}"))?;
    let mut out = BTreeMap::new();
    for list in RULE_LISTS {
        let marker = format!("pub const {list}: &[&str] = &[");
        let start = text
            .find(&marker)
            .ok_or_else(|| format!("{KERNEL} has no `{list}` list; a missing list is not zero rules"))?
            + marker.len();
        let rest = &text[start..];
        let end = rest
            .find(']')
            .ok_or_else(|| format!("{KERNEL}: the `{list}` list is not closed"))?;
        let names = rest[..end].matches('"').count() / 2;
        out.insert(list.to_string(), names);
    }
    Ok(out)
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
            if e.path().join("Cargo.toml").exists() {
                if let Some(name) = e.file_name().to_str() {
                    out.push(name.to_string());
                }
            }
        }
    }
    out.sort();
    out
}
