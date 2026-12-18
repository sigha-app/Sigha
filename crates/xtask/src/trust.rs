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
//! The third line is information and not part of either number: `gates/laws/limits.txt`
//! is a register of the tree's Rust-level limit sites, one row each with the class
//! that says why it is safe. It is not a count of assumptions - 583 of its rows are
//! classed `none: unrecorded`, which is a fact about the Rust code and not about the
//! proof - so it is printed for a reader and pinned nowhere. A check that cannot find
//! a number it needs refuses to run rather than printing a zero: a zero is a claim.

use std::collections::BTreeMap;
use std::path::Path;

const LIBRARY: &str = "crates/burhan/library.proofs";
const KERNEL: &str = "crates/burhan/src/kernel.rs";
const LIMITS: &str = "gates/laws/limits.txt";
const RATCHET: &str = "gates/trust.tsv";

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
    let (closed, entries) = match library_counts(&root) {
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

    println!("trust: verified {closed} library entries closed, of {entries}");
    println!("trust: assumptions {} kernel rules", rules.values().sum::<usize>());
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
        println!("trust: crate {krate} verified {v} assumptions {a}");
    }
    println!(
        "trust: limits {limit_sites} sites, {unrecorded} unrecorded - information, not part of either number"
    );

    if write {
        let previous = ratchet(&root).unwrap_or_default();
        if let Some((pv, pa)) = previous.get(RATCHET).copied() {
            if closed < pv {
                eprintln!(
                    "trust: verified fell from {pv} to {closed}; a closed entry that left the library is a proof the tree no longer has, and recording it would hide that"
                );
                return 1;
            }
            if rules.values().sum::<usize>() > pa {
                eprintln!(
                    "trust: assumptions rose from {pa} to {}; a rule the checker accepts without proving it is a decision, not a measurement",
                    rules.values().sum::<usize>()
                );
                return 1;
            }
        }
        let text = format!(
            "# The trust ratchet: two numbers, and both directions.\n\
             #\n\
             # `verified` is the library entries whose `state:` is `closed`, and it may only\n\
             # go up: an entry that left the library is a proof the tree no longer has.\n\
             # `assumptions` is the kernel's rules, and it may only go down: a rule the\n\
             # checker accepts without proving it is a decision and not a measurement.\n\
             #\n\
             # One number alone can be gamed - add trivial entries, drop a rule - so the pair\n\
             # is pinned and `cargo xtask trust` refuses a move in either wrong direction.\n\
             # Written by `cargo xtask trust --write`.\n\
             verified\t{closed}\n\
             assumptions\t{}\n",
            rules.values().sum::<usize>()
        );
        if let Err(e) = std::fs::write(root.join(RATCHET), text) {
            eprintln!("trust: {RATCHET} could not be written: {e}");
            return 1;
        }
        println!("trust: {RATCHET} recorded {closed} verified and {} assumptions", rules.values().sum::<usize>());
        return 0;
    }

    let pins = match ratchet(&root) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("trust: {e}");
            return 1;
        }
    };
    let Some(&(pin_verified, pin_assumptions)) = pins.get(RATCHET) else {
        eprintln!(
            "trust: {RATCHET} has no verified/assumptions pair; the ratchet needs both or it pins nothing"
        );
        return 1;
    };
    let mut bad = 0;
    if closed < pin_verified {
        eprintln!(
            "trust: verified fell to {closed} from {pin_verified}: a closed entry that left the library is a proof the tree no longer has"
        );
        bad += 1;
    }
    if rules.values().sum::<usize>() > pin_assumptions {
        eprintln!(
            "trust: assumptions rose to {} from {pin_assumptions}: a rule the checker accepts without proving it is a decision, not a measurement",
            rules.values().sum::<usize>()
        );
        bad += 1;
    }
    if closed > pin_verified || rules.values().sum::<usize>() < pin_assumptions {
        println!(
            "trust: the tree is ahead of the pin; `cargo xtask trust --write` records {closed} and {}",
            rules.values().sum::<usize>()
        );
    }
    if bad > 0 {
        return 1;
    }
    println!("trust: both numbers hold against {RATCHET}");
    0
}

/// The closed entries and the total, from the library file.
///
/// An entry with no `state:` line is refused rather than counted as open: a proof
/// whose state nobody wrote is a proof nobody has read.
fn library_counts(root: &Path) -> Result<(usize, usize), String> {
    let text = std::fs::read_to_string(root.join(LIBRARY))
        .map_err(|e| format!("{LIBRARY} could not be read: {e}"))?;
    let mut entries = 0;
    let mut closed = 0;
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
    Ok((closed, entries))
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
        if class.starts_with("none:") {
            unrecorded += 1;
        }
    }
    if sites == 0 {
        return Err(format!("{LIMITS} has no rows; a zero here is a claim"));
    }
    Ok((sites, unrecorded))
}

/// The pin, read as `name<TAB>number` rows.
fn ratchet(root: &Path) -> Result<BTreeMap<String, (usize, usize)>, String> {
    let path = root.join(RATCHET);
    if !path.exists() {
        return Err(format!(
            "{RATCHET} is not in the tree; the ratchet pins both numbers or neither"
        ));
    }
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{RATCHET} could not be read: {e}"))?;
    let mut verified = None;
    let mut assumptions = None;
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let mut parts = line.split('\t');
        let name = parts.next().unwrap_or("").trim();
        let value: usize = parts
            .next()
            .unwrap_or("")
            .trim()
            .parse()
            .map_err(|_| format!("{RATCHET}: `{name}` has no number"))?;
        match name {
            "verified" => verified = Some(value),
            "assumptions" => assumptions = Some(value),
            other => return Err(format!("{RATCHET}: `{other}` is not a row this pins")),
        }
    }
    match (verified, assumptions) {
        (Some(v), Some(a)) => Ok(BTreeMap::from([(RATCHET.to_string(), (v, a))])),
        _ => Err(format!("{RATCHET} needs both `verified` and `assumptions`")),
    }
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
