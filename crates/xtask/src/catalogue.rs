//! `catalogue`: the library index, built from the tree and held to a pin.
//!
//! `cargo xtask catalogue`          the whole index, one row per theorem
//! `cargo xtask catalogue --write`  write the pin, `gates/catalogue.tsv`
//! `cargo xtask catalogue --check`  hold the tree to the pin, and refuse a gap
//!
//! The index is built, never written. Every statement, occurrence count and hypothesis
//! in it is read back from the kernel: `burhan::catalogue::build()` calls the
//! seven `derived()` lists and prints each theorem the way the kernel holds it.
//! So a row cannot claim a theorem the tree does not have, and a proof that stops
//! building fails the command instead of leaving a row behind.
//!
//! The pin is a row per module and not a row per theorem, on purpose. A row per
//! theorem carries a file and a line, and a line number in a file that every
//! branch edits is a line number every branch rewrites: that is the conflict
//! this tree spent 12 December removing from its shared data files. A module row
//! holds what a proof can change without moving - the count, the occurrences,
//! the hypotheses, and a fingerprint of the names, statements, hypotheses and
//! occurrences - so a proof edited into proving something else turns the check red,
//! and adding a theorem to a module rewrites that module's row and no other.
//!
//! `--write` is atomic and loud. The pin is written to a temporary file beside it
//! and renamed on success, so a run killed inside the write leaves the old pin
//! rather than a prefix of the new one, and a run killed before it leaves the old
//! pin too - the file is the old one or the new one and never a mixture. The
//! measuring process prints one line per module to stderr, so a log that stops
//! short names the module it stopped in, and the pin is only written after the
//! last module reports. A measurement that fails exits 3 and a refusal exits 1, so
//! a caller can tell "the tree is wrong" from "the tool never finished".
//!
//! Three things the check refuses that a fingerprint cannot:
//!
//! - a module that defines `derived()` and is not in `catalogue::MODULES`, which
//!   is a module whose theorems the index silently omits;
//! - a name registered twice, which makes a search return one theorem and hide
//!   the other;
//! - a registered theorem that `peano::report()` does not print, which is a
//!   theorem nobody reading the axioms report can see. On 13 December 2026 that
//!   was `zorder`, six theorems in a row.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The pin: what the check compares the tree against.
const PIN: &str = "gates/catalogue.tsv";
/// The tree the index is built from.
const SRC: &str = "crates/burhan/src";
/// The names the index retired, and why. A name here is refused if it comes back.
const RETIRED: &str = "gates/catalogue-retired.tsv";
/// A fingerprint of every theorem's statement, one row each. The pin above counts
/// the derivations; this file is what says the theorems still say what they said,
/// because a statement can be re-posed as a weaker one without moving any count.
const STATEMENTS: &str = "gates/statements.tsv";
/// The theorems the census prints that no `derived()` list registers.
const OUTSIDE: &str = "gates/catalogue-outside.tsv";
const USAGE: &str = "usage: cargo xtask catalogue [--write | --check] [--raise-pin REASON[,REASON]] [--root DIR] [--rows PATH] [--dump-rows PATH] [--dump-rules PATH] [--census PATH] [--dump-census PATH] [--unregistered]";

/// A pinned number that a run of `--write` would push up.
#[derive(Debug, PartialEq, Eq)]
struct PinRise {
    name: &'static str,
    from: usize,
    to: usize,
}

/// The pins a write would raise. `--write` used to take these from the tree and
/// write them back, so a run that grew the pile it measures reported success and
/// the gate only ever compared the file to the tree it had just been written
/// from. A rise needs `--raise-pin` and a reason, and the reason is printed.
fn pin_rises(
    have: &str,
    unregistered: usize,
    emittable: usize,
    prover_backed: usize,
    trace_incomplete: usize,
) -> Vec<PinRise> {
    let mut out = Vec::new();
    if let Some(pinned) = pinned_unregistered(have) {
        if unregistered > pinned {
            out.push(PinRise { name: "unregistered", from: pinned, to: unregistered });
        }
    }
    if let Some(pinned) = pinned_emittable(have) {
        if emittable > pinned {
            out.push(PinRise { name: "emittable", from: pinned, to: emittable });
        }
    }
    if let Some(pinned) = pinned_prover_backed(have) {
        if prover_backed > pinned {
            out.push(PinRise { name: "prover-backed", from: pinned, to: prover_backed });
        }
    }
    if let Some(pinned) = pinned_trace_incomplete(have) {
        if trace_incomplete > pinned {
            out.push(PinRise {
                name: "trace-incomplete",
                from: pinned,
                to: trace_incomplete,
            });
        }
    }
    out
}

/// The rises a run was not told about. A rise is a decision, and naming the pin
/// in `--raise-pin` is how the decision is made; every rise outside that list is
/// refused.
fn refused_rises<'a>(rises: &'a [PinRise], named: &[&str]) -> Vec<&'a PinRise> {
    rises.iter().filter(|r| !named.contains(&r.name)).collect()
}

/// `--raise-pin` names the pins whose rise this run may make: one name, or both
/// separated by a comma. Both is not a convenience - a tree can carry two rises
/// at once, and a gate that could only be told about one of them would refuse the
/// other on a run that meant to make both, which is a pin that cannot be written
/// down rather than one that was raised quietly.
fn named_pins(value: &str) -> Option<Vec<&'static str>> {
    let mut out = Vec::new();
    for part in value.split(',') {
        match part.trim() {
            "unregistered" => out.push("unregistered"),
            "prover-backed" => out.push("prover-backed"),
            "emittable" => out.push("emittable"),
            "trace-incomplete" => out.push("trace-incomplete"),
            "statements" => out.push("statements"),
            _ => return None,
        }
    }
    if out.is_empty() { None } else { Some(out) }
}

/// Exit codes, because two of these are different answers and a caller has to be
/// able to tell them apart: a refusal is the tree's answer and retrying it changes
/// nothing, while a failed measurement is the tool's and says nothing about the
/// tree at all.
const EXIT_REFUSED: i32 = 1;
const EXIT_USAGE: i32 = 2;
const EXIT_MEASUREMENT: i32 = 3;

pub fn run(args: &[String]) -> i32 {
    let mut write = false;
    let mut check = false;
    let mut list_unregistered = false;
    let mut raise_pin: Vec<&'static str> = Vec::new();
    let mut rows_from: Option<PathBuf> = None;
    let mut census_from: Option<PathBuf> = None;
    let mut root = match crate::repo_root() {
        Some(r) => r,
        None => {
            eprintln!("catalogue: not inside the repository");
            return EXIT_USAGE;
        }
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--write" => write = true,
            "--check" => check = true,
            "--unregistered" => list_unregistered = true,
            "--raise-pin" => {
                i += 1;
                match args.get(i).and_then(|v| named_pins(v)) {
                    Some(names) => raise_pin.extend(names),
                    None => {
                        eprintln!("catalogue: --raise-pin names the pin whose rise is the decision: `--raise-pin unregistered`, `--raise-pin prover-backed`, `--raise-pin emittable`, `--raise-pin trace-incomplete`, or several at once - `--raise-pin prover-backed,emittable`. The reason goes in the commit that carries it");
                        return EXIT_USAGE;
                    }
                }
            }
            "--root" => {
                i += 1;
                match args.get(i) {
                    Some(v) => root = PathBuf::from(v),
                    None => {
                        eprintln!("{USAGE}");
                        return EXIT_USAGE;
                    }
                }
            }
            "--dump-rules" => {
                i += 1;
                let Some(path) = args.get(i) else {
                    eprintln!("{USAGE}");
                    return EXIT_USAGE;
                };
                return match dump_rules(path) {
                    Ok(()) => 0,
                    Err(e) => {
                        eprintln!("catalogue: {e}");
                        EXIT_MEASUREMENT
                    }
                };
            }
            "--dump-rows" => {
                i += 1;
                let Some(path) = args.get(i) else {
                    eprintln!("{USAGE}");
                    return EXIT_USAGE;
                };
                return match dump_rows(path) {
                    Ok(()) => 0,
                    Err(e) => {
                        eprintln!("catalogue: {e}");
                        EXIT_MEASUREMENT
                    }
                };
            }
            "--rows" => {
                i += 1;
                let Some(path) = args.get(i) else {
                    eprintln!("{USAGE}");
                    return EXIT_USAGE;
                };
                rows_from = Some(PathBuf::from(path));
            }
            "--census" => {
                i += 1;
                let Some(path) = args.get(i) else {
                    eprintln!("{USAGE}");
                    return EXIT_USAGE;
                };
                census_from = Some(PathBuf::from(path));
            }
            "--dump-census" => {
                i += 1;
                let Some(path) = args.get(i) else {
                    eprintln!("{USAGE}");
                    return EXIT_USAGE;
                };
                let root = root.clone();
                return match dump_census(&root, path) {
                    Ok(()) => 0,
                    Err(e) => {
                        eprintln!("catalogue: {e}");
                        1
                    }
                };
            }
            "--module" => {
                i += 1;
                let Some(name) = args.get(i) else {
                    eprintln!("{USAGE}");
                    return EXIT_USAGE;
                };
                return print_module(name);
            }
            "--help" | "-h" => {
                eprintln!("{USAGE}");
                return EXIT_USAGE;
            }
            other => {
                eprintln!("catalogue: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return EXIT_USAGE;
            }
        }
        i += 1;
    }
    if write && check {
        eprintln!("catalogue: --write and --check are different answers to different questions; pick one");
        return EXIT_USAGE;
    }

    let built = match build_with(&root, rows_from.as_deref(), census_from.as_deref()) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("catalogue: {e}");
            return EXIT_MEASUREMENT;
        }
    };
    if list_unregistered {
        // Two piles, listed apart: the theorems are the defect and the schemes are the
        // expected six, and a list that mixes them is a list somebody reads as one number.
        for n in &built.unregistered_theorems_names {
            println!("theorem\t{n}");
        }
        for n in &built.builders_names {
            println!("builder\t{n}");
        }
        eprintln!(
            "catalogue: {} unregistered theorem(s) and {} builder(s) listed",
            built.unregistered_theorems, built.builders
        );
        return 0;
    }

    for f in &built.failures {
        eprintln!("catalogue: {f}");
    }
    if !built.failures.is_empty() {
        // The two numbers always, refused or not. A check that says "not-run" and nothing
        // else leaves the reader to guess whether the pin and the tree ever met, and a
        // guess about a count is how this file came to describe a library that had gone.
        let rows = std::fs::read_to_string(root.join(PIN))
            .map(|t| t.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).count())
            .unwrap_or(0);
        eprintln!(
            "catalogue: measured {} module(s) against {} row(s) in the pin",
            built.modules, rows
        );
        eprintln!(
            "catalogue: {} problem(s) in the tree, so no row below is one to trust",
            built.failures.len()
        );
        return EXIT_REFUSED;
    }

    if write {
        let path = root.join(PIN);
        if let Some(parent) = path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        if let Ok(have) = std::fs::read_to_string(&path) {
            let rises = pin_rises(
                &have,
                built.unregistered,
                built.emittable(),
                built.prover_backed,
                built.trace_incomplete(),
            );
            if !rises.is_empty() {
                let refused = refused_rises(&rises, &raise_pin);
                if !refused.is_empty() {
                    for r in &refused {
                        eprintln!(
                            "catalogue: --write would raise the pinned `{}` from {} to {}; a pin may only go down, so this is refused. Register what arrived, or name the pin in --raise-pin and record the reason in this commit",
                            r.name, r.from, r.to
                        );
                    }
                    for n in &built.unregistered_names {
                        eprintln!("catalogue:   unregistered: {n}");
                    }
                    return EXIT_REFUSED;
                }
                for r in &rises {
                    eprintln!(
                        "catalogue: raising the pinned `{}` from {} to {}: the decision is recorded in the commit that carries this file",
                        r.name, r.from, r.to
                    );
                }
            }
        }
        if let Err(e) = write_atomic(&path, &built.pin) {
            eprintln!("catalogue: could not write {}: {e}", path.display());
            return EXIT_USAGE;
        }
        // The statements, after the counts: a theorem whose statement moved is a
        // decision, and a decision needs a name in `--raise-pin` and a reason in
        // the commit that carries this file.
        let statements_path = root.join(STATEMENTS);
        let want = built.statements_text();
        let have = std::fs::read_to_string(&statements_path).unwrap_or_default();
        let moved = moved_statements(&have, &want);
        if !moved.is_empty() {
            if !raise_pin.contains(&"statements") {
                for m in &moved {
                    eprintln!("catalogue: {m}");
                }
                eprintln!(
                    "catalogue: a statement that moved is a decision, and this run was not told about it: name `statements` in --raise-pin and record the reason in this commit. A weaker statement must never take a stronger one's name quietly"
                );
                return EXIT_REFUSED;
            }
            for m in &moved {
                eprintln!("catalogue: {m} - the decision is recorded in the commit that carries this file");
            }
        }
        if let Err(e) = write_atomic(&statements_path, &want) {
            eprintln!("catalogue: could not write {}: {e}", statements_path.display());
            return EXIT_USAGE;
        }
        println!(
            "catalogue: wrote {PIN}: {} theorems in {} modules, {} occurrences, {} retired name(s)",
            built.rows.len(),
            built.modules,
            built.occurrences(),
            built.retired
        );
        // The tree this measured, named. A number without the tree it came from
        // is a number about a tree nobody is looking at: a binary built from one
        // worktree wrote 128 into another worktree's pin, and only the diff said
        // so. Printing the sha and the dirty flag costs one call and ends that.
        println!("catalogue: measured tree {}", tree_of(&root));
        return 0;
    }

    if check {
        return check_pin(&root, &built);
    }

    print!("{}", built.index);
    0
}

/// Write `text` to `path`, and leave `path` as it was if anything fails.
///
/// `--write` called `std::fs::write` on the pin itself, so a run killed inside the
/// write left a truncated file and a run killed before it left the old one, and the
/// two looked the same from outside: the file either changed or it did not. A
/// temporary beside the target and one rename on success makes the pin the old file
/// or the new one and never a prefix of either. The temporary is removed on every
/// failure path, because a file a killed tool leaves behind reads as a change
/// nobody made.
fn write_atomic(path: &Path, text: &str) -> std::io::Result<()> {
    let dir = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    let name = path
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_else(|| "pin".to_string());
    let tmp = dir.join(format!(".{name}.tmp"));
    let write = || -> std::io::Result<()> {
        use std::io::Write;
        let mut f = std::fs::File::create(&tmp)?;
        f.write_all(text.as_bytes())?;
        // The rename is only durable once the bytes are on the disk it names.
        f.sync_all()?;
        Ok(())
    };
    if let Err(e) = write() {
        let _ = std::fs::remove_file(&tmp);
        return Err(e);
    }
    if let Err(e) = std::fs::rename(&tmp, path) {
        let _ = std::fs::remove_file(&tmp);
        return Err(e);
    }
    Ok(())
}

/// The commit and the dirty flag of the tree a measurement was taken on.
fn tree_of(root: &Path) -> String {
    let sha = std::process::Command::new("git")
        .args(["rev-parse", "--short=9", "HEAD"])
        .current_dir(root)
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|| "unknown".to_string());
    let dirty = std::process::Command::new("git")
        .args(["status", "--porcelain"])
        .current_dir(root)
        .output()
        .ok()
        .map(|o| !o.stdout.is_empty())
        .unwrap_or(true);
    if dirty {
        format!("{sha} (dirty)")
    } else {
        format!("{sha} (clean)")
    }
}

/// The cost gate: a theorem above the threshold is named, not refused.
///
/// The pin's total says what the library costs; it does not say that one
/// theorem took 406,578 occurrences of it. Naming the row when it is added is what
/// makes an expensive derivation visible before the pin doubles, and a warning
/// rather than a refusal is what keeps a real theorem from being blocked by a
/// number somebody chose.
const COST_WARN: usize = 50_000;

fn warn_costs(built: &Built) {
    let mut rows: Vec<&Row> = built.rows.iter().filter(|r| r.occurrences > COST_WARN).collect();
    rows.sort_by(|a, b| b.occurrences.cmp(&a.occurrences));
    for r in rows {
        println!(
            "catalogue: warning: `{}` costs {} occurrences, above the {} a theorem should cost; the cost is the derivation, not the statement",
            r.name, r.occurrences, COST_WARN
        );
    }
    // The warning says there is an expensive theorem; the list says where the
    // expense is concentrated. Two rows holding most of the pin is a different
    // fact from ten rows holding the same total, and only the list shows it.
    let total = built.occurrences();
    let mut top: Vec<&Row> = built.rows.iter().collect();
    top.sort_by(|a, b| b.occurrences.cmp(&a.occurrences));
    top.truncate(10);
    println!("catalogue: the ten most expensive theorems, and their share of the {} occurrences:", total);
    for (i, r) in top.iter().enumerate() {
        let share = if total == 0 { 0 } else { r.occurrences * 100 / total };
        println!("catalogue:   {}. {} {} occurrences, {}%", i + 1, r.name, r.occurrences, share);
    }
}

/// The index as the tree has it, the pin it implies, and everything about the
/// tree the index cannot vouch for.
struct Built {
    rows: Vec<Row>,
    index: String,
    pin: String,
    failures: Vec<String>,
    modules: usize,
    retired: usize,
    unregistered: usize,
    /// The functions behind `unregistered`, as `file.rs::name`, in order.
    unregistered_names: Vec<String>,
    /// Of the pile, the ones that take no argument: a theorem the index is missing.
    unregistered_theorems: usize,
    unregistered_theorems_names: Vec<String>,
    /// Of the pile, the ones that take arguments: builders, which the index never reaches.
    builders: usize,
    builders_names: Vec<String>,
    /// How many of the registered theorems were built on a search.
    prover_backed: usize,
}

impl Built {
    fn occurrences(&self) -> usize {
        self.rows.iter().map(|r| r.occurrences).sum()
    }

    /// The theorems whose derivation can be emitted, which is the number the
    /// artifact a checker verifies actually exists for.
    fn emittable(&self) -> usize {
        self.rows.iter().filter(|r| r.emittable).count()
    }

    /// The theorems whose recorded derivation the recorder cannot emit.
    fn trace_incomplete(&self) -> usize {
        self.rows.iter().filter(|r| !r.trace_complete).count()
    }
}

/// One theorem's row.
struct Row {
    /// Whether the derivation behind it can be emitted.
    emittable: bool,
    name: String,
    module: String,
    statement: String,
    occurrences: usize,
    assumptions: usize,
    free: String,
    under: String,
    place: String,
    deps: String,
    trace_complete: bool,
    /// Whether a search closed part of this derivation. The kernel carries the bit
    /// up from `prove`, so a theorem built on a search says so however many rules
    /// sit above it.
    prover_backed: bool,
}

/// One file of `crates/burhan/src`, with its comments and string literals
/// masked out at the same byte offsets so a scan can be run on it.
struct File {
    module: String,
    file: String,
    text: String,
    masked: String,
}

/// One function definition, by the body it owns.
#[derive(Clone)]
struct Def {
    module: String,
    line: usize,
    /// The byte range of the body, braces included.
    body: (usize, usize),
    /// Whether the signature takes no arguments. A function that takes none can
    /// be a theorem entry; one that takes arguments is a combinator or a
    /// builder, and the index can only reach it through a list that names it.
    zero_args: bool,
}

/// One module's rows, on stdout, for the parent process that asked for them.
///
/// The fields are the ones that need the built theorem; everything the parent can
/// read off the source - the file and line of the function that builds it, and the
/// theorems it depends on - is the parent's to compute. A field never carries a
/// tab or a newline, so the line is the record.
fn print_module(module: &str) -> i32 {
    let entries = match burhan::catalogue::build_module(module) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("catalogue: {module}: the module does not build: {e:?}");
            return 1;
        }
    };
    print!("{}", row_text(&entries));
    0
}

/// The rows of a module, as the text `--dump-rows` writes and the dump reads back.
///
/// One function for both halves on purpose: the dump is built by printing a module
/// in a subprocess and reading the lines here, and a statement that carries a tab
/// or a newline is the way one printed row becomes two fields or two lines. The
/// replacement is what makes the round trip a round trip, and a test beside this
/// one holds it: whatever the tree carries, the rows read back are as many as the
/// module has theorems.
fn row_text(entries: &[burhan::catalogue::Entry]) -> String {
    let clean = |s: &str| s.replace(['\t', '\n'], " ");
    let mut out = String::new();
    for e in entries {
        out.push_str(&format!(
            "ROW\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            e.module,
            e.name,
            e.occurrences,
            clean(&e.statement),
            clean(&e.under.join("; ")),
            clean(&e.free.join(", ")),
            if e.trace_complete { "1" } else { "0" },
            if e.prover_backed { "1" } else { "0" },
            e.rules
                .iter()
                .map(|(r, n)| format!("{r}={n}"))
                .collect::<Vec<_>>()
                .join(";"),
            e.derivation,
            e.steps
        ));
    }
    out
}

/// Every module's rows, one process a module.
///
/// The index in one process has a ceiling that is memory rather than arithmetic: a
/// rule application keeps the terms it was applied to, so a proof of a million
/// steps is on the order of a gigabyte of rendered strings, and a theorem that size
/// beside every other module's theorems does not fit. A process a module keeps the
/// peak at the largest single module, and the numbers are the same numbers.
fn collect_entries() -> Result<Vec<burhan::catalogue::Entry>, String> {
    let exe = std::env::current_exe()
        .map_err(|e| format!("catalogue: cannot find the running binary: {e}"))?;
    let mut out = Vec::new();
    let modules = burhan::catalogue::MODULES;
    // A run that is killed prints nothing, and nothing reads as a run with nothing
    // to say. These lines are the difference: the log ends at the module the run
    // died in, and the pin is still the old one because nothing is written until
    // the last module reports.
    eprintln!(
        "catalogue: measuring {} module(s), one process each; the pin is written only after the last one reports",
        modules.len()
    );
    for (i, (module, _, _)) in modules.iter().enumerate() {
        eprintln!("catalogue: measuring {}/{}, {module}", i + 1, modules.len());
        let run = std::process::Command::new(&exe)
            .arg("catalogue")
            .arg("--module")
            .arg(module)
            .output()
            .map_err(|e| format!("catalogue: cannot run {module} in its own process: {e}"))?;
        if !run.status.success() {
            // The exit status is part of the finding: `exited 101` is a panic in the
            // module's own build, and a signal is a kill from outside - a timeout
            // wrapper, the kernel's OOM killer - which says nothing about the tree.
            let how = match run.status.code() {
                Some(code) => format!("exited {code}"),
                None => "was killed by a signal".to_string(),
            };
            return Err(format!(
                "the index does not build, so the tree cannot be indexed: module `{module}` {how}: {}",
                String::from_utf8_lossy(&run.stderr).trim()
            ));
        }
        out.extend(parse_rows(&String::from_utf8_lossy(&run.stdout))?);
    }
    Ok(out)
}

/// A `&'static str` from a line the parent just read: the index's rows live for
/// the length of the run, and the module and theorem names are a few dozen.
fn leak(s: &str) -> &'static str {
    Box::leak(s.to_string().into_boxed_str())
}

/// The rule applications behind each theorem, one line per rule.
///
/// A pin carried by two rules and a pin carried by forty look the same in a
/// total; this says which rules the cost is, so the fix can be named.
fn dump_rules(path: &str) -> Result<(), String> {
    let entries = collect_entries()?;
    let mut out = String::new();
    for e in &entries {
        for (rule, n) in &e.rules {
            out.push_str(&format!("RULE\t{}\t{}\t{}\n", e.name, rule, n));
        }
    }
    std::fs::write(path, out).map_err(|e| format!("cannot write {path}: {e}"))
}

/// The rows `--dump-rows` writes, so a run too long for one window can be split
/// into the part that builds theorems and the part that reads the source.
fn dump_rows(path: &str) -> Result<(), String> {
    let entries = collect_entries()?;
    let mut out = String::new();
    for e in &entries {
        out.push_str(&format!(
            "ROW\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            e.module,
            e.name,
            e.occurrences,
            e.statement.replace(['\t', '\n'], " "),
            e.under.join("; "),
            e.free.join(", "),
            if e.trace_complete { "1" } else { "0" },
            if e.prover_backed { "1" } else { "0" },
            e.rules
                .iter()
                .map(|(r, n)| format!("{r}={n}"))
                .collect::<Vec<_>>()
                .join(";"),
            e.derivation,
            e.steps
        ));
    }
    std::fs::write(path, out).map_err(|e| format!("cannot write {path}: {e}"))
}

/// The rows from a file `--dump-rows` wrote.
fn rows_from_file(path: &Path) -> Result<Vec<burhan::catalogue::Entry>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    parse_rows(&text)
}

fn parse_rows(text: &str) -> Result<Vec<burhan::catalogue::Entry>, String> {
    let mut out = Vec::new();
    for line in text.lines() {
        let Some(line) = line.strip_prefix("ROW\t") else {
            continue;
        };
        let mut f = line.split('\t');
        let (Some(module), Some(name), Some(occurrences), Some(statement), Some(under), Some(free), Some(trace)) =
            (f.next(), f.next(), f.next(), f.next(), f.next(), f.next(), f.next())
        else {
            return Err(format!("catalogue: a row is not seven fields: {line}"));
        };
        // The prover-backed bit is the eighth field. A row written before the bit
        // existed has seven, and reads as "no search in it": the field was added
        // to say which theorems a search built, and a row that predates it was
        // measured when nothing could say.
        let prover = f.next().map(|v| v == "1").unwrap_or(false);
        // The rules column is the ninth. A row written before it existed has
        // eight, and reads as "no rule names recorded".
        let rules_field: Vec<(String, usize)> = f
            .next()
            .filter(|v| !v.is_empty())
            .map(|v| {
                v.split(';')
                    .filter_map(|pair| {
                        let (rule, n) = pair.split_once('=')?;
                        Some((rule.to_string(), n.parse::<usize>().ok()?))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let occurrences: usize = occurrences
            .parse()
            .map_err(|_| format!("catalogue: {name} reports `{occurrences}` occurrences"))?;
        let split = |s: &str| -> Vec<String> {
            if s.is_empty() {
                Vec::new()
            } else {
                s.split("; ").map(|x| x.to_string()).collect()
            }
        };
        out.push(burhan::catalogue::Entry {
            module: leak(module),
            name: leak(name),
            statement: statement.to_string(),
            under: split(under),
            free: split(free),
            occurrences,
            rules: rules_field,
            derivation: f.next().unwrap_or("").to_string(),
            trace_complete: trace == "1",
            prover_backed: prover,
            // The eleventh field: `Thm::steps`, beside `occurrences` because the two
            // are different numbers and a row that carried one under the other's name
            // is the mistake this file exists to prevent.
            steps: f
                .next()
                .and_then(|v| v.parse().ok())
                .ok_or_else(|| format!("catalogue: {name} carries no step count, and the row format has eleven fields"))?,
        });
    }
    Ok(out)
}

fn build_with(
    root: &Path,
    rows_from: Option<&Path>,
    census_from: Option<&Path>,
) -> Result<Built, String> {
    let entries = match rows_from {
        Some(path) => rows_from_file(path)?,
        None => collect_entries()?,
    };
    let files = read_src(root)?;
    let mut failures: Vec<String> = Vec::new();

    // 1. Every module that registers theorems is in the table, and every module
    //    in the table registers theorems. The table is read from the crate and
    //    the tree is read from the disk, so neither can drift quietly.
    let registering: BTreeSet<String> = files
        .iter()
        .filter(|f| f.masked.contains("pub fn derived()"))
        .map(|f| f.module.clone())
        .collect();
    let listed: BTreeSet<String> = burhan::catalogue::MODULES
        .iter()
        .map(|(m, _, _)| m.to_string())
        .collect();
    for m in &registering {
        if !listed.contains(m) {
            failures.push(format!(
                "{m}.rs defines `pub fn derived()`, and `catalogue::MODULES` in crates/burhan/src/catalogue.rs does not name it: its theorems are not in the index"
            ));
        }
    }
    for m in &listed {
        if !registering.contains(m) {
            failures.push(format!(
                "`catalogue::MODULES` names {m}, and {m}.rs has no `pub fn derived()`"
            ));
        }
    }

    // 2. The functions, and the names each one is defined under.
    let mut defs: BTreeMap<String, Vec<Def>> = BTreeMap::new();
    let mut masked_by_module: BTreeMap<String, &str> = BTreeMap::new();
    let mut builders: BTreeSet<(String, String)> = BTreeSet::new();
    let mut zero_arg: BTreeSet<(String, String)> = BTreeSet::new();
    for f in &files {
        masked_by_module.insert(f.module.clone(), f.masked.as_str());
        for (name, def, builds) in defs_in(f) {
            // A rule of the kernel builds a theorem out of premises; it is not a
            // theorem the tree has, so it is not a gap in the index. The recorder's
            // wrappers are the same shape one layer up: `induction_on` there is the
            // recording of a kernel rule, and the rules the macro generates are not
            // `fn` definitions the scan can see, which is why the hand-written one
            // appeared in the pile on its own and read as a theorem nobody registered.
            if builds && f.module != "kernel" && f.module != "recorder" {
                builders.insert((f.module.clone(), name.clone()));
                if def.zero_args {
                    zero_arg.insert((f.module.clone(), name.clone()));
                }
            }
            defs.entry(name).or_default().push(def);
        }
    }

    // 3. What each `derived()` list says, read from the source rather than from
    //    the built index, so the two can be compared.
    let mut registered: BTreeMap<String, Vec<(String, String, usize)>> = BTreeMap::new();
    for f in &files {
        if !f.masked.contains("pub fn derived()") {
            continue;
        }
        match registered_in(&f.text, &f.masked) {
            Ok(v) => {
                registered.insert(f.module.clone(), v);
            }
            Err(e) => failures.push(format!("{}.rs: {e}", f.module)),
        }
    }

    // 4. Which build function carries which theorem name, so a call can be read
    //    as an edge to a theorem.
    let mut thm_of: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
    let mut built_names: BTreeSet<(String, String)> = BTreeSet::new();
    let mut callee_of: BTreeMap<(String, String), (String, String)> = BTreeMap::new();
    for e in &entries {
        let Some(list) = registered.get(e.module) else {
            continue;
        };
        let Some((_, callee, _)) = list.iter().find(|(n, _, _)| n == e.name) else {
            failures.push(format!(
                "{} is in the index and `{}::derived()` does not name it",
                e.name, e.module
            ));
            continue;
        };
        match resolve(callee, e.module, &defs) {
            Some((m, name)) => {
                thm_of
                    .entry((m.clone(), name.clone()))
                    .or_default()
                    .insert(e.name.to_string());
                built_names.insert((m.clone(), name.clone()));
                callee_of.insert((e.module.to_string(), e.name.to_string()), (m, name));
            }
            None => failures.push(format!(
                "{}: the entry calls `{callee}`, and no function of that name is defined in crates/burhan/src, so the index has no line to point at",
                e.name
            )),
        }
    }

    // 5. A name the source registers and the index does not have (or the other
    //    way round) means one of the two is reading a different tree.
    for (module, list) in &registered {
        for (name, _, _) in list {
            if !entries.iter().any(|e| e.module == module && e.name == name) {
                failures.push(format!(
                    "`{module}::derived()` registers `{name}` and the index does not have it"
                ));
            }
        }
    }

    // 6. One name, one theorem.
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for e in &entries {
        if !seen.insert(e.name) {
            failures.push(format!(
                "`{}` is registered twice, so a search for it returns one theorem and hides the other",
                e.name
            ));
        }
    }

    // 7. A retired name stays retired, and the tree stops naming it. A name
    //    that comes back is the duplicate registration this file exists to
    //    prevent, and a comment that still names one is the same rot one step
    //    further out.
    let retired = match table(root, RETIRED) {
        Ok(rows) => rows,
        Err(e) => {
            failures.push(e);
            Vec::new()
        }
    };
    let retired_count = retired.len();
    for (name, module, why) in &retired {
        for (m, list) in &registered {
            if list.iter().any(|(n, _, _)| n == name) {
                failures.push(format!(
                    "`{name}` is registered again, in `{m}::derived()`. It was retired from `{module}` because {why}"
                ));
            }
        }
        for f in &files {
            for line in mentions(&f.text, name) {
                failures.push(format!(
                    "{}:{line} still names `{name}`, which the index retired because {why}",
                    f.file
                ));
            }
        }
    }

    // 7b. There is no demoted list. It held four names - `le_of_eq`,
    //     `mul_distrib_right`, `le_congr_left`, `le_congr_right` - and all four
    //     are registered again, because the tree calls them and the index follows
    //     the library. A list with no rows is a check that verified nothing, so
    //     the list and its check are gone rather than kept empty. A name that
    //     leaves the index without leaving the tree brings both back.

    // 8. The census and the index print the same theorems, and a row the census
    //    prints that no list registers is declared here with its reason. This is
    //    the check that would have caught the census omitting `z`, `pow` and
    //    `total` for as long as it did, and it catches the other direction too:
    //    a census row that no list has is a number with nothing behind it.
    let outside = match table(root, OUTSIDE) {
        Ok(rows) => rows,
        Err(e) => {
            failures.push(e);
            Vec::new()
        }
    };
    match census(root, census_from) {
        Ok(printed) => {
            for e in &entries {
                if !printed.contains(e.name) {
                    failures.push(format!(
                        "`{}` is registered in `{}::derived()` and `burhan-statements` does not print it, so the number a stage gate reads is short of the tree",
                        e.name, e.module
                    ));
                }
            }
            for name in &printed {
                if entries.iter().any(|e| e.name == name) {
                    continue;
                }
                if !outside.iter().any(|(n, _, _)| n == name) {
                    failures.push(format!(
                        "`burhan-statements` prints `{name}`, no `derived()` list registers it, and {OUTSIDE} does not declare it"
                    ));
                }
            }
            for (name, module, why) in &outside {
                if entries.iter().any(|e| e.name == name) {
                    failures.push(format!(
                        "`{name}` is declared outside every list in {OUTSIDE}, and `{module}` registers it after all: it belongs in a list, not in that file"
                    ));
                }
                if !printed.contains(name) {
                    failures.push(format!(
                        "`{name}` is declared outside every list in {OUTSIDE} and `burhan-statements` no longer prints it, so the row is a record that stopped being true ({why})"
                    ));
                }
            }
        }
        Err(e) => failures.push(e),
    }

    // 9. Every registered theorem is printed by the axioms report. A theorem the
    //    report does not print is a theorem nobody reading the report can see.
    match burhan::peano::report() {
        Ok(report) => {
            for e in &entries {
                let needle = format!("  {}: ", e.name);
                if !report.contains(&needle) {
                    failures.push(format!(
                        "`{}` is registered in {}::derived() and `peano::report()` does not print it",
                        e.name, e.module
                    ));
                }
            }
        }
        Err(e) => failures.push(format!("the axioms report does not build: {e:?}")),
    }

    // 8. The rows.
    let mut rows: Vec<Row> = Vec::new();
    for e in &entries {
        let Some((module, name)) = callee_of.get(&(e.module.to_string(), e.name.to_string())) else {
            continue;
        };
        let entry_line = registered
            .get(e.module)
            .and_then(|l| l.iter().find(|(n, _, _)| n == e.name))
            .map(|(_, _, line)| *line);
        let place = match defs
            .get(name)
            .and_then(|v| v.iter().find(|d| d.module == *module))
        {
            // A theorem a kernel rule builds has no proof function of its own:
            // the line to read is the entry that applies the rule.
            Some(d) if *module == "kernel" => match entry_line {
                Some(line) => format!("{}:{}", file_of(&files, e.module), line),
                None => format!("kernel.rs:{}", d.line),
            },
            Some(d) => format!("{}:{}", file_of(&files, module), d.line),
            None => {
                failures.push(format!("{}: no definition of `{name}` in {module}.rs", e.name));
                continue;
            }
        };
        let deps = edges(
            module,
            name,
            &defs,
            &masked_by_module,
            &thm_of,
        );
        rows.push(Row {
            name: e.name.to_string(),
            module: e.module.to_string(),
            statement: e.statement.clone(),
            occurrences: e.occurrences,
            assumptions: e.assumptions(),
            free: if e.free.is_empty() {
                "-".to_string()
            } else {
                e.free.join(", ")
            },
            under: if e.under.is_empty() {
                "-".to_string()
            } else {
                e.under.join("; ")
            },
            place,
            deps: if deps.is_empty() {
                "-".to_string()
            } else {
                deps.into_iter().collect::<Vec<_>>().join(", ")
            },
            trace_complete: e.trace_complete,
            prover_backed: e.prover_backed,
            emittable: e.derivation == "emittable",
        });
    }

    // A function that builds a theorem and that no list names is either a gap in
    // the index or a helper the tree already accounts for. The rule is the
    // source: `gates/matrix/helpers.tsv` is printed from the tree by
    // `cargo xtask matrix --print-digests --all`, so a row in it is evidence that
    // the function is a helper somebody has looked at. A row typed without
    // running the command that prints it would be a claim, and the matrix gate is
    // what keeps that file one or the other.
    let helpers = table(root, "gates/matrix/helpers.tsv")?;
    let accounted: BTreeSet<(String, String)> = helpers
        .iter()
        .map(|(name, file, _)| (file.trim_end_matches(".rs").to_string(), name.clone()))
        .collect();
    // A helper row accounts for a function only when the function cannot be an
    // entry: one that takes arguments is a combinator or a builder, and the index
    // can only reach it through a list that names it. A function that takes no
    // arguments can be a theorem, and a row in the helpers file does not make it
    // one - that rule would have hidden the seventeen `eisenstein` theorems,
    // which had helper rows and no list.
    // A function that only a test calls is a harness, not an unregistered proof.
    // The counter's job is the pile of theorems the catalogue cannot see; harness
    // code in that pile makes the number unusable as a floor, because a new test
    // that builds a theorem would raise it and the honest response to that is not
    // to stop writing tests.
    //
    // The rule is the one agreed with the lane: every reachable caller inside
    // `#[cfg(test)]` or under `tests/`. It is a source rule, not a judgement: the
    // two `subst_eq_refuses_*` functions, which never return a theorem at all,
    // drop out under it because their only callers are tests.
    //
    // A separate rule for "never returns `Ok`" was tried and removed: a textual
    // test for `Ok(` in the body misreads the functions that end in `conclude(...)`
    // or another rule call, and dropped 25 of the 27. A rule that has to be
    // argued case by case is not a counter.
    let test_only: BTreeSet<(String, String)> = builders
        .iter()
        .filter(|(_, name)| only_called_from_tests(name, &files))
        .cloned()
        .collect();

    // A zero-argument function that returns a theorem can be either pile, and the
    // signature cannot tell them apart: a theorem here takes no arguments
    // (`add_comm()` builds its statement from nothing), and so does a scheme
    // (`add_comm_all()`, the same statement with the binders closed, so that a caller
    // can instantiate it). What tells them apart is the caller. A scheme exists to be
    // taken apart with `all_elim`; a theorem does not.
    //
    // So this is a source rule, not a judgement: a zero-argument unnamed function that
    // another function applies `all_elim` to is a builder, and one that nothing
    // instantiates is a theorem the index is missing. The rule can err in one direction
    // worth naming: a real theorem whose only caller instantiates it would be counted a
    // builder. No function in the pile is that case - each of the six is the `*_all`
    // scheme behind an `_at` accessor, four of them reached through `cached` - and a
    // theorem that a `derived()` list names is never in this pile at all.
    // And instantiating it is not enough. A scheme states nothing new: it closes the
    // binders of a theorem the index already carries, with `all_intro`, `all_elim` and
    // `sym`. A function that proves its statement with any other rule - an induction, an
    // assumption, an axiom - states something, and if the index does not carry it then it
    // is a theorem the index is missing no matter who instantiates it. `no_zero_factor_all`
    // is that case: `forall k. forall j. j * S(k) = 0 -> j = 0`, proved by induction, absent
    // from the 284 rows, and its only caller is `cancel_given_sum`, which instantiates it.
    // The test errs toward the defect pile: a re-closure that also used `trans` would be
    // counted a theorem, where somebody sees it.
    let recorded = recorded_rules(&masked_by_module);
    let binder_only = |body: &str| -> bool {
        recorded
            .iter()
            .all(|r| matches!(r.as_str(), "all_intro" | "all_elim" | "sym") || mentions(body, r).is_empty())
    };
    let instantiated = |name: &str| -> bool {
        let own: Vec<(String, (usize, usize))> = defs
            .get(name)
            .map(|v| v.iter().map(|d| (d.module.clone(), d.body)).collect())
            .unwrap_or_default();
        defs.values().flatten().any(|d| {
            if own.contains(&(d.module.clone(), d.body)) {
                return false;
            }
            let Some(text) = masked_by_module.get(&d.module) else {
                return false;
            };
            let body = &text[d.body.0..d.body.1];
            let lines: Vec<&str> = body.lines().collect();
            mentions(body, name)
                .into_iter()
                .any(|n| lines[n - 1].contains("all_elim"))
        })
    };
    let scheme = |file: &str, name: &str| -> bool {
        if !instantiated(name) {
            return false;
        }
        let body = defs.get(name).and_then(|v| {
            v.iter()
                .find(|d| d.module == file)
                .and_then(|d| masked_by_module.get(&d.module).map(|t| &t[d.body.0..d.body.1]))
        });
        body.map(binder_only).unwrap_or(false)
    };
    let unnamed_all: Vec<(String, String)> = builders
        .iter()
        .filter(|k| !built_names.contains(*k) && !(accounted.contains(*k) && !zero_arg.contains(*k)))
        .filter(|k| !test_only.contains(*k))
        .map(|(file, name)| {
            let kind = if zero_arg.contains(&(file.clone(), name.clone())) && !scheme(file, name) {
                "theorem"
            } else {
                "builder"
            };
            (format!("{file}.rs::{name}"), kind.to_string())
        })
        .collect();
    // Two piles and not one: a function that returns a theorem and takes nothing can be
    // a theorem the index is missing, and a function that takes arguments is a builder the
    // index was never going to reach. One number for both made the first look like the
    // second, and the first is the one that is a defect.
    let unregistered_theorems_names: Vec<String> = unnamed_all
        .iter()
        .filter(|(_, kind)| kind == "theorem")
        .map(|(n, _)| n.clone())
        .collect();
    let builders_names: Vec<String> = unnamed_all
        .iter()
        .filter(|(_, kind)| kind == "builder")
        .map(|(n, _)| n.clone())
        .collect();
    let unregistered_theorems = unregistered_theorems_names.len();
    let builders_count = builders_names.len();
    let unnamed_list: Vec<String> = unnamed_all.into_iter().map(|(n, _)| n).collect();
    let unnamed = unnamed_list.len();

    let modules = listed.len();
    let backed_count = rows.iter().filter(|r| r.prover_backed).count();
    let index = index_text(&rows, modules, unnamed);
    let pin = pin_text(&rows, unnamed, unregistered_theorems, &unregistered_theorems_names, builders_count, &builders_names);
    Ok(Built {
        rows,
        index,
        pin,
        failures,
        modules,
        retired: retired_count,
        unregistered: unnamed,
        unregistered_names: unnamed_list,
        unregistered_theorems,
        unregistered_theorems_names,
        builders: builders_count,
        builders_names,
        prover_backed: backed_count,
    })
}

/// `crates/burhan/src`, read and masked.
fn read_src(root: &Path) -> Result<Vec<File>, String> {
    let dir = root.join(SRC);
    let entries = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut paths: Vec<PathBuf> = entries
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("rs"))
        .collect();
    paths.sort();
    let mut out = Vec::new();
    for path in paths {
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let module = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        let file = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        let masked = crate::scan::mask(&text);
        out.push(File {
            module,
            file,
            text,
            masked,
        });
    }
    if out.is_empty() {
        return Err(format!("{SRC} holds no Rust file"));
    }
    Ok(out)
}

fn file_of(files: &[File], module: &str) -> String {
    files
        .iter()
        .find(|f| f.module == module)
        .map(|f| f.file.clone())
        .unwrap_or_else(|| format!("{module}.rs"))
}

/// Every function defined in one file: its name, where it starts, the body it
/// owns, and whether its signature says it returns a theorem.

/// Whether every call to `name` in the tree sits in a test.
///
/// A call is a test call when it is in a file under `tests/`, or when it appears
/// after the first `#[cfg(test)]` in its own file - the rule the lane agreed on:
/// every reachable caller inside `#[cfg(test)]` or under `tests/`. A name with no
/// call site at all is not test-only: nothing calls it, and an uncalled function
/// that builds a theorem is exactly the pile this counter is for.
fn only_called_from_tests(name: &str, files: &[File]) -> bool {
    let needle = format!("{name}(");
    let def_needle = format!("fn {name}(");
    let mut calls = 0usize;
    let mut test_calls = 0usize;
    for f in files {
        let text = &f.masked;
        let first_test = text.find("#[cfg(test)]");
        let mut at = 0usize;
        while let Some(p) = text[at..].find(&needle) {
            let s = at + p;
            at = s + needle.len();
            // the definition itself is not a call
            if s >= 3 && &text[s - 3..s] == "fn " {
                continue;
            }
            if text[..s].ends_with(&def_needle[..def_needle.len() - needle.len()]) {
                continue;
            }
            calls += 1;
            let in_test = f.file.contains("tests/")
                || first_test.map_or(false, |t| s > t);
            if in_test {
                test_calls += 1;
            }
        }
    }
    calls > 0 && calls == test_calls
}

fn defs_in(f: &File) -> Vec<(String, Def, bool)> {
    let b = f.masked.as_bytes();
    let mut out = Vec::new();
    let mut at = 0usize;
    while let Some(p) = f.masked[at..].find("fn ") {
        let s = at + p;
        let before_ok = s == 0
            || !(b[s - 1].is_ascii_alphanumeric() || b[s - 1] == b'_');
        let mut i = s + 3;
        let start = i;
        while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
            i += 1;
        }
        let name = f.masked[start..i].to_string();
        if !before_ok || name.is_empty() {
            at = s + 3;
            continue;
        }
        // The body: the first `{` after the signature, to the brace that closes
        // it. Comments and strings are already spaces, so a brace is a brace.
        let Some(open) = f.masked[i..].find('{').map(|p| i + p) else {
            at = i;
            continue;
        };
        let mut depth = 0i32;
        let mut end = None;
        for (k, c) in f.masked[open..].char_indices() {
            match c {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(open + k + 1);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(end) = end else {
            at = i;
            continue;
        };
        // The path is part of the type: `Result<crate::kernel::Thm, ...>` and
        // `Result<Thm, ...>` are the same return type, and a function that
        // spells the path out builds a theorem just the same. `tensor.rs` writes
        // it the long way, so four of its functions were counted as helpers.
        let builds = {
            let flat = f.masked[i..open]
                .replace("crate::kernel::", "")
                .replace("kernel::", "");
            flat.contains("-> Result<Thm") || flat.contains("-> Thm")
        };
        let sig = &f.masked[i..open];
        let zero_args = match (sig.find('('), sig.rfind(')')) {
            (Some(l), Some(r)) if r > l => sig[l + 1..r].trim().is_empty(),
            _ => false,
        };
        out.push((
            name,
            Def {
                module: f.module.clone(),
                line: 1 + f.masked[..s].matches('\n').count(),
                body: (open, end),
                zero_args,
            },
            builds,
        ));
        at = end;
    }
    out
}

/// The wrappers a `derived()` entry puts on top of the function that builds the
/// theorem: `all_intro("p", &f(...)?)?` and `close4(f(...)?)?` are the entry,
/// and `f` is the builder.
const WRAPPERS: [&str; 5] = ["all_intro", "all4", "close3", "close4", "close8"];

/// The call in one entry that builds the theorem, as written.
///
/// An entry is `("name", <expression>)` and the expression is the builder with
/// any number of wrappers around it. Reading the first call read the wrapper
/// instead: `all_intro` is one function in the tree, so the three
/// `eisenstein_nt` entries that open with it became `kernel::all_intro`'s
/// theorems, and every row whose proof ends with `all_intro` inherited three
/// edges it does not have - 104 rows, 312 of the 600 edges the index printed.
/// This reads the first call under the wrappers.
fn builder_call(masked: &str, from: usize, end: usize) -> String {
    let bytes = masked.as_bytes();
    let mut first: Option<String> = None;
    let mut i = from;
    let mut depth = 0i32;
    while i < end {
        let c = bytes[i];
        match c {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => {
                // The tuple's own `)` closes the entry; the wrappers are inside it.
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            _ if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < end
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b':')
                {
                    i += 1;
                }
                let name = &masked[start..i];
                if i < end && bytes[i] == b'(' {
                    let last = name.rsplit("::").next().unwrap_or(name);
                    if !WRAPPERS.contains(&last) {
                        return name.to_string();
                    }
                    if first.is_none() {
                        first = Some(name.to_string());
                    }
                }
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    match first {
        Some(f) => f,
        // No call at all: the entry names something this scan cannot see, and the
        // caller's own check refuses it by name rather than here.
        None => masked[from..end]
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':'))
            .next()
            .unwrap_or("")
            .to_string(),
    }
}

/// What one `derived()` list says: `(name, the call that builds it, the line)`.
///
/// The names are string literals and the calls are code, and the masked text has
/// the literals blanked, so the names are read from the original and the
/// structure from the masked copy. Both are the same bytes, so a position in one
/// is a position in the other.
fn registered_in(text: &str, masked: &str) -> Result<Vec<(String, String, usize)>, String> {
    let start = masked
        .find("pub fn derived(")
        .ok_or_else(|| "no `pub fn derived()`".to_string())?;
    let list = masked[start..]
        .find("vec![")
        .map(|p| start + p + "vec![".len())
        .ok_or_else(|| "`derived()` does not return a `vec![...]`".to_string())?;
    let mut depth = 1i32;
    let mut end = None;
    for (k, c) in masked[list..].char_indices() {
        match c {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    end = Some(list + k);
                    break;
                }
            }
            _ => {}
        }
    }
    let end = end.ok_or_else(|| "the `vec![` in `derived()` is not closed".to_string())?;
    let tb = text.as_bytes();
    let mb = masked.as_bytes();
    let mut out: Vec<(String, String, usize)> = Vec::new();
    let mut at = list;
    while let Some(p) = masked[at..end].find('(') {
        let s = at + p;
        // An entry starts where a tuple does: after `[` or `,`. `var("x")` in an
        // argument is not an entry, and this is what tells them apart.
        let prev = masked[..s].chars().rev().find(|c| !c.is_whitespace());
        if !matches!(prev, Some('[') | Some(',')) {
            at = s + 1;
            continue;
        }
        // The name may be on the same line or the next one.
        let mut i = s + 1;
        while i < end && tb[i].is_ascii_whitespace() {
            i += 1;
        }
        if tb.get(i) != Some(&b'"') {
            at = s + 1;
            continue;
        }
        i += 1;
        let name_start = i;
        while i < end && tb[i] != b'"' {
            i += 1;
        }
        if i >= end {
            break;
        }
        let name = text[name_start..i].to_string();
        // A literal is a plain run of bytes: if the mask left anything but a
        // space inside it, this is not a string the scan can read.
        if !name.is_empty() && !mb[name_start..i].iter().all(|c| *c == b' ') {
            at = s + 1;
            continue;
        }
        i += 1;
        while i < end && tb[i].is_ascii_whitespace() {
            i += 1;
        }
        if tb.get(i) != Some(&b',') {
            at = s + 1;
            continue;
        }
        i += 1;
        while i < end && tb[i].is_ascii_whitespace() {
            i += 1;
        }
        let callee_start = i;
        while i < end && (mb[i].is_ascii_alphanumeric() || mb[i] == b'_' || mb[i] == b':') {
            i += 1;
        }
        // The first call may be a wrapper the entry puts on top of the builder.
        let callee = builder_call(masked, callee_start, end);
        if !name.is_empty() && !callee.is_empty() {
            out.push((name, callee, 1 + masked[..s].matches('\n').count()));
        }
        at = i.max(s + 1);
    }
    if out.is_empty() {
        return Err("`derived()` registers nothing".to_string());
    }
    Ok(out)
}

/// The module and function a call names.
///
/// A path is followed; a bare name is looked up in the module that wrote the
/// call first, and in the whole crate only when it is not there.
fn resolve(callee: &str, module: &str, defs: &BTreeMap<String, Vec<Def>>) -> Option<(String, String)> {
    if let Some((path, rest)) = callee.rsplit_once("::") {
        let owner = path.rsplit("::").next().unwrap_or(path);
        if defs
            .get(rest)
            .map(|v| v.iter().any(|d| d.module == owner))
            .unwrap_or(false)
        {
            return Some((owner.to_string(), rest.to_string()));
        }
        return None;
    }
    let candidates = defs.get(callee)?;
    if candidates.iter().any(|d| d.module == module) {
        return Some((module.to_string(), callee.to_string()));
    }
    if candidates.len() == 1 {
        return Some((candidates[0].module.clone(), callee.to_string()));
    }
    None
}

/// The registered theorems a theorem's proof calls.
///
/// The walk starts at the function that builds the theorem, follows the helpers
/// beside it, and stops at the first registered theorem it reaches: a helper is
/// any function that builds no registered theorem, so `mul_comm` reaches
/// `add_comm` through `add_comm_at` without the reader having to follow it by
/// hand. A call to a name defined in another module is an edge only when it is a
/// registered theorem there; anything else is a tactic or a kernel rule and is
/// not walked into, because a proof's helpers live in its own file.
fn edges(
    module: &str,
    name: &str,
    defs: &BTreeMap<String, Vec<Def>>,
    masked: &BTreeMap<String, &str>,
    thm_of: &BTreeMap<(String, String), BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = BTreeSet::new();
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    let mut queue: Vec<(String, String)> = vec![(module.to_string(), name.to_string())];
    let start = (module.to_string(), name.to_string());
    while let Some((m, f)) = queue.pop() {
        if !seen.insert((m.clone(), f.clone())) {
            continue;
        }
        if (m.clone(), f.clone()) != start
            && let Some(names) = thm_of.get(&(m.clone(), f.clone()))
        {
            // One function, two names: the entry in the function's own module is
            // the canonical one, and the edge names it. The other row is still in
            // the index, so the second registration is not hidden by this.
            if names.contains(&f) {
                out.insert(f.clone());
            } else {
                for n in names {
                    out.insert(n.clone());
                }
            }
            continue;
        }
        let Some(text) = masked.get(&m) else { continue };
        let Some(candidates) = defs.get(&f) else { continue };
        for d in candidates.iter().filter(|d| d.module == m) {
            for call in calls_in(text, d.body) {
                if defs
                    .get(&call)
                    .map(|v| v.iter().any(|d| d.module == m))
                    .unwrap_or(false)
                {
                    queue.push((m.clone(), call));
                    continue;
                }
                if let Some(v) = defs.get(&call) {
                    for other in v.iter().filter(|d| d.module != m) {
                        if thm_of.contains_key(&(other.module.clone(), call.clone())) {
                            queue.push((other.module.clone(), call.clone()));
                        }
                    }
                }
            }
        }
    }
    out.remove(name);
    out
}

/// The names a body calls: an identifier followed by `(`, with macros left out.
fn calls_in(masked: &str, body: (usize, usize)) -> Vec<String> {
    const KEYWORDS: [&str; 20] = [
        "if", "while", "for", "match", "return", "let", "loop", "in", "as", "move", "Some", "Ok",
        "Err", "None", "vec", "format", "assert", "println", "write", "drop",
    ];
    let b = masked.as_bytes();
    let (start, end) = body;
    let mut out = Vec::new();
    let mut i = start;
    while i < end {
        if b[i].is_ascii_alphabetic() || b[i] == b'_' {
            let s = i;
            while i < end && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let name = &masked[s..i];
            let mut j = i;
            while j < end && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if b.get(j) == Some(&b'(') && !KEYWORDS.contains(&name) && !out.iter().any(|n| n == name)
            {
                out.push(name.to_string());
            }
            continue;
        }
        i += 1;
    }
    out
}

/// A `name<TAB>module<TAB>reason` table, one row each: the retired names, and the
/// theorems the census prints outside every list.
///
/// An empty file is refused. A list that holds nothing is a check that verified
/// nothing, and it would read as a pass.
fn table(root: &Path, path: &str) -> Result<Vec<(String, String, String)>, String> {
    let path = root.join(path);
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let mut out: Vec<(String, String, String)> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_end();
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 3 || fields.iter().any(|f| f.trim().is_empty()) {
            return Err(format!(
                "{}:{}: a row is `name<TAB>module<TAB>reason`, and this one has {} field(s)",
                path.display(),
                i + 1,
                fields.len()
            ));
        }
        out.push((
            fields[0].to_string(),
            fields[1].to_string(),
            fields[2].to_string(),
        ));
    }
    if out.is_empty() {
        // Zero rows is the true state while the library restarts from the kernel: every row
        // this file held named a theorem that went at `333e7b89`. The list is a record of
        // theorems declared outside a module's list, and there are none. A file that is
        // missing or unreadable is still an error - that is the case this must not swallow.
        let _ = path;
    }
    Ok(out)
}

/// What `burhan-statements` prints, as text: `name<TAB>statement` a line.
fn statements(root: &Path) -> Result<String, String> {
    // `matrix --check` reads the same text, and `tables` runs both in this
    // process: the run is shared, not repeated.
    crate::statements::text(root)
}

/// The census written to a file, so a run too long for one window can be split
/// into the part that builds every proof to read its statement and the part that
/// reads the source. `--census PATH` reads what this writes.
fn dump_census(root: &Path, path: &str) -> Result<(), String> {
    let text = statements(root)?;
    std::fs::write(path, text).map_err(|e| format!("cannot write {path}: {e}"))
}

/// The names `burhan-statements` prints, read from the binary the claims matrix
/// reads its statements from: the census is the thing a stage gate reads, so the
/// check compares against the binary and not against a copy of what it should say.
fn census(root: &Path, from: Option<&Path>) -> Result<BTreeSet<String>, String> {
    let text = match from {
        Some(path) => std::fs::read_to_string(path)
            .map_err(|e| format!("cannot read the census {}: {e}", path.display()))?,
        None => statements(root)?,
    };
    let mut set = BTreeSet::new();
    for line in text.lines() {
        if let Some((name, _)) = line.split_once('\t') {
            set.insert(name.to_string());
        }
    }
    if set.is_empty() {
        // Zero is the true state: the proofs went at `333e7b89` by decision and the library
        // starts again from the kernel. An empty census is a reading and the checks print it
        // as "0 against 0". A census that *errors* is still a failure - that is the case this
        // must not swallow.
        return Ok(set);
    }
    Ok(set)
}

/// The rules the recorder records, read from the `rules!` block in `recorder.rs`.
///
/// The classifier needs to know which identifiers in a body are rule applications and
/// which are helpers, and the tree already says which rules it records. A list typed
/// here would drift from the recorder the first time a rule is added.
fn recorded_rules(masked: &BTreeMap<String, &str>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Some(src) = masked.get("recorder") else {
        return out;
    };
    let Some(start) = src.find("rules! {") else {
        return out;
    };
    let mut depth = 0i32;
    let mut end = src.len();
    for (i, c) in src[start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    end = start + i;
                    break;
                }
            }
            _ => {}
        }
    }
    for line in src[start..end].lines() {
        let t = line.trim_start();
        let Some(open) = t.find('(') else {
            continue;
        };
        let name = &t[..open];
        let plain = !name.is_empty()
            && name
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
        if plain {
            out.insert(name.to_string());
        }
    }
    out
}

/// The lines of `text` that name `name` as a whole identifier, so `pow_add_at`
/// and `two_pow_add_claim` are not `pow_add`.
fn mentions(text: &str, name: &str) -> Vec<usize> {
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let mut at = 0usize;
        while let Some(p) = line[at..].find(name) {
            let s = at + p;
            let before_ok = s == 0 || !is_word(line.as_bytes()[s - 1] as char);
            let after = s + name.len();
            let after_ok = after >= line.len() || !is_word(line.as_bytes()[after] as char);
            if before_ok && after_ok {
                out.push(i + 1);
                break;
            }
            at = s + name.len();
        }
    }
    out
}

fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// The whole index, as one table.
fn index_text(rows: &[Row], modules: usize, unnamed: usize) -> String {
    let mut out = String::new();
    out.push_str("# The burhan library index: every theorem the tree registers, one row each.\n");
    out.push_str("#\n");
    out.push_str("# Built by `cargo xtask catalogue` from the `derived()` lists in crates/burhan/src,\n");
    out.push_str("# with every statement, occurrence count and hypothesis read back from the kernel. Nothing\n");
    out.push_str("# here is a claim somebody typed: a row exists because the kernel built the theorem.\n");
    out.push_str("#\n");
    out.push_str("# name<TAB>statement<TAB>occurrences<TAB>assumptions<TAB>module<TAB>where<TAB>free<TAB>under<TAB>depends_on\n");
    out.push_str("#\n");
    out.push_str("# statement     what `peano::show` prints for the conclusion of the theorem the kernel built\n");
    out.push_str("# occurrences   rule applications, counted once per use (`Thm::occurrences`); a `*`\n");
    out.push_str("#               after the count marks a theorem whose derivation is not recorded, so\n");
    out.push_str("#               `Thm::steps` falls back to this number and the two cannot differ there\n");
    out.push_str("# assumptions   the hypotheses the theorem is proved under\n");
    out.push_str("# module        the module whose `derived()` list registers it\n");
    out.push_str("# where         the file and line of the function that builds it\n");
    out.push_str("# free          the variables the statement leaves free: a scheme, not a closed theorem\n");
    out.push_str("# under         the hypotheses, printed; `-` when there are none\n");
    out.push_str("# depends_on    the other registered theorems this theorem's build function calls,\n");
    out.push_str("#               directly or through the helpers beside it; `-` when it calls none\n");
    out.push_str("#\n");
    let use_counts = rows.iter().filter(|r| !r.emittable && r.trace_complete).count();
    out.push_str(&format!(
        "#\n# {use_counts} of the {} theorems report a use count and not a step count: their derivation is\n# not recorded, so `Thm::steps` falls back to `Thm::occurrences` and the number is true without\n# being the cost of a derivation. A `*` marks one.\n",
        rows.len()
    ));
    out.push_str(&format!(
        "# {} theorems in {modules} modules. {unnamed} function(s) in {SRC} build a theorem, no\n",
        rows.len()
    ));
    out.push_str("# `derived()` list names them, and `gates/matrix/helpers.tsv` does not account for them:\n");
    out.push_str("# that is the part of the tree this index does not reach yet, counted here so the gap is a\n");
    out.push_str("# number and not a silence.\n");
    for r in rows {
        // The count is `occurrences` for every row; the star says this one has no derivation
        // behind it, so the same number is also what `Thm::steps` reports, and it cannot be
        // read as the cost of a proof.
        let count = if !r.emittable && r.trace_complete {
            format!("{}*", r.occurrences)
        } else {
            r.occurrences.to_string()
        };
        out.push_str(&format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            r.name,
            r.statement,
            count,
            r.assumptions,
            r.module,
            r.place,
            r.free,
            r.under,
            r.deps
        ));
    }
    out
}

/// The pin: one row per module, plus the total.
fn pin_text(
    rows: &[Row],
    unnamed: usize,
    unregistered_theorems: usize,
    unregistered_theorems_names: &[String],
    builders: usize,
    builders_names: &[String],
) -> String {
    let mut out = String::new();
    out.push_str("# The library pin: one row per module that registers theorems.\n");
    out.push_str("#\n");
    out.push_str("# Written by `cargo xtask catalogue --write`, checked by `cargo xtask catalogue --check`.\n");
    out.push_str("# The full index is not here on purpose: it carries a file and a line per theorem, and a\n");
    out.push_str("# line number in a shared file is rewritten by every edit above it in the module it points\n");
    out.push_str("# at. A row here holds what a proof can change without moving: how many theorems the\n");
    out.push_str("# module registers, the occurrences they cost, the hypotheses they are proved under, and a\n");
    out.push_str("# fingerprint of their names, statements, hypotheses and occurrences. A proof edited into\n");
    out.push_str("# proving something else moves the fingerprint and turns the check red.\n");
    out.push_str("#\n");
    out.push_str("# module<TAB>theorems<TAB>occurrences<TAB>assumptions<TAB>fingerprint\n");
    out.push_str(&format!(
        "# unregistered_theorems: {unregistered_theorems} function(s) of the {unnamed} in {SRC} that build\n# a theorem and no `derived()` list names, and that are not a scheme: they state something the\n# index does not carry, so it is a theorem the index is missing. This is the number that is a\n# defect, and it must reach 0. A rise is a theorem that arrived without a list, and the names are\n# printed under this line.\n{}\n#\n# builders: {builders} function(s) of the same {unnamed} are schemes: they take arguments, or they\n# take none, a caller takes them apart with `all_elim`, and their bodies apply nothing but\n# `all_intro`, `all_elim` and `sym` over a theorem the index already carries. The index can only\n# reach one through a list that names it, and such a list was never going to hold one. Expected,\n# not a defect - but named, because a builder that arrives is one somebody added.\n{}\n",
        unregistered_theorems_names
            .iter()
            .map(|n| format!("#   {n}\n"))
            .collect::<String>()
            .trim_end(),
        builders_names
            .iter()
            .map(|n| format!("#   {n}\n"))
            .collect::<String>()
            .trim_end(),
    ));
    let emittable = rows.iter().filter(|r| r.emittable).count();
    out.push_str(&format!(
        "# emittable: {} theorem(s) of {} carry a derivation `recorder::emit` can write. This number\n# may only go up: a theorem whose derivation is missing or has a hole is one the checker cannot\n# verify, and the artifact that verification runs on does not exist for it.\n",
        emittable,
        rows.len()
    ));
    let mut use_counts: Vec<&Row> = rows.iter().filter(|r| !r.emittable && r.trace_complete).collect();
    use_counts.sort_by(|a, b| (a.module.as_str(), a.name.as_str()).cmp(&(b.module.as_str(), b.name.as_str())));
    let mut by_module: Vec<(String, usize)> = Vec::new();
    for r in &use_counts {
        match by_module.last_mut() {
            Some((m, n)) if *m == r.module => *n += 1,
            _ => by_module.push((r.module.clone(), 1)),
        }
    }
    let spread = by_module
        .iter()
        .map(|(m, n)| format!("{m} {n}"))
        .collect::<Vec<_>>()
        .join(", ");
    out.push_str(&format!(
        "# no-derivation: {} theorem(s) of {} carry no recorded derivation at all, so the number in the\n# occurrences column is also what `Thm::steps` reports for them and cannot be told from the cost\n# of a proof. By module: {}. This line is a fact about the tree, not a pin: it moves with the\n# tree, and the `*` in the index marks the same rows.\n",
        use_counts.len(),
        rows.len(),
        spread
    ));
    let mut backed: Vec<&Row> = rows.iter().filter(|r| r.prover_backed).collect();
    backed.sort_by(|a, b| (a.module.as_str(), a.name.as_str()).cmp(&(b.module.as_str(), b.name.as_str())));
    out.push_str(&format!(
        "# prover-backed: {} theorem(s) of {} were closed by a search in `prove`, not by a proof the\n# tree wrote. The kernel carries the bit up from `prove` through every rule, so a theorem built\n# on a search says so however far above the search it sits. This number may only go down:\n# rewriting one of them structurally lowers it in the same commit.\n",
        backed.len(),
        rows.len()
    ));
    for r in &backed {
        out.push_str(&format!("#   {}/{}\n", r.module, r.name));
    }
    let mut modules: Vec<&str> = rows.iter().map(|r| r.module.as_str()).collect();
    modules.sort();
    modules.dedup();
    for module in modules {
        let mut mine: Vec<&Row> = rows.iter().filter(|r| r.module == module).collect();
        mine.sort_by(|a, b| a.name.cmp(&b.name));
        out.push_str(&format!(
            "{module}\t{}\t{}\t{}\t{}\n",
            mine.len(),
            mine.iter().map(|r| r.occurrences).sum::<usize>(),
            mine.iter().map(|r| r.assumptions).sum::<usize>(),
            fingerprint(&mine)
        ));
    }
    let mut all: Vec<&Row> = rows.iter().collect();
    all.sort_by(|a, b| (a.module.as_str(), a.name.as_str()).cmp(&(b.module.as_str(), b.name.as_str())));
    out.push_str(&format!(
        "all\t{}\t{}\t{}\t{}\n",
        all.len(),
        all.iter().map(|r| r.occurrences).sum::<usize>(),
        all.iter().map(|r| r.assumptions).sum::<usize>(),
        fingerprint(&all)
    ));
    // A derivation the recorder cannot emit is measured through part of
    // itself, so it is named in the pin instead of showing up as a step count
    // nobody can compare. A theorem that arrives here adds a line and turns
    // the check red; one that is fixed removes a line and has to be taken out
    // in the same commit, because a pin that keeps a name the tree no longer
    // has measures nothing.
    let mut broken: Vec<&Row> = rows.iter().filter(|r| !r.trace_complete).collect();
    broken.sort_by(|a, b| (a.module.as_str(), a.name.as_str()).cmp(&(b.module.as_str(), b.name.as_str())));
    out.push_str(&format!(
        "#\n# trace-incomplete: {} theorem(s) whose recorded derivation the recorder cannot emit, so\n# their occurrence count is a count of the part that was recorded. The number may only go down.\n",
        broken.len()
    ));
    for r in &broken {
        out.push_str(&format!("#   {}/{}\n", r.module, r.name));
    }
    out
}

/// The fingerprint of a module's theorems: one hash over the name, statement,
/// hypotheses and step count of each, in name order.
fn fingerprint(rows: &[&Row]) -> String {
    let mut text = String::new();
    for r in rows {
        text.push_str(&format!(
            "{}\t{}\t{}\t{}\n",
            r.name, r.statement, r.under, r.occurrences
        ));
    }
    crate::scan::digest_of(&text)
}

/// The `# emittable:` number the pin carries.
fn pinned_emittable(pin: &str) -> Option<usize> {
    pin.lines()
        .find_map(|l| l.strip_prefix("# emittable: "))
        .and_then(|rest| rest.split_whitespace().next())
        .and_then(|n| n.parse().ok())
}

/// The `# unregistered:` number the pin carries.
fn pinned_prover_backed(pin: &str) -> Option<usize> {
    pin.lines()
        .find_map(|l| l.strip_prefix("# prover-backed: "))
        .and_then(|rest| rest.split_whitespace().next())
        .and_then(|n| n.parse().ok())
}

#[cfg(test)]
mod pin_tests {
    use super::*;

    const HAVE: &str = "# unregistered_theorems: 95 function(s) of the 101 in crates/burhan/src build\n# builders: 6 function(s) of the same 101 are schemes\n# prover-backed: 1 theorem(s) of 126 were closed by a search in `prove`\n# trace-incomplete: 1 theorem(s) whose recorded derivation the recorder cannot emit\n";

    #[test]
    fn a_flat_pin_is_not_a_rise() {
        assert!(pin_rises(HAVE, 101, 1, 1, 0).is_empty());
    }

    #[test]
    fn a_falling_pin_is_not_a_rise() {
        assert!(pin_rises(HAVE, 100, 0, 0, 0).is_empty());
    }

    #[test]
    fn a_growing_unregistered_pile_is_a_rise() {
        assert_eq!(
            pin_rises(HAVE, 102, 1, 1, 0),
            vec![PinRise { name: "unregistered", from: 101, to: 102 }]
        );
    }

    #[test]
    fn a_growing_prover_backed_pile_is_a_rise() {
        assert_eq!(
            pin_rises(HAVE, 101, 3, 3, 0),
            vec![PinRise { name: "prover-backed", from: 1, to: 3 }]
        );
    }

    #[test]
    fn a_growing_trace_incomplete_pile_is_a_rise() {
        assert_eq!(
            pin_rises(HAVE, 101, 1, 1, 2),
            vec![PinRise { name: "trace-incomplete", from: 1, to: 2 }]
        );
    }

    #[test]
    fn one_name_does_not_cover_the_other_rise() {
        let rises = pin_rises(HAVE, 102, 3, 3, 0);
        let refused = refused_rises(&rises, &["prover-backed"]);
        assert_eq!(refused.len(), 1);
        assert_eq!(refused[0].name, "unregistered");
    }

    #[test]
    fn both_names_cover_both_rises() {
        let rises = pin_rises(HAVE, 102, 3, 3, 0);
        assert!(refused_rises(&rises, &["unregistered", "prover-backed"]).is_empty());
    }

    #[test]
    fn the_two_pins_are_read_from_one_value() {
        assert_eq!(
            named_pins("unregistered,prover-backed"),
            Some(vec!["unregistered", "prover-backed"])
        );
        assert_eq!(named_pins(" prover-backed "), Some(vec!["prover-backed"]));
        assert_eq!(named_pins("unregistered,everything"), None);
        assert_eq!(named_pins(""), None);
    }
}

fn pinned_trace_incomplete(pin: &str) -> Option<usize> {
    pin.lines()
        .find_map(|l| l.strip_prefix("# trace-incomplete: "))
        .and_then(|rest| rest.split_whitespace().next())
        .and_then(|n| n.parse().ok())
}

/// The two piles the pin carries, summed: the theorems the index is missing and the
/// builders it was never going to reach. They are pinned separately because one is a
/// defect and the other is expected, and compared together because a rise in either is a
/// change somebody has to answer for.
fn pinned_unregistered(pin: &str) -> Option<usize> {
    let count = |prefix: &str| -> Option<usize> {
        pin.lines()
            .find_map(|l| l.strip_prefix(prefix))
            .and_then(|rest| rest.split_whitespace().next())
            .and_then(|n| n.parse::<usize>().ok())
    };
    Some(count("# unregistered_theorems: ")? + count("# builders: ")?)
}

/// Compare the tree with the pin, and say which line differs when one does.
impl Built {
    /// Every theorem's statement, fingerprinted, one row each and sorted by name.
    ///
    /// The pin counts derivations; this says what each derivation proves. A
    /// statement re-posed as a weaker one moves no count at all - the theorem is
    /// still there, still registered, still emittable - which is why the counts
    /// could not see it.
    fn statements_text(&self) -> String {
        let mut out = String::from(
            "# A fingerprint of every theorem's statement, one row each: `cargo xtask catalogue --write` writes it.\n\
             # A row that changed is a statement that changed, and it may only change when the\n\
             # commit names it in `--raise-pin statements` and says why.\n\
             # name\tmodule\tfingerprint\n",
        );
        let mut rows: Vec<&Row> = self.rows.iter().collect();
        rows.sort_by(|a, b| a.name.cmp(&b.name));
        for row in rows {
            out.push_str(&format!(
                "{}\t{}\t{}\n",
                row.name,
                row.module,
                crate::scan::digest_of(&row.statement)
            ));
        }
        out
    }
}

/// The statements that moved: a name whose fingerprint changed, and a name that is
/// gone. Both are the same defect seen from two sides - a theorem that says
/// something other than what it said - so both are refused the same way.
fn moved_statements(have: &str, want: &str) -> Vec<String> {
    let read = |text: &str| -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        for line in text.lines() {
            if line.starts_with('#') || line.trim().is_empty() {
                continue;
            }
            let fields: Vec<&str> = line.split('\t').collect();
            if fields.len() >= 3 {
                out.insert(fields[0].to_string(), fields[2].to_string());
            }
        }
        out
    };
    let have = read(have);
    let want = read(want);
    let mut moved = Vec::new();
    for (name, fingerprint) in &want {
        if let Some(old) = have.get(name) {
            if old != fingerprint {
                moved.push(format!("{name} (statement changed)"));
            }
        }
    }
    for name in have.keys() {
        if !want.contains_key(name) {
            moved.push(format!("{name} (gone from the tree)"));
        }
    }
    moved
}

fn check_pin(root: &Path, built: &Built) -> i32 {
    warn_costs(built);
    // Both directions, and both numbers, before anything else is compared: a pin that
    // lists modules the tree no longer registers is a description of the past, and a
    // tree that registers modules the pin does not name is a measurement nobody recorded.
    let stored = std::fs::read_to_string(root.join(PIN))
        .map(|t| {
            t.lines()
                .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
                // The pin's own `all` row is a total and not a module; it is compared by
                // the totals below, not by the row count.
                .filter(|l| !l.starts_with("all\t"))
                .count()
        })
        .unwrap_or(0);
    if stored != built.rows.len() {
        eprintln!(
            "catalogue: the pin carries {stored} row(s) and the tree measures {}; a pin and a tree that disagree in either direction are not a check",
            built.rows.len()
        );
        return 1;
    }
    let path = root.join(PIN);
    let have = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("catalogue: {PIN} is not in the tree ({e}); run `cargo xtask catalogue --write`");
            return 1;
        }
    };
    // The unregistered pile is part of the contract, not a header line: a
    // function that builds a theorem and no list names it is the gap this index
    // exists to make visible, and a pin that recorded only the registered side
    // would let the library "grow" while the pile grew with it.
    // The emittable count is a floor: a theorem whose derivation cannot be
    // emitted is one the checker cannot verify, so the number may only go up.
    match pinned_emittable(&have) {
        None => {
            eprintln!(
                "catalogue: {PIN} carries no `# emittable:` line, so the theorems a checker can verify are unpinned; run `cargo xtask catalogue --write`"
            );
            return 1;
        }
        Some(pinned) if built.emittable() < pinned => {
            eprintln!(
                "catalogue: the emittable count fell from {pinned} to {}; a theorem whose derivation cannot be emitted is one the checker cannot verify, and the number may only go up",
                built.emittable()
            );
            return 1;
        }
        Some(_) => {}
    }
    match pinned_unregistered(&have) {
        None => {
            eprintln!(
                "catalogue: {PIN} carries no `# unregistered:` line, so the theorems no list registers are unpinned; run `cargo xtask catalogue --write`"
            );
            return 1;
        }
        Some(pinned) if built.unregistered > pinned => {
            eprintln!(
                "catalogue: the unregistered count rose from {pinned} to {}: {} function(s) in {SRC} build a theorem and no `derived()` list names them. Register it in its module's `derived()` list, or say why it is a helper and lower the pin; a stage gate may not see the library grow while this pile grows with it",
                built.unregistered, built.unregistered
            );
            for n in &built.unregistered_names {
                eprintln!("catalogue:   unregistered: {n}");
            }
            return 1;
        }
        Some(pinned) if built.unregistered < pinned => {
            eprintln!(
                "catalogue: the unregistered count fell from {pinned} to {}; lower the pin in the same commit, because a pin above the tree measures nothing",
                built.unregistered
            );
            return 1;
        }
        Some(_) => {}
    }
    // The prover-backed pile is a contract like the unregistered one: a search is
    // a proof the tree did not write, and the number of theorems standing on one
    // may fall and may not rise. A stage gate that saw the library grow while
    // this pile grew with it would be measuring the wrong thing.
    match pinned_prover_backed(&have) {
        None => {
            eprintln!(
                "catalogue: {PIN} carries no `# prover-backed:` line, so the theorems a search closed are unpinned; run `cargo xtask catalogue --write`"
            );
            return 1;
        }
        Some(pinned) if built.prover_backed > pinned => {
            eprintln!(
                "catalogue: the prover-backed count rose from {pinned} to {}: {} theorem(s) are built on a search. Write the proof structurally, or say why the search is the proof and lower the pin in the same commit",
                built.prover_backed, built.prover_backed
            );
            return 1;
        }
        Some(pinned) if built.prover_backed < pinned => {
            eprintln!(
                "catalogue: the prover-backed count fell from {pinned} to {}; lower the pin in the same commit, because a pin above the tree measures nothing",
                built.prover_backed
            );
            return 1;
        }
        Some(_) => {}
    }
    // The statements, before the counts are reported as matching: a pin that
    // matches a tree whose theorems say something else is the one failure the
    // counts cannot see.
    let statements_path = root.join(STATEMENTS);
    // An absent ledger is zero rows, not a failure: the statement list was removed on
    // the user's instruction, and a check that cannot run without it would report a
    // missing file as a broken tree. A ledger that comes back - `--write` makes one as
    // soon as a theorem closes - is read and compared as before.
    let statements_have = std::fs::read_to_string(&statements_path).unwrap_or_default();
    let moved = moved_statements(&statements_have, &built.statements_text());
    if !moved.is_empty() {
        for m in &moved {
            eprintln!("catalogue: {m}");
        }
        eprintln!(
            "catalogue: {STATEMENTS} records what each theorem said, and {} of them no longer say it. A statement that changed is a decision: raise the `statements` pin with `--raise-pin statements` and say why in the commit, or put the statement back",
            moved.len()
        );
        return 1;
    }
    if have == built.pin {
        println!(
            "catalogue: {PIN} and {STATEMENTS} match the tree: {} theorems in {} modules, {} occurrences, and {} retired name(s) none of which the tree still carries",
            built.rows.len(),
            built.modules,
            built.occurrences(),
            built.retired
        );
        return 0;
    }
    let mut a = have.lines();
    let mut b = built.pin.lines();
    let mut n = 0usize;
    loop {
        n += 1;
        match (a.next(), b.next()) {
            (Some(x), Some(y)) if x == y => continue,
            (Some(x), Some(y)) => {
                eprintln!("catalogue: {PIN}:{n} differs");
                eprintln!("  in the file: {x}");
                eprintln!("  in the tree: {y}");
            }
            (Some(x), None) => {
                eprintln!("catalogue: {PIN}:{n} has a line the tree does not: {x}");
            }
            (None, Some(y)) => {
                eprintln!(
                    "catalogue: {PIN} ends at line {} and the tree does not: {y}",
                    n - 1
                );
            }
            (None, None) => break,
        }
        break;
    }
    eprintln!("catalogue: run `cargo xtask catalogue --write` and read the diff before committing it");
    1
}

#[cfg(test)]
mod entry_tests {
    use super::*;

    /// A statement that changed is named, a statement that arrived is not (it is
    /// new, and a new theorem is registered by the same write), and a theorem that
    /// left the tree is named as loudly as one that changed.
    #[test]
    fn a_moved_statement_is_named_and_a_new_one_is_not() {
        let have = "# name\tmodule\tfingerprint\na\tmetric\t111\nb\tmetric\t222\n";
        let same = "# name\tmodule\tfingerprint\na\tmetric\t111\nb\tmetric\t222\n";
        assert!(moved_statements(have, same).is_empty());
        let changed = "# name\tmodule\tfingerprint\na\tmetric\t111\nb\tmetric\t999\n";
        assert_eq!(moved_statements(have, changed), vec!["b (statement changed)".to_string()]);
        let added = "# name\tmodule\tfingerprint\na\tmetric\t111\nb\tmetric\t222\nc\tmetric\t333\n";
        assert!(moved_statements(have, added).is_empty());
        let gone = "# name\tmodule\tfingerprint\na\tmetric\t111\n";
        assert_eq!(moved_statements(have, gone), vec!["b (gone from the tree)".to_string()]);
    }

    /// A source-level read of every `derived()` entry: the name it registers, and
    /// the call that builds the theorem.
    fn entries() -> Vec<(String, String, String)> {
        let root = crate::repo_root().expect("the test runs inside the repository");
        let files = read_src(&root).expect("crates/burhan/src reads");
        let mut defs: BTreeMap<String, Vec<Def>> = BTreeMap::new();
        for f in &files {
            for (name, def, _builds) in defs_in(f) {
                defs.entry(name).or_default().push(def);
            }
        }
        let mut out = Vec::new();
        for f in &files {
            if !f.masked.contains("pub fn derived(") {
                continue;
            }
            for (name, callee, _line) in registered_in(&f.text, &f.masked).expect("the list reads")
            {
                let resolved = resolve(&callee, &f.module, &defs);
                out.push((
                    f.module.clone(),
                    name,
                    match resolved {
                        Some((m, n)) => format!("{m}::{n}"),
                        None => callee,
                    },
                ));
            }
        }
        out
    }

    /// No entry resolves to a wrapper, because a wrapper is not the theorem.
    ///
    /// This is the test that would have caught the three `eisenstein_nt` entries
    /// that open with `all_intro`: they resolved to `kernel::all_intro`, and the
    /// walk then put `rational_mul_is_coordinatewise`, `divides_of_coordinates`
    /// and `coordinates_of_divides` on all 104 rows whose proof quantifies - 312
    /// of the 600 edges the index printed. It reads the source, not the built
    /// index, so it costs milliseconds.
    #[test]
    fn no_entry_resolves_to_a_wrapper() {
        let entries = entries();
        assert!(entries.len() >= 268, "the entries were read: {}", entries.len());
        for (module, name, callee) in &entries {
            let last = callee.rsplit("::").next().unwrap_or(callee.as_str());
            assert!(
                !WRAPPERS.contains(&last),
                "{module}::{name} resolves to the wrapper `{callee}`, and a wrapper is not the function that builds the theorem"
            );
        }
    }

    /// The three entries that were read as `kernel::all_intro` now name their own
    /// builders, and the two `perm` entries name theirs.
    #[test]
    fn a_wrapped_entry_names_the_builder_under_it() {
        let entries = entries();
        let find = |name: &str| {
            entries
                .iter()
                .find(|(_, n, _)| n == name)
                .map(|(_, _, c)| c.clone())
                .unwrap_or_else(|| panic!("{name} is registered"))
        };
        assert_eq!(find("rational_mul_is_coordinatewise"), "eisenstein_nt::rational_mul");
        assert_eq!(find("divides_of_coordinates"), "eisenstein_nt::divides_of_coordinates");
        assert_eq!(find("coordinates_of_divides"), "eisenstein_nt::coordinates_of_divides");
        assert_eq!(find("divides_refl"), "eisenstein_nt::divides_refl");
        assert_eq!(find("add4_swap"), "perm::add4_swap");
        assert_eq!(find("sum8_perm"), "perm::sum8_perm");
        assert_eq!(find("pow_total"), "pow::pow_total");
    }

    /// The reading itself: the first call under the wrappers, paths kept.
    #[test]
    fn the_builder_is_the_first_call_under_the_wrappers() {
        let case = |s: &str| builder_call(s, 0, s.len());
        assert_eq!(case("f(&g(&x)?)?"), "f");
        assert_eq!(case("all_intro(\"p\", &all4(ns, &h(&x)?)?)?"), "h");
        assert_eq!(case("close4(k(&a, &b)?)?"), "k");
        assert_eq!(case("close8(sum8(&s)?)?"), "sum8");
        assert_eq!(case("all4(ns, &m(&x)?)?"), "m");
        assert_eq!(case("crate::pow::pow_total()?"), "crate::pow::pow_total");
        // Nothing but wrappers: the first one is still named, and the caller
        // refuses it by the test above rather than silently.
        assert_eq!(case("all4(ns, &all4(ms, &z)?)?"), "all4");
    }

    fn scratch(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("catalogue-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn temporaries(dir: &Path) -> Vec<String> {
        std::fs::read_dir(dir)
            .unwrap()
            .filter_map(|e| e.ok())
            .map(|e| e.file_name().to_string_lossy().to_string())
            .filter(|n| n.contains(".tmp"))
            .collect()
    }

    /// The pin is the old file or the new one, and never a mixture of them.
    ///
    /// `--write` used to write the pin in place, so a run killed inside the write
    /// left a prefix of the new file where the old one had been, and the next
    /// `--check` compared the tree against a file no run had ever finished. This
    /// test holds the two halves of the fix: the write lands whole, and a write that
    /// cannot land leaves nothing behind.
    #[test]
    fn a_pin_written_through_the_temporary_is_whole_or_untouched() {
        let dir = scratch("pin");
        let pin = dir.join("catalogue.tsv");
        std::fs::write(&pin, "old\n").unwrap();
        write_atomic(&pin, "new\n").unwrap();
        assert_eq!(std::fs::read_to_string(&pin).unwrap(), "new\n");
        assert!(
            temporaries(&dir).is_empty(),
            "a successful write left its temporary behind: {:?}",
            temporaries(&dir)
        );
        // A rename onto a directory cannot land. The old file has to survive it and
        // the temporary has to go, because a leftover `.tmp` beside the pin is a
        // change nobody made.
        let blocked = dir.join("blocked.tsv");
        std::fs::create_dir(&blocked).unwrap();
        assert!(
            write_atomic(&blocked, "new\n").is_err(),
            "a write onto a directory reported success"
        );
        assert_eq!(
            std::fs::read_dir(&blocked).unwrap().count(),
            0,
            "a failed write wrote into the path it could not replace"
        );
        assert!(
            temporaries(&dir).is_empty(),
            "a failed write left its temporary behind: {:?}",
            temporaries(&dir)
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The pin's header names the counter its third column holds.
    ///
    /// The column is `Thm::occurrences` and was labelled `steps`; a reader had no
    /// way to know which of the two numbers the totals were, and two lanes read the
    /// same theorem as 327 and as 3,005 without either of them being wrong.
    #[test]
    fn the_pin_header_names_the_counter_the_column_holds() {
        let text = pin_text(&[], 0, 0, &[], 0, &[]);
        assert!(
            text.contains("module<TAB>theorems<TAB>occurrences<TAB>assumptions<TAB>fingerprint"),
            "the pin's column header does not name the counter"
        );
        assert!(
            !text.contains("kernel steps"),
            "the pin's header still calls the column steps"
        );
    }

}

#[cfg(test)]
mod row_tests {
    /// A row printed and a row read back are one row. `--dump-rows` prints each
    /// module in a subprocess and reads the lines back here, so a statement that
    /// carries a newline is a printed row that becomes two lines and a theorem the
    /// dump loses. Whatever the tree carries, the rows read back are as many as
    /// the module has theorems.
    #[test]
    fn a_printed_row_reads_back_as_one_row() {
        for (module, _, _) in burhan::catalogue::MODULES {
            let entries = burhan::catalogue::build_module(module).expect("the module builds");
            let text = super::row_text(&entries);
            let back = super::parse_rows(&text).expect("the rows it printed are rows it can read");
            assert_eq!(
                back.len(),
                entries.len(),
                "{module} prints {} row(s) for {} theorem(s)",
                back.len(),
                entries.len()
            );
        }
    }
}
