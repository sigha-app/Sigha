//! `provenance`: the three lines an entry carries about where it came from.
//!
//! The library entered the tree in one commit, so nothing records how long a proof took to
//! find, and the `steps=` a state line carries is the cost on *today's* library. Those are
//! two different numbers, and without the second one written down the first one silently
//! becomes a today number - which is what happened to every entry older than this tool.
//!
//! Three lines go after `state:`, and each one is measured, never typed:
//!
//! ```text
//! born: <short sha> <date>
//! cost_at_birth: steps=<n> aux=<n> witness=<n>
//! lib: entries=<n> hash=<first 12 hex of the library's sha256 at birth>
//! ```
//!
//! `born` is the commit whose diff first added the entry's `=== name` line, read from git.
//! `cost_at_birth` is the entry measured **as it was in that commit**, by taking the
//! library file from that commit and running the entry's script. `lib` is the size and the
//! digest of that same file, so the denominator travels with the cost: the return on a
//! proof is `steps_at_birth / lib.entries`, and a numerator without its denominator is not
//! a measurement.
//!
//! Two things this tool does not write, because it cannot measure them:
//!
//! - `kind: target | support` is the author's intent. Nothing in the tree derives it, so a
//!   tool that filled it in would be inventing a fact about why a proof exists. The tool
//!   reports how many entries say `kind: unrecorded` instead, and that count is the work.
//! - `search: nodes= attempts= failed=` needs the search that found the proof to count its
//!   own nodes. No search program writes entries in this tree - they are written by hand -
//!   so there is no counter to read, and a number here would be a guess with a field name.
//!
//! There is no `--check`. Measuring an entry means running its script at its birth commit,
//! so a check would run every entry twice on every push to report a file that only changes
//! when an entry moves. `provenance` without `--write` is the same measurement and prints
//! what it would write.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

/// The library file, from the repository root.
const LIBRARY: &str = "crates/burhan/library.proofs";

/// What one entry's birth says about it.
struct Birth {
    sha: String,
    date: String,
    steps: usize,
    aux: usize,
    witness: usize,
    entries: usize,
    hash: String,
}

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !out.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).to_string())
}

/// The commit that first added `=== <name>` to the library, newest first from git and then
/// taken from the end: `-S` reports every commit where the count of the string changed, and
/// the first of those in `git log` order is the most recent.
fn birth_commit(root: &Path, name: &str) -> Result<Option<(String, String)>, String> {
    let needle = format!("=== {name}");
    let log = git(root, &["log", "--format=%H %ad", "--date=short", "-S", &needle, "--", LIBRARY])?;
    let line = match log.lines().last() {
        Some(line) => line.trim().to_string(),
        None => return Ok(None),
    };
    let mut parts = line.split_whitespace();
    let sha = parts.next().unwrap_or("").to_string();
    let date = parts.next().unwrap_or("").to_string();
    if sha.is_empty() {
        return Ok(None);
    }
    Ok(Some((sha, date)))
}

/// The library file as it was in a commit.
fn library_at(root: &Path, sha: &str) -> Result<String, String> {
    git(root, &["show", &format!("{sha}:{LIBRARY}")])
}

/// The text of one entry in a library: from its `=== name` line to the next entry.
fn entry_in(library: &str, name: &str) -> Option<String> {
    let start = library.split("=== ").find(|e| {
        e.starts_with(name)
            && e[name.len()..].starts_with('\n') || e.starts_with(&format!("{name}\r\n"))
    })?;
    Some(start.to_string())
}

/// The script of an entry: its body without the header lines the interpreter never sees.
fn script_of(entry: &str) -> String {
    entry
        .lines()
        .skip(1)
        .filter(|l| {
            !l.starts_with("source: ")
                && !l.starts_with("state: ")
                && !l.starts_with("why: ")
                && !l.starts_with("layer: ")
                && !l.starts_with("born: ")
                && !l.starts_with("cost_at_birth: ")
                && !l.starts_with("lib: ")
                && !l.starts_with("kind: ")
                && !l.starts_with("search: ")
                && !l.starts_with("recost: ")
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

fn count_entries(library: &str) -> usize {
    library.lines().filter(|l| l.starts_with("=== ")).count()
}

fn hex12(bytes: &[u8]) -> String {
    rutrix_hash::sha2::sha256(bytes).iter().take(6).map(|b| format!("{b:02x}")).collect()
}

/// Measure the entry as it was at its birth commit.
fn measure_at_birth(root: &Path, name: &str, sha: &str) -> Result<(usize, usize, usize, usize, String), String> {
    let library = library_at(root, sha)?;
    let entry = entry_in(&library, name).ok_or_else(|| format!("{name}: not in the library at {sha}"))?;
    let script = script_of(&entry);
    let env = if burhan::library::layer_on(name) {
        burhan::kernel::Env::nat_with_layer()
    } else {
        burhan::kernel::Env::nat()
    };
    let theorem = burhan::kernel::run_script(&env, &script)
        .map_err(|e| format!("{name}: the entry at {sha} does not build: {e}"))?;
    let measured = theorem.measure_line();
    let number = |key: &str| -> Option<usize> {
        measured.split_whitespace().find_map(|w| w.strip_prefix(key).and_then(|v| v.parse().ok()))
    };
    let (Some(steps), Some(aux), Some(witness)) =
        (number("kernel_steps="), number("aux_vars="), number("witness_vars="))
    else {
        return Err(format!("{name}: the measurement `{measured}` at {sha} is not three numbers"));
    };
    Ok((steps, aux, witness, count_entries(&library), hex12(library.as_bytes())))
}

pub fn run(root: &Path, write: bool) -> i32 {
    let text = match std::fs::read_to_string(root.join(LIBRARY)) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("provenance: {LIBRARY}: {e}");
            return 1;
        }
    };
    let names: Vec<String> = text
        .lines()
        .filter_map(|l| l.strip_prefix("=== ").map(|n| n.trim().to_string()))
        .collect();
    // Which entries already declare their `kind`. Nothing derives it, so an entry without
    // one says `unrecorded`: the field is not known, and a tool that guessed would put a
    // fact about why a proof exists into a file that is otherwise measured.
    let mut kind: BTreeMap<String, Option<String>> = BTreeMap::new();
    {
        let mut current = String::new();
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("=== ") {
                current = rest.trim().to_string();
                kind.insert(current.clone(), None);
            } else if let Some(value) = line.strip_prefix("kind: ") {
                if !current.is_empty() {
                    kind.insert(current.clone(), Some(value.trim().to_string()));
                }
            }
        }
    }
    // `kind: unrecorded` is the honest value for an entry whose author never said which of
    // the two it is, so an entry that already says it is counted, not silently passed.
    let unrecorded = |name: &str| match kind.get(name) {
        None | Some(None) => true,
        Some(Some(value)) => value == "unrecorded",
    };
    let mut births: BTreeMap<String, Birth> = BTreeMap::new();
    let mut failed = 0;
    for name in &names {
        match birth_commit(root, name) {
            Ok(Some((sha, date))) => match measure_at_birth(root, name, &sha) {
                Ok((steps, aux, witness, entries, hash)) => {
                    births.insert(name.clone(), Birth { sha, date, steps, aux, witness, entries, hash });
                }
                Err(e) => {
                    eprintln!("provenance: {e}");
                    failed += 1;
                }
            },
            Ok(None) => {
                eprintln!("provenance: {name}: no commit adds this entry, so it has no birth");
                failed += 1;
            }
            Err(e) => {
                eprintln!("provenance: {e}");
                failed += 1;
            }
        }
    }
    println!("provenance: {} entries, {} with a birth measured", names.len(), births.len());
    if !write {
        for (name, b) in births.iter().take(5) {
            println!(
                "{name}: born {} {} cost_at_birth steps={} aux={} witness={} lib entries={} hash={}",
                b.sha, b.date, b.steps, b.aux, b.witness, b.entries, b.hash
            );
        }
        println!("provenance: nothing written (pass --write)");
        return if failed > 0 { 1 } else { 0 };
    }
    if failed > 0 {
        eprintln!("provenance: {failed} entries have no measurement, so nothing is written");
        return 1;
    }
    let mut out = String::with_capacity(text.len() + names.len() * 120);
    let mut name = String::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            name = rest.trim().to_string();
            out.push_str(line);
            out.push('\n');
            continue;
        }
        // The three measured lines are regenerated below. `kind: unrecorded` is too, but a
        // `kind:` an author wrote is not ours to drop: it is the one value here the tool
        // cannot derive, so it is kept exactly as written.
        if line.starts_with("born: ")
            || line.starts_with("cost_at_birth: ")
            || line.starts_with("lib: ")
            || line.trim_end() == "kind: unrecorded"
        {
            continue;
        }
        out.push_str(line);
        out.push('\n');
        if line.starts_with("state: ") {
            let Some(b) = births.get(&name) else { continue };
            out.push_str(&format!("born: {} {}\n", &b.sha[..12.min(b.sha.len())], b.date));
            out.push_str(&format!(
                "cost_at_birth: steps={} aux={} witness={}\n",
                b.steps, b.aux, b.witness
            ));
            out.push_str(&format!("lib: entries={} hash={}\n", b.entries, b.hash));
            if unrecorded(&name) {
                out.push_str("kind: unrecorded\n");
            }
        }
    }
    if let Err(e) = std::fs::write(root.join(LIBRARY), out) {
        eprintln!("provenance: {LIBRARY}: {e}");
        return 1;
    }
    let still = names.iter().filter(|n| unrecorded(n)).count();
    println!(
        "provenance: {} entries written; {still} of {} say `kind: unrecorded`",
        births.len(),
        names.len()
    );
    0
}
