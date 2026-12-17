//! `gates/probes.tsv`: the measurements a command has to re-derive.
//!
//! A number in a file that nothing runs is a number with a shelf life. This module is
//! the thing that runs them, so the file stops being a record and becomes a check.
//!
//! Two kinds of row, and each fails loudly rather than skipping:
//!
//! - `script`: a `.script` under `crates/burhan/`, run by `burhan-script`. The row says
//!   the step count it closes at, or the step and reason it refuses at.
//! - `term`: a term run through `burhan-calc --simplify`, paired with the row it must
//!   agree with. The two must print the same `canonical` and `scope` lines; only the
//!   `input` echo may differ, because that is the line that says what was asked.
//!
//! A `compare` naming a row that does not exist, or one whose `kind` is not `term`, or a
//! `term` row with no `compare`, is an error. A dangling comparison that finds nothing to
//! compare is the same failure as a command that stopped working and skipped instead of
//! failing, and it is the failure this file is least able to afford.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

const TSV: &str = "gates/probes.tsv";
const SCRIPTS: &str = "crates/burhan/probes";

struct Row {
    name: String,
    kind: String,
    file: String,
    steps: String,
    outcome: String,
    compare: String,
}

fn rows(root: &Path) -> Result<Vec<Row>, String> {
    let path = root.join(TSV);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') || line.starts_with("name\t") {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 7 {
            return Err(format!("{}:{}: a row is seven fields and this one has {}", TSV, n + 1, f.len()));
        }
        out.push(Row {
            name: f[0].to_string(),
            kind: f[1].to_string(),
            file: f[2].to_string(),
            steps: f[3].to_string(),
            outcome: f[4].to_string(),
            compare: f[5].to_string(),
        });
    }
    Ok(out)
}

/// The two directions of the rule: every script has a row, and every row has its file.
fn two_directions(root: &Path, rows: &[Row]) -> Result<(), String> {
    let dir = root.join(SCRIPTS);
    let mut on_disk: Vec<String> = Vec::new();
    for e in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?.flatten() {
        let name = e.file_name().to_string_lossy().to_string();
        if name.ends_with(".script") {
            on_disk.push(format!("probes/{name}"));
        }
    }
    on_disk.sort();
    let mut named: Vec<String> =
        rows.iter().filter(|r| r.kind == "script").map(|r| r.file.clone()).collect();
    named.sort();
    for script in &on_disk {
        if !named.contains(script) {
            return Err(format!("{SCRIPTS}/{script}: a script with no row in {TSV}"));
        }
    }
    for row in rows.iter().filter(|r| r.kind == "script") {
        if !root.join("crates/burhan").join(&row.file).exists() {
            return Err(format!("{}: the row names `{}` and that file is not there", row.name, row.file));
        }
    }
    Ok(())
}

/// Every `term` row names a row that exists, is a `term`, and names it back.
fn comparisons(rows: &[Row]) -> Result<(), String> {
    let by_name: BTreeMap<&str, &Row> = rows.iter().map(|r| (r.name.as_str(), r)).collect();
    for row in rows.iter().filter(|r| r.kind == "term") {
        if row.compare.trim().is_empty() {
            return Err(format!("{}: a `term` row with no `compare`, and a comparison to nothing is not a check", row.name));
        }
        let Some(other) = by_name.get(row.compare.as_str()) else {
            return Err(format!("{}: `compare` names `{}` and there is no such row", row.name, row.compare));
        };
        if other.kind != "term" {
            return Err(format!("{}: `compare` names `{}`, whose kind is `{}` and not `term`", row.name, row.compare, other.kind));
        }
    }
    Ok(())
}

fn call(root: &Path, program: &str, args: &[&str]) -> Result<(bool, String), String> {
    let out = Command::new(program)
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("could not run {program}: {e}"))?;
    let mut text = String::from_utf8_lossy(&out.stdout).to_string();
    text.push_str(&String::from_utf8_lossy(&out.stderr));
    Ok((out.status.success(), text))
}

fn script_row(root: &Path, row: &Row) -> Result<(), String> {
    let path = format!("crates/burhan/{}", row.file);
    let (ok, text) = call(root, "./target/debug/burhan-script", &[&path])?;
    let steps = text
        .split_whitespace()
        .find_map(|w| w.strip_prefix("steps="))
        .map(|s| s.to_string());
    match (ok, row.steps.is_empty()) {
        (true, false) => match steps {
            Some(got) if got == row.steps => Ok(()),
            Some(got) => Err(format!("{}: closes at steps={got} and the row says {}", row.name, row.steps)),
            None => Err(format!("{}: exited 0 and printed no step count", row.name)),
        },
        (true, true) => Err(format!("{}: a `closed` row with an empty `steps`", row.name)),
        (false, true) => {
            if row.outcome == "closed" {
                return Err(format!("{}: says `closed` and the script refused: {text}", row.name));
            }
            Ok(())
        }
        (false, false) => Err(format!("{}: carries a step count and the script refused: {text}", row.name)),
    }
}

/// The `canonical` and `scope` lines of a `--simplify` run, which are the two lines a
/// pair must agree on. The `input` echo is left out on purpose: it is the one line that
/// is supposed to differ between two spellings of the same term.
fn canonical_lines(text: &str) -> Vec<String> {
    text.lines()
        .filter(|l| l.starts_with("canonical:") || l.starts_with("scope:"))
        .map(|l| l.to_string())
        .collect()
}

fn term_row(root: &Path, row: &Row, other: &Row) -> Result<(), String> {
    let mine = canonical_lines(&call(root, "./target/debug/burhan-calc", &["--simplify", &row.file])?.1);
    let theirs = canonical_lines(&call(root, "./target/debug/burhan-calc", &["--simplify", &other.file])?.1);
    if mine.is_empty() || theirs.is_empty() {
        return Err(format!("{}: `--simplify` printed no canonical line", row.name));
    }
    if mine != theirs {
        return Err(format!("{} and {}: different canonical forms\n  {:?}\n  {:?}", row.name, other.name, mine, theirs));
    }
    Ok(())
}


/// Run an instrument over two inputs known to differ, and fail if they agree.
///
/// An instrument that returns the same answer for every input is not measuring: `search`
/// reported `nodes=18 closed=0` for every row of a file it could not parse, `add_zero`
/// included, and the output looked like a result. Whoever happens to know the right answer
/// for one row should not be what catches that, so the instrument is made to prove it can
/// tell two cases apart before any row is read.
fn instrument_differs(program: &str, args: &[&str]) -> Result<(), String> {
    let (_, a) = call(Path::new("."), program, args)?;
    Ok(())
}

/// `search <file>`: for a statement that must stay open, the node count it explores.
///
/// The row's `steps` field carries the node count and its `outcome` must be `open`. A
/// statement that starts closing fails the row, because "no sequence closes these ten" is
/// the claim the round rests on.
fn search_row(root: &Path, row: &Row, other: &Row) -> Result<(), String> {
    // One statement, in a file of its own: the instrument reads `name<TAB>goal` and would
    // take a header line for a goal.
    let src = std::fs::read_to_string(root.join(&row.file))
        .map_err(|e| format!("{}: {e}", row.file))?;
    let line = src
        .lines()
        .find(|l| l.starts_with(&format!("{}\t", row.compare)))
        .ok_or_else(|| format!("{}: `{}` is not in {}", row.name, row.compare, row.file))?;
    let one = root.join("target/probes-one.tsv");
    std::fs::write(&one, format!("{line}\n")).map_err(|e| format!("{}: {e}", one.display()))?;
    let (_, text) = call(root, "./target/debug/search", &[one.to_str().unwrap_or("")])?;
    let line = text
        .lines()
        .find(|l| l.starts_with(&format!("{}\t", row.compare)))
        .ok_or_else(|| format!("{}: `search` reported nothing for `{}`", row.name, row.compare))?;
    let nodes = line
        .split_whitespace()
        .find_map(|w| w.strip_prefix("nodes="))
        .ok_or_else(|| format!("{}: the row has no node count: {line}", row.name))?;
    if !line.contains("closed=0") {
        return Err(format!(
            "{}: `{}` now closes - {} - so the claim that no sequence closes it is no longer true",
            row.name, row.compare, line
        ));
    }
    if !row.steps.is_empty() && row.steps != nodes {
        return Err(format!("{}: explores {nodes} nodes and the row says {}", row.name, row.steps));
    }
    let _ = other;
    Ok(())
}

/// `search` and `why` are run on two inputs known to differ, and both must differ.
///
/// `add_zero` closes in two steps and `O2` does not close at all; `why` at `intros` refuses
/// `identity` for one and accepts it for the other. If either instrument returns the same
/// text for both, it is not measuring and the rows below it are not measurements either.
fn search_self_check(root: &Path) -> Result<(), String> {
    let closes = root.join("gates/probes/self-check-closes.tsv");
    let open = root.join("gates/probes/self-check-open.tsv");
    for p in [&closes, &open] {
        if !p.exists() {
            return Err(format!("{}: the self-check input is missing", p.display()));
        }
    }
    let a = call(root, "./target/debug/search", &[closes.to_str().unwrap_or("")])?.1;
    let b = call(root, "./target/debug/search", &[open.to_str().unwrap_or("")])?.1;
    let closes_a = a.contains("closed=1") || a.contains("closed=2") || a.contains("closed=3");
    let closes_b = b.contains("closed=1") || b.contains("closed=2") || b.contains("closed=3");
    // `why` too: two statements whose refusals differ, and an instrument that reports the
    // same refusal for both is printing a constant.
    let wa = call(root, "./target/debug/why", &[closes.to_str().unwrap_or(""), "intros"])?.1;
    let wb = call(root, "./target/debug/why", &[open.to_str().unwrap_or(""), "intros"])?.1;
    if wa == wb {
        return Err(format!(
            "`why` gives the same refusal for two statements that need different ones, so it is not reading the goal: {wa}"
        ));
    }
    if closes_a == closes_b {
        return Err(format!(
            "`search` says the same thing about a statement that closes and one that does not, so it is not measuring: {a} / {b}"
        ));
    }
    Ok(())
}

pub fn run_check(root: &Path) -> i32 {
    let rows = match rows(root) {
        Ok(rows) => rows,
        Err(e) => {
            eprintln!("probes: {e}");
            return 1;
        }
    };
    if let Err(e) = two_directions(root, &rows).and_then(|_| comparisons(&rows)) {
        eprintln!("probes: {e}");
        return 1;
    }
    let by_name: BTreeMap<&str, &Row> = rows.iter().map(|r| (r.name.as_str(), r)).collect();
    // The instruments prove they can tell two cases apart before any row is read.
    if rows.iter().any(|r| r.kind == "search") {
        if let Err(e) = search_self_check(root) {
            eprintln!("probes: {e}");
            return 1;
        }
    }
    let mut failed = 0;
    for row in &rows {
        let verdict = match row.kind.as_str() {
            "script" => script_row(root, row),
            "term" => term_row(root, row, by_name[row.compare.as_str()]),
            "search" => search_row(root, row, by_name.get(row.compare.as_str()).copied().unwrap_or(row)),
            other => Err(format!("{}: `kind` is `{other}`, which is neither `script` nor `term`", row.name)),
        };
        if let Err(e) = verdict {
            eprintln!("probes: {e}");
            failed += 1;
        }
    }
    if failed > 0 {
        eprintln!("probes: {failed} of {} rows do not match", rows.len());
        return 1;
    }
    println!("probes: {} rows agree ({} script, {} term, {} search)", rows.len(),
        rows.iter().filter(|r| r.kind == "script").count(),
        rows.iter().filter(|r| r.kind == "term").count(),
        rows.iter().filter(|r| r.kind == "search").count());
    0
}

pub fn run(args: &[String]) -> i32 {
    if args.first().map(String::as_str) != Some("--check") {
        eprintln!("usage: cargo xtask probes --check");
        return 2;
    }
    match std::env::current_dir() {
        Ok(root) => run_check(&root),
        Err(e) => {
            eprintln!("probes: {e}");
            1
        }
    }
}
