//! `gates/probes.tsv`: the measurements a command has to re-derive.
//!
//! A number in a file that nothing runs is a number with a shelf life. This module is
//! the thing that runs them, so the file stops being a record and becomes a check.
//!
//! Three kinds of row, and each fails loudly rather than skipping:
//!
//! - `script`: a `.script` under `crates/burhan/`, run by `burhan-script`. The row says
//!   the step count it closes at, or the step and reason it refuses at.
//! - `refused`: a script carried in the row itself, with newlines written `\n`, run by
//!   `burhan-script`, which MUST refuse. The row says the step and the reason. A row
//!   that closes fails, and that is the point: this is the only kind that catches a
//!   sentence which is provable because it is vacuous, and a `script` row cannot express
//!   it, because a `script` row that closed would read as a success.
//! - `term`: a term run through `burhan-calc --simplify`, paired with the row it must
//!   agree with. The two must print the same `canonical` and `scope` lines; only the
//!   `input` echo may differ, because that is the line that says what was asked.
//! - `goal`: a statement read with `burhan::script::parse_goal`, which is the grammar a
//!   `goal:` line is read with, paired with the row it must agree with. The two must
//!   read to the same proposition. `--simplify` refuses a proposition, so before this
//!   row existed nothing in this file measured the goal grammar: `exists x. a = x /\ b = x`
//!   and `exists x. (a = x /\ b = x)` were two propositions, one with the name bound and
//!   one with it free, and no row could see it.
//! - `differ`: the same reading as `goal`, with the verdict the other way up: the two
//!   statements must NOT read as the same proposition. Agreement alone is what a parser
//!   that has stopped distinguishing anything also produces, so a table of agreeing rows
//!   cannot see a grammar that swallows a `+ e` into the difference before it. `-` binds
//!   like `+`, which is what keeps `c - d + e` and `c - (d + e)` apart, and this is the
//!   only kind that goes red when they stop being apart.
//! - `consumer`: a script carried in the row, run by `burhan-script`, which MUST close.
//!   The row says the step count it closes at. It is the other half of a `script` row:
//!   that one says an entry proves its own statement, and this one says a proof can cite
//!   it and use it. An entry that closes alone and cannot be cited in the shape a proof
//!   reaches for is an entry nobody can build on, and every row here was green on
//!   19 December while a script that cited `dvd_dec` and reached for `imp_elim` stopped
//!   on a disjunction - the entry is a `\/`, so the step that uses it is `or_elim`.
//!
//!   A `consumer` row measures the one shape it records and not every shape a proof can
//!   cite in: the citation is written the way a proof reaches for the entry, and an entry
//!   with a second useful shape needs a second row. The shapes covered today are three -
//!   `cite` then `assumption` when the statement is the goal, `cite` then the binders then
//!   `or_elim` when the top is a disjunction, and `cite` then the binders then `elim` when
//!   the top is an arrow. A row here says "this citation works", never "every citation
//!   works", and reading it the other way is how a green file stops meaning anything.
//!
//! A `compare` naming a row that does not exist, or one whose `kind` is not the row's
//! own, or a `term` or `goal` row with no `compare`, is an error. A dangling comparison that finds nothing to
//! compare is the same failure as a command that stopped working and skipped instead of
//! failing, and it is the failure this file is least able to afford.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

const TSV: &str = "gates/probes.tsv";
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

/// The two directions of the rule, against the library: every entry has a row, and
/// every row names an entry.
///
/// The proofs live in one file now, so the check reads `library.proofs` rather than
/// listing a directory: an entry with no row is a proof nothing measures, and a row
/// naming an entry that is not there is a row about nothing.
fn two_directions(root: &Path, rows: &[Row]) -> Result<(), String> {
    let path = root.join("crates/burhan/library.proofs");
    let text = std::fs::read_to_string(&path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let mut entries: Vec<String> = text
        .lines()
        .filter_map(|l| l.strip_prefix("=== ").map(|n| n.trim().to_string()))
        .collect();
    entries.sort();
    let mut named: Vec<String> = rows
        .iter()
        .filter(|r| r.kind == "script")
        .map(|r| {
            let base = r.file.rsplit('/').next().unwrap_or(&r.file);
            base.rsplit_once('.').map(|(a, _)| a).unwrap_or(base).to_string()
        })
        .collect();
    named.sort();
    named.dedup();
    for entry in &entries {
        if !named.contains(entry) {
            return Err(format!("library entry `{entry}`: a proof with no row in {TSV}"));
        }
    }
    for name in &named {
        if !entries.contains(name) {
            return Err(format!("a row names `{name}` and the library has no such entry"));
        }
    }
    Ok(())
}

/// Every `term` and `goal` row names a row that exists, is of its own kind, and names it
/// back.
fn comparisons(rows: &[Row]) -> Result<(), String> {
    let by_name: BTreeMap<&str, &Row> = rows.iter().map(|r| (r.name.as_str(), r)).collect();
    for row in rows.iter().filter(|r| r.kind == "term" || r.kind == "goal" || r.kind == "differ") {
        if row.compare.trim().is_empty() {
            return Err(format!("{}: a `{}` row with no `compare`, and a comparison to nothing is not a check", row.name, row.kind));
        }
        let Some(other) = by_name.get(row.compare.as_str()) else {
            return Err(format!("{}: `compare` names `{}` and there is no such row", row.name, row.compare));
        };
        if other.kind != row.kind {
            return Err(format!("{}: `compare` names `{}`, whose kind is `{}` and not `{}`", row.name, row.compare, other.kind, row.kind));
        }
    }
    Ok(())
}

fn call(root: &Path, program: &str, args: &[&str]) -> Result<(bool, String), String> {
    let out = Command::new(program)
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| {
            if e.kind() == std::io::ErrorKind::NotFound {
                format!(
                    "{program} is not built: run `cargo build --workspace --bins` first - this check runs the binaries and does not build them"
                )
            } else {
                format!("could not run {program}: {e}")
            }
        })?;
    let mut text = String::from_utf8_lossy(&out.stdout).to_string();
    text.push_str(&String::from_utf8_lossy(&out.stderr));
    Ok((out.status.success(), text))
}

/// The library, read once for the whole run.
///
/// Every row used to read `crates/burhan/library.proofs` - 787 KB - for its own text,
/// again for its `state:` line, and again for its `why:` line, and the ratchet file
/// again on top: 604 rows, three reads of the library and one of the ratchet, about
/// 1.4 GB of reading and splitting for a file that does not change while the check
/// runs. It is read once here, and the four readers below take what they need from
/// this one copy. Measured on 20 December 2026 on `5d0fa5cb`: probes --check 43 s
/// before, and the same 653 rows in the same order after.
struct Library {
    texts: BTreeMap<String, String>,
    states: BTreeMap<String, (usize, usize, Option<usize>)>,
    why: std::collections::BTreeSet<String>,
    ratchet: BTreeMap<String, (usize, usize, String)>,
}

fn library(root: &Path) -> &'static Library {
    static ONCE: std::sync::OnceLock<Library> = std::sync::OnceLock::new();
    ONCE.get_or_init(|| {
        let mut lib = Library {
            texts: BTreeMap::new(),
            states: BTreeMap::new(),
            why: std::collections::BTreeSet::new(),
            ratchet: BTreeMap::new(),
        };
        let path = root.join("crates/burhan/library.proofs");
        if let Ok(text) = std::fs::read_to_string(&path) {
            let mut name: Option<String> = None;
            let mut body = String::new();
            let flush = |lib: &mut Library, name: &Option<String>, body: &mut String| {
                if let Some(n) = name {
                    let kept = std::mem::take(body);
                    lib.texts.insert(n.clone(), kept);
                }
            };
            for line in text.lines() {
                if let Some(rest) = line.strip_prefix("=== ") {
                    flush(&mut lib, &name, &mut body);
                    name = Some(rest.trim().to_string());
                    continue;
                }
                let Some(n) = name.clone() else { continue };
                if let Some(rest) = line.strip_prefix("state: ") {
                    let steps = rest
                        .split_whitespace()
                        .find_map(|w| w.strip_prefix("steps="))
                        .and_then(|v| v.parse().ok());
                    let aux = rest
                        .split_whitespace()
                        .find_map(|w| w.strip_prefix("aux_vars="))
                        .and_then(|v| v.parse().ok());
                    // A STATE LINE WITHOUT `witness_vars=` STAYS `None` AND IS NEVER
                    // READ AS ZERO. A default would let the column look measured when
                    // nothing measured it, and the refusal belongs where the row is
                    // compared, because that is the place that can name the row.
                    let witness = rest
                        .split_whitespace()
                        .find_map(|w| w.strip_prefix("witness_vars="))
                        .and_then(|v| v.parse().ok());
                    if let (Some(steps), Some(aux)) = (steps, aux) {
                        lib.states.insert(n.clone(), (steps, aux, witness));
                    }
                    continue;
                }
                if line.starts_with("why: ") {
                    lib.why.insert(n.clone());
                    continue;
                }
                if burhan::library::is_header_line(line) {
                    continue;
                }
                body.push_str(line);
                body.push('\n');
            }
            flush(&mut lib, &name, &mut body);
        }
        if let Ok(text) = std::fs::read_to_string(root.join(RATCHET)) {
            for line in text.lines() {
                if line.trim().is_empty() || line.starts_with('#') {
                    continue;
                }
                let f: Vec<&str> = line.split('\t').collect();
                if f.len() < 4 {
                    continue;
                }
                let (Ok(aux), Ok(steps)) = (f[1].trim().parse(), f[2].trim().parse()) else {
                    continue;
                };
                lib.ratchet
                    .insert(f[0].trim().to_string(), (aux, steps, f[3].trim().to_string()));
            }
        }
        lib
    })
}

/// The text of one library entry: from its `=== <name>` line to the next entry.
///
/// The proofs live in one file, `crates/burhan/library.proofs`, and a row names an
/// entry rather than a path, so the gate reads the library instead of walking a
/// directory that no longer exists.
fn entry_text(root: &Path, name: &str) -> Result<String, String> {
    match library(root).texts.get(name) {
        Some(text) if !text.is_empty() => Ok(text.clone()),
        _ => Err(format!("no entry `{name}` in the library")),
    }
}

/// Whether the entry carries its `why:` line, which is the mark of a re-proof.
///
/// The line is a header beside `source:` and `state:`: the interpreter never sees
/// it, and the ratchet reads it from the library text rather than from the script.
fn entry_has_why(root: &Path, name: &str) -> bool {
    library(root).why.contains(name)
}

/// The `aux_vars` ratchet: the numbers an entry carried when the re-proof job
/// started, and the reason it cannot go lower when it cannot.
///
/// A row that carries a `why:` line has been re-proved, and a re-proof has to buy
/// something: `aux_vars` strictly lower than the baseline, and a step count that did
/// not rise. The fourth column is how an entry says, in one line, what forces the
/// auxiliary variable - and an entry with a reason is held to the step count only.
const RATCHET: &str = "gates/probes-ratchet.tsv";

/// `name -> (aux before, steps before, the reason it cannot go lower)`.
fn ratchet(root: &Path) -> BTreeMap<String, (usize, usize, String)> {
    library(root).ratchet.clone()
}

/// The `state:` line an entry carries: the numbers the entry itself says it costs.
///
/// `entry_text` skips it, so the proof the walker runs and the record the reader sees
/// were two places that could disagree - `even_or_odd` said 23 steps and cost 27, and
/// `induction` said 8 and cost 7. This reads the line so the check can compare them.
fn entry_state(root: &Path, name: &str) -> Option<(usize, usize, Option<usize>)> {
    library(root).states.get(name).copied()
}

/// The entry's stated goal and the theorem its steps build, compared as `Prop`
/// values.
///
/// `burhan-script` prints a measurement, not a statement, so this runs the entry
/// again through the one walker and compares the two propositions. The walker
/// already refuses a theorem that is not the goal it parsed; this is the second
/// reading, from the library text rather than from the walk, so a walk that lost
/// its goal and a row that recorded the loss are both caught here.
fn check_statement(root: &Path, text: &str, name: &str, row_name: &str) -> Result<(), String> {
    let parsed = burhan::script::parse_text(text)
        .map_err(|e| format!("{row_name}: the entry does not parse: {e}"))?;
    // An entry that asked for the layer runs in the environment that holds it, the
    // same way `library-page` runs it. Every other entry runs in `Env::nat()`.
    let env = if burhan::library::layer_on(name) {
        burhan::kernel::Env::nat_with_layer()
    } else {
        burhan::kernel::Env::nat()
    };
    let theorem = burhan::kernel::run_script(&env, text)
        .map_err(|e| format!("{row_name}: the steps do not build a theorem: {e}"))?;
    // The entry's own `state:` line is a claim about the same proof, and it is the
    // one a reader sees: a line that says 23 steps for a proof that costs 27 is the
    // record disagreeing with the tree.
    if let Some((steps, aux, witness)) = entry_state(root, name) {
        let Some(witness) = witness else {
            return Err(format!(
                "{row_name}: the state line has no `witness_vars=`, so the column would read zero without being measured"
            ));
        };
        let measured = theorem.measure_line();
        let got_steps: usize = measured
            .split_whitespace()
            .find_map(|w| w.strip_prefix("kernel_steps="))
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);
        let got_aux: usize = measured
            .split_whitespace()
            .find_map(|w| w.strip_prefix("aux_vars="))
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);
        let got_witness: usize = measured
            .split_whitespace()
            .find_map(|w| w.strip_prefix("witness_vars="))
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);
        if (got_steps, got_aux, got_witness) != (steps, aux, witness) {
            return Err(format!(
                "{row_name}: the entry says steps={steps} aux_vars={aux} witness_vars={witness} and the proof costs steps={got_steps} aux_vars={got_aux} witness_vars={got_witness}"
            ));
        }
    }
    if theorem.concl() != &parsed.goal {
        return Err(format!(
            "{row_name}: states `{}` and builds `{}`",
            burhan::show::show(&parsed.goal),
            burhan::show::show(theorem.concl())
        ));
    }
    Ok(())
}

/// A row that must be refused.
///
/// The file is a script and the row says the step and the reason the kernel gives. A
/// script that closes here is the failure this kind exists for: a sentence that can be
/// proved may be proving nothing, and the unlinked covering was exactly that - it
/// closed, it cost steps, and it said nothing about the point. The reason is matched as
/// a fragment and not in full because the kernel prints the terms it refused, and those
/// move when a statement is respelled; the sentence that says why does not.
fn refused_row(root: &Path, row: &Row) -> Result<(), String> {
    // The script is in the row and not in a file: a `.script` on disk is a path that can
    // stop existing while the row keeps claiming what it checked, and the repo carries
    // code and not fixtures. Newlines are written `\n` because a row is one line.
    let text = row.file.replace("\\n", "\n");
    let tmp = std::env::temp_dir().join(format!("probe-refused-{}.script", row.name));
    std::fs::write(&tmp, &text).map_err(|e| format!("cannot write {tmp:?}: {e}"))?;
    let (_ok, out) = call(root, "./target/debug/burhan-script", &[&tmp.to_string_lossy()])?;
    if out.contains("kernel_steps=") {
        return Err(format!(
            "{}: the script CLOSED and the row says it must be refused - a sentence that can close is a sentence that may be vacuous",
            row.name
        ));
    }
    // A row with no reason measures nothing: the test below is a fragment match, and an
    // empty fragment is in every output. The reason is the whole of what the row says
    // about why the refusal happened, so it is required here, and the empty-step
    // exception under it is only for a row that names one.
    if row.outcome.trim().is_empty() {
        return Err(format!(
            "{}: a refused row with no reason measures nothing - the reason is matched as a fragment, and an empty fragment is in every output",
            row.name
        ));
    }
    // A row with an empty step column is a statement the reader refuses before the first
    // step: a goal that does not read has no step number to name, and leaving those
    // statements out of this file would leave the grammar's refusals unmeasured.
    if !row.steps.trim().is_empty() {
        // The kernel writes `step N (\`tactic\`)` when a tactic refused and `step N:` when
        // the refusal came from the rule underneath it, so both spellings are the step.
        let want_step = format!("step {} ", row.steps);
        let want_rule = format!("step {}:", row.steps);
        if !out.contains(&want_step) && !out.contains(&want_rule) {
            return Err(format!("{}: refused at a step other than {}: {out}", row.name, row.steps));
        }
    }
    if !out.contains(&row.outcome) {
        return Err(format!("{}: refused with a different reason than `{}`: {out}", row.name, row.outcome));
    }
    Ok(())
}

/// A row that must close: a proof that cites an entry and uses it.
///
/// The script is in the row and not in a file, the same way a `refused` row carries its
/// own: a `.script` on disk is a path that can stop existing while the row keeps claiming
/// what it checked. Newlines are written `\n` because a row is one line. What this catches
/// is the entry that proves its own statement and cannot be used: the citation is the
/// thing a consumer reaches for first, and the shape it reaches with is what the row
/// records.
fn consumer_row(root: &Path, row: &Row) -> Result<(), String> {
    let text = row.file.replace("\\n", "\n");
    let tmp = std::env::temp_dir().join(format!("probe-consumer-{}.script", row.name));
    std::fs::write(&tmp, &text).map_err(|e| format!("cannot write {tmp:?}: {e}"))?;
    let (ok, out) = call(root, "./target/debug/burhan-script", &[&tmp.to_string_lossy()])?;
    if !ok || !out.contains("kernel_steps=") {
        return Err(format!(
            "{}: the consumer does not close, and a row that says it does is a row about a citation nobody can write: {out}",
            row.name
        ));
    }
    let steps = out
        .split_whitespace()
        .find_map(|w| w.strip_prefix("kernel_steps="))
        .and_then(|v| v.parse::<usize>().ok())
        .ok_or_else(|| format!("{}: closed and printed no step count", row.name))?;
    match row.steps.trim().parse::<usize>() {
        Ok(want) if want == steps => Ok(()),
        Ok(want) => Err(format!("{}: the consumer closes at {steps} steps and the row says {want}", row.name)),
        Err(_) => Err(format!("{}: a `consumer` row carries the step count it closes at", row.name)),
    }
}

fn script_row(root: &Path, row: &Row) -> Result<(), String> {
    let name = row.file.rsplit('/').next().unwrap_or(&row.file);
    let name = name.rsplit_once('.').map(|(a, _)| a).unwrap_or(name);
    let text_of_entry = entry_text(root, name)?;
    let tmp = std::env::temp_dir().join(format!("probe-{name}.script"));
    std::fs::write(&tmp, &text_of_entry).map_err(|e| format!("cannot write {tmp:?}: {e}"))?;
    let path = tmp.to_string_lossy().to_string();
    // The entry's own header decides the environment: `layer: on` runs the binary
    // with `--layer`, and an entry without the line runs exactly as it always did.
    let (ok, text) = if burhan::library::layer_on(name) {
        call(root, "./target/debug/burhan-script", &["--layer", &path])?
    } else {
        call(root, "./target/debug/burhan-script", &[&path])?
    };
    let number = |key: &str| -> Option<usize> {
        text.split_whitespace()
            .find_map(|w| w.strip_prefix(key))
            .and_then(|v| v.parse().ok())
    };
    let steps = number("kernel_steps=").or_else(|| number("steps=")).map(|n| n.to_string());
    let aux = number("aux_vars=");
    match (ok, row.steps.is_empty()) {
        (true, false) => {
            // The statement first, and as a `Prop`: the steps say what the proof
            // cost and the state says it closed, and neither says what it proved.
            // `even_or_odd` closed at 23 steps on a theorem that was its own
            // induction step - the base proof was dropped by a split that
            // overwrote the split it was inside of - and every column in this row
            // agreed with the row. A number cannot stand in for the statement.
            check_statement(root, &text_of_entry, name, &row.name)?;
            match steps {
            Some(got) if got == row.steps => {
                // The row closes, so the ratchet has something to say about it when
                // the entry has been re-proved.
                let reproved = entry_has_why(root, name);
                if let (true, Some((aux_before, steps_before, reason))) =
                    (reproved, ratchet(root).get(name).cloned())
                {
                    let steps_now: usize = got.parse().unwrap_or(0);
                    let aux_now = aux.ok_or_else(|| {
                        format!("{}: a re-proved entry printed no aux_vars", row.name)
                    })?;
                    if steps_now > steps_before {
                        return Err(format!(
                            "{}: steps rose from {steps_before} to {steps_now} (aux_vars {aux_before} -> {aux_now}), and a re-proof may not cost more steps",
                            row.name
                        ));
                    }
                    // One proof per entry: the one that stays is the one with the
                    // lowest `aux_vars`, and a tie goes to the lower step count.
                    if aux_now >= aux_before && reason.is_empty() {
                        return Err(format!(
                            "{}: aux_vars is {aux_now} and was {aux_before} (steps {steps_before} -> {steps_now}), so the re-proof bought nothing and the entry records no reason why the auxiliary variable cannot go",
                            row.name
                        ));
                    }
                }
                Ok(())
            }
            Some(got) => Err(format!("{}: closes at steps={got} and the row says {}", row.name, row.steps)),
            None => Err(format!("{}: exited 0 and printed no step count", row.name)),
            }
        }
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

/// A `goal` row: a statement read with the goal grammar, paired with the row it must
/// agree with.
///
/// The comparison is on the `Prop` and not on the printed text: `show` writes a
/// conjunction with one pair of parentheses and a binder's body without them, so the
/// text that says `exists x. a = x /\ b = x` is also the text of the reading where the
/// conjunction is outside the binder. The value is what tells the two apart.
fn goal_row(row: &Row, other: &Row) -> Result<(), String> {
    let read = |r: &Row| {
        burhan::script::parse_goal(&r.file)
            .map_err(|error| format!("{}: the statement does not read: {error:?}", r.name))
    };
    let mine = read(row)?;
    let theirs = read(other)?;
    if mine != theirs {
        return Err(format!(
            "{} and {}: read as different propositions\n  {:?}\n  {:?}",
            row.name, other.name, mine, theirs
        ));
    }
    Ok(())
}

/// `differ`: two statements that must not read as the same proposition.
///
/// `goal` asserts agreement, and agreement is also what a grammar that reads everything
/// as one thing produces. This kind is the other direction: the pair is the two readings
/// that `-` binding like `+` keeps apart, so a parser that stops distinguishing them goes
/// red here and nowhere else.
fn differ_row(row: &Row, other: &Row) -> Result<(), String> {
    let read = |r: &Row| {
        burhan::script::parse_goal(&r.file)
            .map_err(|error| format!("{}: the statement does not read: {error:?}", r.name))
    };
    let mine = read(row)?;
    let theirs = read(other)?;
    if mine == theirs {
        return Err(format!(
            "{} and {}: read as the same proposition, and the two spellings are different ones\n  {:?}",
            row.name, other.name, mine
        ));
    }
    Ok(())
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
    // A `shortest` row says `depth=N,nodes=M,witness=NAME` in its step column, and it is
    // two searches on the same statement: the proof at the depth it was measured at, and
    // no proof one step shorter. One search alone cannot tell "nothing is this short"
    // from "this tool cannot say the witness", because an alphabet that cannot reach the
    // witness reports zero closures at every depth - so the second search is what makes
    // the first one a measurement, and the pair is the row.
    let spec = search_spec(&row.steps);
    let depth = spec.depth.unwrap_or(6);
    let mut args: Vec<String> = vec![one.to_str().unwrap_or("").to_string()];
    args.push("--depth".to_string());
    args.push(depth.to_string());
    if let Some(witness) = &spec.witness {
        args.push("--witness".to_string());
        args.push(witness.clone());
    }
    let borrowed: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
    let (_, text) = call(root, "./target/debug/search", &borrowed)?;
    let line = text
        .lines()
        .find(|l| l.starts_with(&format!("{}\t", row.compare)))
        .ok_or_else(|| format!("{}: `search` reported nothing for `{}`", row.name, row.compare))?;
    let nodes = line
        .split_whitespace()
        .find_map(|w| w.strip_prefix("nodes="))
        .ok_or_else(|| format!("{}: the row has no node count: {line}", row.name))?;
    let closes = line
        .split_whitespace()
        .find_map(|w| w.strip_prefix("closed="))
        .and_then(|c| c.parse::<usize>().ok())
        .ok_or_else(|| format!("{}: the row has no closure count: {line}", row.name))?;
    match row.outcome.as_str() {
        "shortest" => {
            let Some(want) = &spec.nodes else {
                return Err(format!(
                    "{}: a `shortest` row carries `depth=`, `nodes=` and `witness=` in its step column",
                    row.name
                ));
            };
            if closes == 0 {
                return Err(format!(
                    "{}: nothing closes `{}` at depth {depth} with witness {:?}, so the row is not measuring the proof it claims: {line}",
                    row.name, row.compare, spec.witness
                ));
            }
            if nodes != want {
                return Err(format!(
                    "{}: explores {nodes} nodes at depth {depth} and the row says {want}",
                    row.name
                ));
            }
            let shorter = depth.saturating_sub(1);
            let mut args: Vec<String> = vec![one.to_str().unwrap_or("").to_string()];
            args.push("--depth".to_string());
            args.push(shorter.to_string());
            if let Some(witness) = &spec.witness {
                args.push("--witness".to_string());
                args.push(witness.clone());
            }
            let borrowed: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
            let (_, text) = call(root, "./target/debug/search", &borrowed)?;
            let line = text
                .lines()
                .find(|l| l.starts_with(&format!("{}\t", row.compare)))
                .ok_or_else(|| {
                    format!("{}: `search` reported nothing at depth {shorter}", row.name)
                })?;
            if !line.contains("closed=0") {
                return Err(format!(
                    "{}: `{}` closes in {shorter} steps, so the row's depth is not the shortest: {line}",
                    row.name, row.compare
                ));
            }
            return Ok(());
        }
        _ => {}
    }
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

/// The `depth=`, `nodes=` and `witness=` fields a `shortest` row carries.
struct SearchSpec {
    depth: Option<usize>,
    nodes: Option<String>,
    witness: Option<String>,
}

fn search_spec(steps: &str) -> SearchSpec {
    let mut spec = SearchSpec { depth: None, nodes: None, witness: None };
    for piece in steps.split(',') {
        let Some((key, value)) = piece.split_once('=') else { continue };
        match key.trim() {
            "depth" => spec.depth = value.trim().parse().ok(),
            "nodes" => spec.nodes = Some(value.trim().to_string()),
            "witness" => spec.witness = Some(value.trim().to_string()),
            _ => {}
        }
    }
    spec
}

/// `search` and `why` are run on two inputs known to differ, and both must differ.
///
/// `add_zero` closes in two steps and `O2` does not close at all; `why` at `intros` refuses
/// `identity` for one and accepts it for the other. If either instrument returns the same
/// text for both, it is not measuring and the rows below it are not measurements either.
///
/// What this does **not** catch: both of its inputs are statements with no witness in
/// them, so an alphabet that cannot say a witness returns `closed=0` for both and this
/// check passes. That is exactly the shape of the false row a `shortest` row replaces -
/// `forall a. exists q. a + q = a + a` closes in three words and the tool reported no
/// closure at any depth, because `exists a` was not among its eighteen words. The check
/// that closes that hole is inside the `shortest` row itself: the same statement at the
/// depth it was measured at and one step shorter, so an alphabet that cannot reach the
/// witness fails the row loudly instead of recording a zero.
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

/// The newest time any file the binary compiles in was written.
///
/// `library.proofs` reaches the binary through `include_str!`, so a `target` directory
/// built before the tree moved carries the library as it was: the numbers it prints are
/// true of another tree, and they are the ones this gate would report. Every file whose
/// content the binary carries is listed here, and a file that cannot be read is not
/// treated as old - it is reported, because a gate that cannot look is not a pass.
const BINARY_SOURCES: &[&str] =
    &["crates/burhan/library.proofs", "crates/burhan/src/kernel.rs", "crates/burhan/src/source.rs", "crates/burhan/src/elaborate.rs"];

/// Whether a binary at `binary` is older than the newest of `sources`.
///
/// Split from the file reads so the rule can be tested without a tree: `None` is a binary
/// that is not there, which is not stale but absent, and the run that follows will say so.
fn older_than_sources(
    binary: Option<std::time::SystemTime>,
    newest_source: Option<std::time::SystemTime>,
) -> Result<(), String> {
    match (binary, newest_source) {
        (Some(binary), Some(newest)) if binary < newest => Err(
            "the binary is older than the tree it is measuring - run cargo build -p burhan --bins"
                .to_string(),
        ),
        _ => Ok(()),
    }
}

/// Refuse to measure a tree with a binary that was built before it.
fn require_fresh_binary(root: &Path) -> Result<(), String> {
    let binary = std::fs::metadata(root.join("target/debug/burhan-script"))
        .and_then(|m| m.modified())
        .ok();
    let mut newest: Option<std::time::SystemTime> = None;
    for path in BINARY_SOURCES {
        let stamp = std::fs::metadata(root.join(path))
            .and_then(|m| m.modified())
            .map_err(|e| format!("{path}: {e}"))?;
        newest = Some(match newest {
            Some(seen) if seen > stamp => seen,
            _ => stamp,
        });
    }
    older_than_sources(binary, newest)
}


/// One row's verdict, or the sentence that says why it failed.
///
/// This is the body the loop used to hold, lifted out so the rows can be walked on
/// several threads: it reads its row and the map of rows it compares against, and
/// writes nothing.
fn row_verdict(root: &Path, row: &Row, by_name: &BTreeMap<&str, &Row>) -> Option<String> {
    let verdict = match row.kind.as_str() {
        "script" => script_row(root, row),
        "refused" => refused_row(root, row),
        "consumer" => consumer_row(root, row),
        "term" => term_row(root, row, by_name[row.compare.as_str()]),
        "goal" => goal_row(row, by_name[row.compare.as_str()]),
        "differ" => differ_row(row, by_name[row.compare.as_str()]),
        "search" => search_row(root, row, by_name.get(row.compare.as_str()).copied().unwrap_or(row)),
        other => Err(format!("{}: `kind` is `{other}`, which is not `script`, `refused`, `consumer`, `term`, `goal` or `differ`", row.name)),
    };
    verdict.err()
}

pub fn run_check(root: &Path) -> i32 {
    if let Err(e) = require_fresh_binary(root) {
        eprintln!("probes: {e}");
        return 1;
    }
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
    if rows.iter().any(|r| r.kind == "search") && let Err(e) = search_self_check(root) {
        eprintln!("probes: {e}");
        return 1;
    }
    // THE ROWS RUN AT ONCE AND PRINT IN ORDER. Each row is a script the kernel walks
    // with no state of its own, and the rows share nothing: the environment is built
    // inside the walk and nothing here memoises a result, so the verdict for row N
    // cannot depend on which thread reached it first. The printing does not either:
    // every verdict is stored at its row's own index, and the loop below prints them
    // in that order - the order they printed in one at a time. Measured on 20
    // December 2026 on `e0fe4e41`: 41 s one after another, and the same 58 lines of
    // stdout, byte for byte.
    let workers = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let verdicts: Vec<Option<String>> = if workers <= 1 {
        rows.iter().map(|row| row_verdict(root, row, &by_name)).collect()
    } else {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Mutex;
        let next = AtomicUsize::new(0);
        let slots: Vec<Mutex<Option<String>>> = rows.iter().map(|_| Mutex::new(None)).collect();
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= rows.len() {
                        break;
                    }
                    let verdict = row_verdict(root, &rows[i], &by_name);
                    if let Ok(mut slot) = slots[i].lock() {
                        *slot = verdict;
                    }
                });
            }
        });
        slots.into_iter().map(|m| m.into_inner().unwrap_or(None)).collect()
    };
    let mut failed = 0;
    for verdict in verdicts {
        if let Some(e) = verdict {
            eprintln!("probes: {e}");
            failed += 1;
        }
    }

    if failed > 0 {
        eprintln!("probes: {failed} of {} rows do not match", rows.len());
        return 1;
    }
    println!("probes: {} rows agree ({} script, {} refused, {} consumer, {} term, {} goal, {} differ, {} search)", rows.len(),
        rows.iter().filter(|r| r.kind == "script").count(),
        rows.iter().filter(|r| r.kind == "refused").count(),
        rows.iter().filter(|r| r.kind == "consumer").count(),
        rows.iter().filter(|r| r.kind == "term").count(),
        rows.iter().filter(|r| r.kind == "goal").count(),
        rows.iter().filter(|r| r.kind == "differ").count(),
        rows.iter().filter(|r| r.kind == "search").count());
    0
}

/// The numeric fields of a `state:` line, and the line with them rewritten.
///
/// Only three words are touched, and each is replaced where it already sits, so a
/// word this tool did not write stays exactly where it was: a difference between the
/// old line and the new one is the measurement, never the rewrite.
fn restate(line: &str, steps: usize, aux: usize, witness: usize) -> (String, Vec<(String, Option<usize>, usize)>) {
    let body = line.strip_prefix("state:").unwrap_or(line);
    let mut words: Vec<String> = Vec::new();
    let mut changes: Vec<(String, Option<usize>, usize)> = Vec::new();
    let mut saw_witness = false;
    for word in body.split_whitespace() {
        let mut replaced: Option<String> = None;
        for (key, value) in [("steps=", steps), ("aux_vars=", aux), ("witness_vars=", witness)] {
            if let Some(rest) = word.strip_prefix(key) {
                let old: Option<usize> = rest.parse().ok();
                if old != Some(value) {
                    changes.push((key.trim_end_matches('=').to_string(), old, value));
                }
                if key == "witness_vars=" {
                    saw_witness = true;
                }
                replaced = Some(format!("{key}{value}"));
            }
        }
        match replaced {
            Some(word) => words.push(word),
            None => words.push(word.to_string()),
        }
    }
    if !saw_witness {
        // A line that never carried the column reads zero without being measured, so
        // the measurement is written where the reader will see it.
        changes.push(("witness_vars".to_string(), None, witness));
        words.push(format!("witness_vars={witness}"));
    }
    (format!("state: {}", words.join(" ")), changes)
}

/// Write back the numbers each entry costs, measured rather than typed.
///
/// Until this existed, every `state:` line was written by hand: `even_or_odd` said 23
/// steps and cost 27, `induction` said 8 and cost 7. Nothing in the tree could produce
/// the line, so the record and the proof were two places that could disagree, and the
/// check could only report the disagreement. This runs each entry through the one
/// walker and writes `steps=`, `aux_vars=` and `witness_vars=` from that run.
///
/// It prints every field it would change, by entry and by name, before it writes
/// anything, and `--apply` is what writes: a run without it changes no file, and a
/// second `--apply` run reports zero changes because the first one wrote measurements.
/// An entry whose steps do not build a theorem is reported and left as it was.
pub fn run_write_state(root: &Path, apply: bool) -> i32 {
    let path = root.join("crates/burhan/library.proofs");
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("probes: {e}");
            return 1;
        }
    };
    let mut out = String::with_capacity(text.len() + 4096);
    let mut name = String::new();
    let mut failed = 0;
    let mut changed_entries = 0;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            name = rest.trim().to_string();
            out.push_str(line);
            out.push('\n');
            continue;
        }
        let Some(body) = line.strip_prefix("state:") else {
            out.push_str(line);
            out.push('\n');
            continue;
        };
        if name.is_empty() {
            eprintln!("probes: a `state:` line sits before any entry, so it belongs to no proof");
            failed += 1;
            out.push_str(line);
            out.push('\n');
            continue;
        }
        let script = match entry_text(root, &name) {
            Ok(script) => script,
            Err(e) => {
                eprintln!("probes: {name}: {e}");
                failed += 1;
                out.push_str(line);
                out.push('\n');
                continue;
            }
        };
        let env = if burhan::library::layer_on(&name) {
            burhan::kernel::Env::nat_with_layer()
        } else {
            burhan::kernel::Env::nat()
        };
        let theorem = match burhan::kernel::run_script(&env, &script) {
            Ok(theorem) => theorem,
            Err(e) => {
                eprintln!("probes: {name}: the steps do not build a theorem: {e}");
                failed += 1;
                out.push_str(line);
                out.push('\n');
                continue;
            }
        };
        let measured = theorem.measure_line();
        let number = |key: &str| -> Option<usize> {
            measured
                .split_whitespace()
                .find_map(|w| w.strip_prefix(key).and_then(|v| v.parse().ok()))
        };
        let (Some(steps), Some(aux), Some(witness)) =
            (number("kernel_steps="), number("aux_vars="), number("witness_vars="))
        else {
            eprintln!("probes: {name}: the measurement `{measured}` is not three numbers, so nothing is written for it");
            failed += 1;
            out.push_str(line);
            out.push('\n');
            continue;
        };
        let (new_line, changes) = restate(line, steps, aux, witness);
        if !changes.is_empty() {
            changed_entries += 1;
            for (field, old, new) in &changes {
                let old = match old {
                    Some(v) => v.to_string(),
                    None => "absent".to_string(),
                };
                println!("{name}: {field} {old} -> {new}");
            }
        }
        out.push_str(&new_line);
        out.push('\n');
        let _ = body;
    }
    if failed > 0 {
        eprintln!("probes: {failed} entries were not measured, so nothing was written");
        return 1;
    }
    if changed_entries == 0 {
        println!("probes: every state line already carries its measurement (0 changes)");
        return 0;
    }
    if !apply {
        println!("probes: {changed_entries} entries would change; nothing written (pass --apply)");
        return 0;
    }
    if let Err(e) = std::fs::write(&path, out) {
        eprintln!("probes: {e}");
        return 1;
    }
    println!("probes: {changed_entries} entries rewritten in {}", path.display());
    0
}

/// One entry measured the way `--check` measures it: through `burhan-script`, on the
/// entry's own text, with the entry's own header deciding the environment. Returns the
/// step count the run printed and the `goal:` line the entry states.
fn measure_entry(root: &Path, name: &str) -> Result<(String, String), String> {
    let text = entry_text(root, name)?;
    let goal = text
        .lines()
        .find_map(|l| l.strip_prefix("goal: "))
        .map(|g| g.trim().to_string())
        .ok_or_else(|| format!("{name}: the entry has no `goal:` line"))?;
    let tmp = std::env::temp_dir().join(format!("probe-write-{name}.script"));
    std::fs::write(&tmp, &text).map_err(|e| format!("cannot write {tmp:?}: {e}"))?;
    let path = tmp.to_string_lossy().to_string();
    let (ok, out) = if burhan::library::layer_on(name) {
        call(root, "./target/debug/burhan-script", &["--layer", &path])?
    } else {
        call(root, "./target/debug/burhan-script", &[&path])?
    };
    if !ok {
        return Err(format!(
            "{name}: the entry refused, and a writer cannot invent a row for it: {out}"
        ));
    }
    let steps = out
        .split_whitespace()
        .find_map(|w| w.strip_prefix("kernel_steps=").or_else(|| w.strip_prefix("steps=")))
        .ok_or_else(|| format!("{name}: exited 0 and printed no step count"))?;
    Ok((steps.to_string(), goal))
}

/// The rows this file is missing, measured and added.
///
/// WHAT IT WRITES: one `script` row for every entry of `crates/burhan/library.proofs`
/// that has none, with the numbers the entry's own run prints - the same run `--check`
/// makes, through `burhan-script`, so the row that lands is the row the next check
/// compares against. `gates/writers.tsv` names `cargo xtask probes --write` as the writer
/// of this file, and until now the tree did not have it: the name was derived from
/// `--write-state`, whose first seven characters read as `--write`, so the ledger promised
/// a mode nothing implemented and an entry with no row had to be typed in by hand.
///
/// WHAT IT DOES NOT: it never rewrites a row that is already there. A row is either a
/// person's or a `step!` declaration's, and the declaration's rows belong to
/// `cargo run -p burhan --bin step -- --write-probes`; a second writer on the same lines
/// would silently undo the first. It also writes nothing at all when one entry could not be measured, because
/// a file written from a partial run is a file whose missing row nobody can see.
///
/// THE STATEMENT COLUMN IS THE ENTRY'S `goal:` LINE and not a sentence. A generated row
/// cannot say why it is there, and an invented reason is worse than the statement the row
/// measures.
pub fn run_write(root: &Path, apply: bool) -> i32 {
    if let Err(e) = require_fresh_binary(root) {
        eprintln!("probes: {e}");
        return 1;
    }
    let existing = match rows(root) {
        Ok(rows) => rows,
        Err(e) => {
            eprintln!("probes: {e}");
            return 1;
        }
    };
    let mut named: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for row in existing.iter().filter(|r| r.kind == "script") {
        let base = row.file.rsplit('/').next().unwrap_or(&row.file);
        named.insert(base.rsplit_once('.').map(|(a, _)| a).unwrap_or(base).to_string());
    }
    let library = root.join("crates/burhan/library.proofs");
    let text = match std::fs::read_to_string(&library) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("probes: cannot read {}: {e}", library.display());
            return 1;
        }
    };
    let entries: Vec<String> = text
        .lines()
        .filter_map(|l| l.strip_prefix("=== ").map(|n| n.trim().to_string()))
        .collect();
    let mut added: Vec<String> = Vec::new();
    let mut failed = 0usize;
    for name in &entries {
        if named.contains(name) {
            continue;
        }
        match measure_entry(root, name) {
            Ok((steps, goal)) => {
                added.push(format!("{name}\tscript\t{name}\t{steps}\tclosed\t\t{goal}"));
            }
            Err(e) => {
                eprintln!("probes: {e}");
                failed += 1;
            }
        }
    }
    if failed > 0 {
        eprintln!("probes: {failed} entries were not measured, so nothing was written");
        return 1;
    }
    if added.is_empty() {
        println!("probes: every entry in the library has a row (0 added)");
        return 0;
    }
    for row in &added {
        println!("{row}");
    }
    if !apply {
        println!(
            "probes: {} row(s) would be added; nothing written (pass --apply)",
            added.len()
        );
        return 0;
    }
    let tsv = root.join(TSV);
    let mut whole = std::fs::read_to_string(&tsv).unwrap_or_default();
    if !whole.ends_with('\n') {
        whole.push('\n');
    }
    for row in &added {
        whole.push_str(row);
        whole.push('\n');
    }
    if let Err(e) = std::fs::write(&tsv, whole) {
        eprintln!("probes: {e}");
        return 1;
    }
    println!("probes: {} row(s) added to {TSV}", added.len());
    0
}

pub fn run(args: &[String]) -> i32 {
    let apply = args.iter().any(|a| a == "--apply");
    match args.first().map(String::as_str) {
        Some("--check") => match std::env::current_dir() {
            Ok(root) => run_check(&root),
            Err(e) => {
                eprintln!("probes: {e}");
                1
            }
        },
        Some("--write-state") => match std::env::current_dir() {
            Ok(root) => run_write_state(&root, apply),
            Err(e) => {
                eprintln!("probes: {e}");
                1
            }
        },
        Some("--write") => match std::env::current_dir() {
            Ok(root) => run_write(&root, apply),
            Err(e) => {
                eprintln!("probes: {e}");
                1
            }
        },
        _ => {
            eprintln!("usage: cargo xtask probes --check | --write [--apply] | --write-state [--apply]");
            2
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{Duration, SystemTime};

    /// The case this guard exists for: a binary built before the tree moved measures the
    /// library as it was, and its numbers are refused rather than reported.
    #[test]
    fn a_binary_older_than_the_tree_is_red() {
        let built = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000);
        let moved = built + Duration::from_secs(1);
        let said = older_than_sources(Some(built), Some(moved))
            .expect_err("a binary older than its sources is not a measurement");
        assert!(said.contains("older than the tree"), "{said}");
        assert!(said.contains("cargo build -p burhan --bins"), "{said}");
    }

    /// The same timestamps, the other way round: a tree that has not moved since the
    /// build is the ordinary case and it passes.
    #[test]
    fn a_binary_newer_than_the_tree_passes() {
        let built = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000);
        assert!(older_than_sources(Some(built), Some(built - Duration::from_secs(1))).is_ok());
        assert!(older_than_sources(Some(built), Some(built)).is_ok());
    }

    /// A binary that is not there is not stale: the run after this reports the missing
    /// program, and calling it stale would name the wrong fault.
    #[test]
    fn a_missing_binary_is_not_called_stale() {
        let moved = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000);
        assert!(older_than_sources(None, Some(moved)).is_ok());
    }
}
