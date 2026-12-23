//! `casts`: every **proven narrowing cast** - each one clippy can prove can lose
//! bits - by name.
//!
//! `castwrite` counts the narrowings in the writers, and `limits` counts the
//! ceilings that guard them. Neither sees the cast in the middle of a reader
//! that nobody wrote a reason beside, and there are 1831 of those. The point of
//! this list is not to fix them: it is that the number is written down, the
//! count may only go down, and a cast that appears tomorrow has to say why it
//! is safe - with a ceiling that makes it safe, or with the reason it cannot
//! lose a bit at all.
//!
//! **This gate reads a number clippy printed, so it is only as good as the clippy
//! run behind it.** With no `clippy` component installed under the pinned
//! toolchain - the minimal rustup profile has none - the compiler exits before it
//! reads a line of source, and the failure is reported as `clippy exited 1 - the
//! count is from a failed run` beside a count that measured nothing. Seen on 14
//! December 2026 on the affine lane, where the same tree went from that line to a
//! real count and a real list once `rustup component add clippy` ran. A cast count
//! quoted without a clippy that ran is not a measurement.
//! The sites come from clippy and not from `laws`' scanner on purpose. The
//! scanner reads tokens and has no types: `count_ones() as u16` and `n as u16`
//! look the same to it. Clippy has the types, so `cast_possible_truncation` is
//! a fact about the program rather than a guess about its text.
//!
//! ```text
//! cargo xtask casts            check the tree against gates/laws/casts.txt
//! cargo xtask casts --write    rewrite the list from the tree, keeping reasons
//! cargo xtask casts --write --lower-pin   rewrite it below `LEGACY_PIN`, on purpose
//! cargo xtask casts --log F    check a captured clippy run instead of running one
//! ```
//!
//! `--write` is the one mode that can lose the measurement, so it is the one mode
//! that refuses: a run that named no cast at all writes nothing (an empty stream
//! is a measurement of nothing, not a tree with no casts), and a rewrite whose
//! legacy count lands below `LEGACY_PIN` writes nothing either, because a pin
//! that stays where it was while the tree moved measures nothing. Lowering the
//! pin is a decision, so it is a flag on the command and an edit in this file,
//! and neither happens by accident.
//!
//! A row is `path::fn | the code on the line` and a reason, one of:
//!
//! - `limit: <the ceiling>` - a guard makes it safe, and this names the guard.
//! - `cannot: <why>` - it cannot lose a bit, and this says why in a sentence
//!   somebody can check: "a u16 has 16 bits" and not "it is fine".
//! - `pending: <what is missing>` - nobody has looked, and this says what would
//!   have to be known first. Allowed, and counted. A guard that only covers a
//!   different variable, a lower bound, or a check on the cast's own line is
//!   `pending:` and not safe: "the guard is the cast's own line" means there is
//!   no guard.
//! - `not-a-cast-risk: <why>` - clippy sees it and it cannot lose a bit: a cast
//!   on a constant, or a widening. Not the same claim as `pending:`, and not
//!   allowed to be written as one.
//! - `legacy: not examined` - it was here when the list was cut and nobody has
//!   looked. The count of these may only go down.
//!
//! The key is the expression, with its spacing flattened, and the place is not part of it.
//! A row says why *that code* is safe, so the same code in a new function is the same row
//! and not a second one - `bench_shipped_row` writes the masked product six benchmarks
//! already carried, and it needed a copy of a reason that had been reviewed. A row whose
//! expression changed at all shows up as one `new` and one `dead`, not as an edit, and a
//! `rustfmt` re-wrap is not a change: runs of whitespace are one space.
//!
//! A key is only split on ` | ` when its head is a path: the old key was `path::fn | the
//! expression`, and an expression can contain a bitwise or - `((e as u16) << 10) | m as u16`
//! was cut in half by a plain `split_once` and left three rows pointing at code that does not
//! exist. If the keying changes again, the separator is not the first thing to reach for.
//!
//! The same change removed the `xN` suffix: while the key named the place, six benchmarks
//! writing one expression were six rows and a suffix kept them apart; with the expression as
//! the key they are one claim, and a suffix would have made every repeat a row of its own -
//! the defect this change removes, wearing a different hat.
//!
//! What it does not normalise is names. A renamed local variable is a new key and needs a
//! new reason. That is the failure worth having: the row stops matching and the gate asks,
//! rather than an old reason silently inheriting a different expression.

use std::collections::{BTreeMap, BTreeSet};

const LINT: &str = "clippy::cast_possible_truncation";
const LIST: &str = "gates/laws/casts.txt";

/// The rows that say nobody has looked. Measured on `ee5c246`: 2012 sites
/// clippy names, 1970 rows once the casts that share a function and a line are
/// one row, and all of them legacy. The number may only go down, and lowering
/// it is a repair while raising it is a decision that has to be written here.
/// The first pass down is the 172 rows `castwrite` already holds and the 9 that
/// `limits` does: they get their reasons, and this pin follows them to 1789.
///
/// On 12 December the tests no cell names were removed, and the rows that named a
/// cast the tree no longer has went with them. #233 lowered the pin to 1755 on the
/// tree it measured; the removal lowers it further, and the number here is the
/// count `--write` measured on this tree, not an arithmetic of the two.
///
/// The same day, the external video tool went and the reader that parsed its
/// progress line went with it, which took one legacy row off the list: the pin
/// follows that row down to 1472.
///
/// The contract work on `rtf` moved two casts out of the function and into a
/// `const fn` that the row above names, and a `revision` byte gained its guard:
/// the four casts that appeared say why they are safe and the two that went
/// left with their code, so the pin comes down to the rows: 1470.
// 1466 -> 254 on 21 December: the pin counted Rutrix's tree, and the application's
// crates - which carried 1212 of those rows - were not copied here. The number is
// this tree's, and it only goes down.
// 250 -> 90 on 22 December: the legacy rows are casts nobody has examined, and the four
// deleted format crates held 160 of them. The pin comes down with the rows in the same
// change, which is the rule this list has always followed.
const LEGACY_PIN: usize = 88;

const USAGE: &str = "usage: cargo xtask casts [--check] [--write [--lower-pin]] [--log FILE]";

/// One cast, as the tree has it: the key it is written down under, and the
/// reason the list gives, if any.
struct Site {
    key: String,
}

pub fn run(args: &[String]) -> i32 {
    let mut write = false;
    let mut lower_pin = false;
    let mut log: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--check" => {}
            "--write" => write = true,
            "--lower-pin" => lower_pin = true,
            "--log" => {
                i += 1;
                match args.get(i) {
                    Some(v) => log = Some(v.clone()),
                    None => {
                        eprintln!("{USAGE}");
                        return 2;
                    }
                }
            }
            other => {
                eprintln!("casts: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return 2;
            }
        }
        i += 1;
    }
    let mut text = match log {
        Some(path) => match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("casts: could not read {path}: {e}");
                return 2;
            }
        },
        None => match capture() {
            Ok(t) => t,
            Err(code) => return code,
        },
    };
    let mut found = sites(&text);
    let root = crate::repo_root().unwrap_or_else(|| ".".into());
    let path = root.join(LIST);
    let rows = read_rows(&path);
    if write {
        // The freshness of the run is a fact about the run, not about the tree, so
        // it is read where the run happened and only `--write` acts on it. A run that
        // saw part of the tree is re-taken rather than refused: the command that needs
        // the clean build is the one that does it.
        let (fresh, total) = crate::clippy_sites::units(&text);
        if !may_write(fresh, total) {
            let cold = std::env::temp_dir().join(format!("rutrix-casts-cold-{}", std::process::id()));
            eprintln!(
                "casts: taking the run again in {} rather than asking for a clean target directory",
                cold.display()
            );
            text = match capture_in("cargo", Some(&cold)) {
                Ok(t) => t,
                Err(code) => return code,
            };
            let _ = std::fs::remove_dir_all(&cold);
            found = sites(&text);
            let (fresh, total) = crate::clippy_sites::units(&text);
            if !may_write(fresh, total) {
                eprintln!("casts: the second run was still partial, so nothing was written");
                return 1;
            }
        }
        return write_list(&path, &rows, &found, lower_pin);
    }
    if lower_pin {
        eprintln!("casts: --lower-pin is a mode of --write; on its own it changes nothing");
        return 2;
    }
    check(&rows, &found)
}

/// Check a captured clippy run against the list, without running clippy.
///
/// `cargo xtask clippy --check` runs one pass over the workspace and hands the
/// same stream to this and to the site count. Two commands that each ran clippy
/// paid for two passes over the same tree, and the flag this list needs changes
/// the command line, so both passes were full ones.
pub(crate) fn check_text(text: &str) -> i32 {
    let sites = sites(text);
    let root = crate::repo_root().unwrap_or_else(|| ".".into());
    let rows = read_rows(&root.join(LIST));
    check(&rows, &sites)
}

/// Run clippy with the one lint this list is about.
///
/// `clippy-sites`' capture runs the default set, and `cast_possible_truncation`
/// is pedantic: a run without the flag below finds zero of them, which on a warm
/// `target/` looks exactly like a tree with no casts. The flag is also what makes
/// cargo re-check the crates - diagnostics are emitted when a crate is built, not
/// replayed from a cache - so this command costs a clippy pass every time it runs.
fn capture() -> Result<String, i32> {
    capture_with_program("cargo")
}

/// Whether a run may be written down.
///
/// A run that left units fresh holds the diagnostics of whatever the target
/// directory had built and not of the rest, and a list written from that is a
/// list that lost the rows it did not see. `--check` reads such a stream and lets
/// the comparison decide - a partial stream shows up as rows the tree no longer
/// has, and an empty one as zero sites - but `--write` has nothing to compare
/// against, so it refuses first. The same test `cargo xtask clippy --check` makes
/// on the shared stream, made here because this command runs its own pass.
fn may_write(fresh: usize, total: usize) -> bool {
    if fresh == 0 {
        return true;
    }
    eprintln!(
        "casts: {fresh} of {total} units were fresh, so this run holds the diagnostics of {} of \
         {total} units and not of the rest. A list written from it would lose the rows it did not \
         see. Nothing was written; run it cold: CARGO_TARGET_DIR=$(mktemp -d) cargo xtask casts --write",
        total - fresh
    );
    false
}

/// `capture` with the program named, so a test can hand it a `cargo` that is not
/// installed and a `cargo` that answers nothing, and check that both are red. A
/// measurement that could not be taken is not a tree with no casts.
fn capture_with_program(program: &str) -> Result<String, i32> {
    capture_in(program, None)
}

/// `capture_with_program`, in a target directory the caller names.
///
/// `--write` needs a stream that saw every unit, and a warm target directory answers for
/// the units it built. Asking a person to delete it is asking them to leave the command:
/// a tool that needs a clean build to write a row is a tool people work around. So the
/// tool does it - a temporary directory of its own, thrown away after the run.
fn capture_in(program: &str, target: Option<&std::path::Path>) -> Result<String, i32> {
    // The cache is keyed by the tree. Cargo's diagnostics are replayed from the
    // target directory, and a target directory shared between worktrees answers
    // for whichever tree last built it: measured on 11 December, the same tree
    // with the same shared CARGO_TARGET_DIR gave 1926 rows and 48 dead (a
    // refusal), and after `touch crates/rutrix-base/src/lib.rs` on the same tree it
    // gave 1972 and zero dead. The number was another worktree's. So the target
    // directory is the one inside this repository and nothing else, and an
    // inherited value is named rather than obeyed.
    let root = crate::repo_root().unwrap_or_else(|| ".".into());
    let own = match target {
        Some(target) => target.to_path_buf(),
        None => root.join("target"),
    };
    if let (None, Ok(inherited)) = (target, std::env::var("CARGO_TARGET_DIR"))
        && std::path::Path::new(&inherited) != own
    {
        eprintln!(
            "casts: ignoring CARGO_TARGET_DIR={inherited}; clippy replays diagnostics from the target directory, and a shared one answers for another worktree. Using {}",
            own.display()
        );
    }
    let out = std::process::Command::new(program)
        .args({
            let mut a = vec!["clippy", "--offline", "--workspace", "--all-targets"];
            // The harness binaries are behind a feature that `cargo test` does not
            // turn on, so a plain `--all-targets` pass no longer compiles them and
            // a cast inside one would drop out of the list instead of being checked.
            // The package is the application's and is not copied here, so the flag
            // is asked for only when the package is in the workspace.
            if std::path::Path::new("crates/harness").exists() {
                a.extend(["--features", "harness/checks"]);
            }
            a.extend(["--message-format=json", "--", "--cap-lints", "warn", "-W",
                      "clippy::cast_possible_truncation"]);
            a
        })
        .current_dir(&root)
        .env("CARGO_TARGET_DIR", &own)
        .output();
    read_run(program, out)
}

/// A run, as far as this command cares about one: whether it started at all,
/// whether it succeeded, the code it exited with for the message, and what it
/// wrote to stdout.
///
/// The verdict is split from the spawn so that every way a run can fail is tested
/// without a program that has to be executable: a test that fakes `cargo` with a
/// shell script is a test that passes on one platform and fails on another with
/// "not a valid Win32 application", which says nothing about this command. The
/// one thing a test cannot build here is a program that does not start, and that
/// case has a test of its own that spawns a name no machine has.
struct Run {
    started: Result<(), String>,
    ok: bool,
    code: Option<i32>,
    stdout: Vec<u8>,
}

/// What a finished run means: a run that could not start is red (2), a run that
/// exited non-zero is red (1), and a run that finished is its stdout.
fn read_run(program: &str, out: std::io::Result<std::process::Output>) -> Result<String, i32> {
    let run = match out {
        Ok(o) => Run {
            started: Ok(()),
            ok: o.status.success(),
            code: o.status.code(),
            stdout: o.stdout,
        },
        Err(e) => Run { started: Err(e.to_string()), ok: false, code: None, stdout: Vec::new() },
    };
    verdict(program, run)
}

fn verdict(program: &str, run: Run) -> Result<String, i32> {
    if let Err(e) = run.started {
        eprintln!("casts: could not run {program}: {e}");
        return Err(2);
    }
    if !run.ok {
        eprintln!(
            "casts: clippy exited {} - the count is from a failed run",
            run.code.unwrap_or(-1)
        );
        return Err(1);
    }
    Ok(String::from_utf8_lossy(&run.stdout).into_owned())
}

/// The expression as the key: its spacing flattened, and nothing else changed.
///
/// What this normalises, said plainly because a key that normalises too much is a key that
/// lets a different claim inherit an old reason: runs of whitespace become one space, and
/// the ends are trimmed. A renamed variable, a different constant, a reordered call - each
/// is a new key and needs its own reason, which is the safe failure: the row stops matching
/// and the gate asks for a reason instead of letting a stale one through.
fn expression(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut space = false;
    for ch in text.trim().chars() {
        if ch.is_whitespace() {
            space = true;
            continue;
        }
        if space && !out.is_empty() {
            out.push(' ');
        }
        space = false;
        out.push(ch);
    }
    out
}

/// Every site clippy named, deduped on the line it is on, keyed the way the list
/// writes it down. Two casts with the same key are one row with a count: they
/// are the same statement, and two rows would say there are two places.
fn sites(text: &str) -> Vec<Site> {
    let mut seen: BTreeSet<(String, u64)> = BTreeSet::new();
    let mut out: Vec<Site> = Vec::new();
    for (file, line, code, _body) in crate::clippy_sites::collect(text, &[]) {
        if code != LINT {
            continue;
        }
        if !seen.insert((file.clone(), line)) {
            continue;
        }
        // No `as usize`: a cast here would be a row in the list this command
        // writes, and a list that has to record its own tool is a list nobody
        // can read.
        let Some(at) = usize::try_from(line).ok() else { continue };
        let src = std::fs::read_to_string(&file).unwrap_or_default();
        let lines: Vec<&str> = src.split('\n').collect();
        let text_of = lines.get(at - 1).copied().unwrap_or("").trim();
        // The key is the expression and not the place: `(i.wrapping_mul(7919) & 0x7FFF) as u16`
        // is one claim about one expression, and it was eight rows while the key named the
        // function it sat in. A row says why *that code* is safe, and the same code is safe
        // for the same reason wherever it is written.
        let key = expression(text_of);
        out.push(Site { key });
    }
    out.sort_by(|a, b| a.key.cmp(&b.key));
    // The same expression in six benchmarks is one claim about one expression, so it is one
    // row. The old key counted them (`x6`) because the key named the place, and six places
    // needed six rows.
    out.dedup_by(|a, b| a.key == b.key);
    out
}

/// Whether a row is test code: a path under `tests/`, a `_tests.rs` file, or a
/// module marked `#[cfg(test)]`.
fn is_test(key: &str) -> bool {
    let file = key.split("::").next().unwrap_or(key).split(':').next().unwrap_or(key);
    if file.starts_with("tests/") || file.contains("/tests/") || file.ends_with("_tests.rs") || file.ends_with("_test.rs") {
        return true;
    }
    let src = std::fs::read_to_string(file).unwrap_or_default();
    match (src.find("#[cfg(test)]"), key.find(" | ")) {
        (Some(at), Some(_)) => {
            // The function name in the key is enough to place it: everything
            // after the `#[cfg(test)]` marker is the test module.
            let name = key.split("::").nth(1).unwrap_or("").split(" |").next().unwrap_or("");
            !name.is_empty() && src[at..].contains(&format!("fn {name}"))
        }
        _ => false,
    }
}

/// The words of a line, so a claim about it can be compared with what the line
/// actually holds.
fn words(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut word = String::new();
    for c in text.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
        } else if !word.is_empty() {
            out.insert(std::mem::take(&mut word));
        }
    }
    if !word.is_empty() {
        out.insert(word);
    }
    out
}

/// The words a claim may use without the line having to hold them: the syntax
/// every line is written in. `for b in 0..256u32` is a bound about a range, and
/// `for` and `in` are the words the language spells it with.
const KEYWORDS: &[&str] = &[
    "as", "break", "const", "continue", "else", "enum", "false", "fn", "for", "if", "impl", "in",
    "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "static", "struct",
    "true", "trait", "type", "unsafe", "use", "where", "while",
];

/// The names of the library's entries, which a row may cite instead of a line.
fn entry_names(root: &std::path::Path) -> BTreeSet<String> {
    std::fs::read_to_string(root.join("crates/burhan/library.proofs"))
        .unwrap_or_default()
        .lines()
        .filter_map(|l| l.strip_prefix("=== "))
        .map(|n| n.trim().to_string())
        .collect()
}

/// Whether a `cannot:` names something a reader can go and check: a source line
/// the tree has, an entry the library carries, or a word the cast's own line
/// holds.
///
/// Backticks on their own are not a place. The gate reads a string, so any
/// sentence in them passes - `a scaffold value is built by the test that reads
/// it` was accepted for twenty-one rows that were not scaffolding at all, and a
/// check that accepts the shape of a claim is the same substring check this
/// repository keeps finding: green, and measuring nothing.
fn names_a_place(reason: &str, key: &str, root: &std::path::Path) -> bool {
    let body = reason.trim_start_matches("cannot:");
    let entries = entry_names(root);
    let line = words(key);
    let mut spans = body.split('`');
    spans.next();
    loop {
        let Some(span) = spans.next() else { break };
        if spans.next().is_none() {
            break;
        }
        let span = span.trim();
        if let Some((file, n)) = span.rsplit_once(':') {
            if file.ends_with(".rs") && !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()) {
                let text = std::fs::read_to_string(root.join(file)).unwrap_or_default();
                if text.lines().count() >= n.parse().unwrap_or(usize::MAX) {
                    return true;
                }
            }
        }
        if entries.contains(span) {
            return true;
        }
        let cited = words(span);
        if !cited.is_empty()
            && cited
                .iter()
                .all(|w| line.contains(w) || KEYWORDS.contains(&w.as_str()))
        {
            return true;
        }
    }
    false
}

/// Whether a sentence shared by several rows names, for every other row it is
/// shared with, something that tells the two apart. A reason is about code, so
/// one sentence may cover two rows when it says what separates them; a sentence
/// copied onto twenty-one rows says nothing about any of them, and that is what
/// a template is.
fn names_a_sibling(reason: &str, key: &str, keys: &[String]) -> bool {
    let mine = words(key);
    let said = words(reason);
    keys.iter().filter(|o| o.as_str() != key).all(|other| {
        let mut apart = words(other);
        apart.retain(|w| !mine.contains(w));
        apart.is_empty() || apart.iter().any(|w| said.contains(w))
    })
}

/// The list, as rows of (key, reason).
/// The rows, keyed by the expression, and - for a list written before the key was the
/// expression - a second index on the part of the old key after the ` | `, so a reason
/// follows the code it was written about when the key changes shape. The second index is
/// only consulted for a key the first does not have, so it can only carry a reason across
/// a re-key and never override one.
pub(crate) fn read_rows(path: &std::path::Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for line in std::fs::read_to_string(path).unwrap_or_default().lines() {
        let l = line.trim_end();
        if l.trim().is_empty() || l.trim_start().starts_with('#') {
            continue;
        }
        let mut it = l.splitn(2, '\t');
        let key = it.next().unwrap_or("").trim().to_string();
        let reason = it.next().unwrap_or("").trim().to_string();
        if !key.is_empty() {
            // An old key was `path::fn | text`; a new one is the expression itself, and an
            // expression can contain ` | ` (a bitwise or). The path is what tells them apart,
            // and the row is re-keyed on the way in, so the check and the write see one list
            // and one entry per line.
            let key = match key.split_once(" | ") {
                Some((head, text)) if head.contains(".rs") => expression(text),
                _ => key,
            };
            if let Some(was) = out.get(&key)
                && was != &reason
            {
                // Two lines for one expression saying different things: one would be dropped
                // without a word. The second is kept and the collision is named, because a
                // row that disappears quietly is a reason nobody can find.
                eprintln!("casts: two rows for the expression `{key}` say different things; keeping the second");
            }
            out.insert(key, reason);
        }
    }
    out
}

fn check(rows: &BTreeMap<String, String>, sites: &[Site]) -> i32 {
    let now: BTreeSet<&str> = sites.iter().map(|s| s.key.as_str()).collect();
    let new: Vec<&&str> = now.iter().filter(|k| !rows.contains_key(**k)).collect();
    let dead: Vec<&String> = rows.keys().filter(|k| !now.contains(k.as_str())).collect();
    let legacy = rows.values().filter(|r| r.starts_with("legacy:")).count();
    let bad: Vec<(&String, &String)> = rows
        .iter()
        .filter(|(_, r)| {
            !(r.starts_with("limit:")
                || r.starts_with("cannot:")
                || r.starts_with("pending:")
                || r.starts_with("not-a-cast-risk:")
                || r.starts_with("legacy:"))
        })
        .collect();
    // `cannot:` is the one reason that turns "nobody looked" into "this cannot
    // happen", and it is only worth writing when it names the place the claim
    // can be checked: the guard, the invariant, or the line. A `cannot:` with no
    // name is a slogan with a colon after it.
    let root = crate::repo_root().unwrap_or_else(|| ".".into());
    let vague: Vec<(&String, &String)> = rows
        .iter()
        .filter(|(k, r)| r.starts_with("cannot:") && !names_a_place(r, k, &root))
        .collect();
    // One sentence on two rows is a reason when it says what tells them apart,
    // and a template when it does not. Twenty-one rows carried the same
    // `test scaffolding or a debug counter` sentence and not one of them was
    // scaffolding: the cheapest way to pass a gate that reads a string is to
    // write the same string once and paste it, so the copy is what is refused.
    let mut by_reason: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (k, r) in rows {
        if r.starts_with("cannot:") {
            by_reason.entry(r.clone()).or_default().push(k.clone());
        }
    }
    let mut shared: Vec<(String, String, String)> = Vec::new();
    for (reason, keys) in &by_reason {
        if keys.len() < 2 {
            continue;
        }
        for k in keys {
            if !names_a_sibling(reason, k, keys) {
                let other = keys.iter().find(|o| *o != k).unwrap();
                shared.push((k.clone(), reason.clone(), other.clone()));
            }
        }
    }
    // Production and test counted apart: 669 of the rows are test code, and a
    // number that mixes them cannot show production getting better. The test
    // rows stay in the list on purpose - a test that computes a wrong value in
    // silence is worse than a test that is not there - but they are not allowed
    // to hide the production count behind their own.
    let test = sites.iter().filter(|s| is_test(&s.key)).count();
    println!(
        "casts: {} proven narrowing casts ({} production, {} test), {} in the list, {} not in the \
         list, {} dead, {} legacy (pin {LEGACY_PIN})",
        sites.len(),
        sites.len() - test,
        test,
        rows.len(),
        new.len(),
        dead.len(),
        legacy
    );
    // A run whose lint produced no diagnostics has measured nothing, and every row in the
    // list then reads as `gone` - a list that looks dead when the ruler was never applied.
    // The two states are said apart and answered with different exit codes: 3 is "nothing
    // measured, the list was not verified", 1 is "measured, and something is wrong".
    if sites.is_empty() {
        println!(
            "casts: lint produced no diagnostics - nothing measured, the list was not verified"
        );
        eprintln!(
            "casts: zero sites. The rule did not fire, so nothing was measured - the lint is \
             probably not enabled in the run that produced this. A gate that counts zero is a \
             gate that counted nothing"
        );
        return 3;
    }
    for k in &new {
        eprintln!("casts: new    {k}");
    }
    for k in &dead {
        eprintln!("casts: gone   {k}");
    }
    for (k, r) in &bad {
        eprintln!(
            "casts: reason {k} says `{r}`; a row says limit:, cannot:, pending: or legacy:"
        );
    }
    for (k, r) in &vague {
        eprintln!(
            "casts: reason {k} says `{r}`; a `cannot:` names the place it can be checked - a \
             `file.rs:123` the tree has, an entry in `crates/burhan/library.proofs`, or a word \
             the cast's own line holds"
        );
    }
    for (k, r, other) in &shared {
        eprintln!(
            "casts: reason {k} says `{r}`; the same sentence is on {other}, and it names nothing \
             that tells the two apart - a shared reason has to say what separates them"
        );
    }
    let mut ok = true;
    // A count of zero is a failure, not a clean tree. The first version of this
    // command ran clippy without `-W clippy::cast_possible_truncation` and found
    // zero sites, which reads exactly like a tree with no casts: a measurement
    // of nothing, dressed as a measurement. There is no legitimate zero here.
    if !new.is_empty() || !dead.is_empty() || !bad.is_empty() || !vague.is_empty() || !shared.is_empty() {
        ok = false;
        eprintln!(
            "casts: a cast that is not in gates/laws/casts.txt is a cast nobody said why it is \
             safe; a row the tree no longer has is a list that stopped being true"
        );
        eprintln!("casts: the list is rewritten by: cargo xtask casts --write");
    }
    if legacy > LEGACY_PIN {
        ok = false;
        eprintln!(
            "casts: {legacy} rows say nobody has looked, past the pin of {LEGACY_PIN}; a new cast \
             has to say why it is safe"
        );
    }
    if legacy < LEGACY_PIN {
        // A ceiling that stays where it was while the tree moved measures
        // nothing. A row that stopped being legacy is a repair, and the repair
        // lowers the pin in the same change.
        ok = false;
        eprintln!(
            "casts: {legacy} rows say nobody has looked, below the pin of {LEGACY_PIN}; the pin \
             comes down with the rows, in the same change"
        );
    }
    if ok {
        0
    } else {
        1
    }
}

/// Rewrite the list from the tree. A key that is still there keeps the reason it
/// had; a key that is new gets `legacy: not examined` and is printed, so the
/// diff says which rows arrived; a key that is gone is printed and dropped.
fn write_list(
    path: &std::path::Path,
    rows: &BTreeMap<String, String>,
    sites: &[Site],
    lower_pin: bool,
) -> i32 {
    if sites.is_empty() {
        eprintln!(
            "casts: zero sites, so there is no list to write. The rule did not fire - the lint is \
             probably not enabled in the run that produced this - and writing what it found would \
             replace {} rows with none. A measurement of nothing does not become the list",
            rows.len()
        );
        return 1;
    }
    let now: BTreeSet<&str> = sites.iter().map(|s| s.key.as_str()).collect();
    let mut out = String::from(
        "# Every cast clippy can prove can lose bits, and why it is safe.\n\
         #\n\
         # A row says `limit:` with the ceiling that makes it safe, `cannot:` with the reason it\n\
         # cannot lose a bit, or `legacy: not examined` for one nobody has looked at. The legacy\n\
         # count may only go down. Rewritten by `cargo xtask casts --write`.\n",
    );
    // What the rewrite would leave saying nobody has looked: the surviving rows
    // that still say it, plus every key that arrives without a reason. A count
    // below the pin is a repair, and a repair lowers the pin in the same change.
    let legacy_after = rows
        .iter()
        .filter(|(k, r)| now.contains(k.as_str()) && r.starts_with("legacy:"))
        .count()
        + sites.iter().filter(|s| !rows.contains_key(&s.key)).count();
    if legacy_after < LEGACY_PIN && !lower_pin {
        eprintln!(
            "casts: this rewrite would leave {legacy_after} rows saying nobody has looked, below \
             the pin of {LEGACY_PIN}. A pin above the tree measures nothing, so the pin comes down \
             with the rows - edit LEGACY_PIN in this file to {legacy_after}, or pass --lower-pin if \
             you are lowering it in the same change. Nothing was written"
        );
        return 1;
    }
    let mut arrived = 0usize;
    let mut left = 0usize;
    for k in rows.keys() {
        if !now.contains(k.as_str()) {
            left += 1;
            eprintln!("casts: gone   {k}");
        }
    }
    for key in &now {
        match rows.get(*key) {
            Some(r) => {
                out.push_str(key);
                out.push('\t');
                out.push_str(r);
                out.push('\n');
            }
            None => {
                arrived += 1;
                eprintln!("casts: new    {key}");
                out.push_str(key);
                out.push_str("\tlegacy: not examined\n");
            }
        }
    }
    if let Err(e) = std::fs::write(path, out) {
        eprintln!("casts: cannot write {}: {e}", path.display());
        return 2;
    }
    println!(
        "casts: {} rows written, {arrived} new, {left} gone",
        now.len()
    );
    if legacy_after > LEGACY_PIN {
        eprintln!(
            "casts: {legacy_after} of those rows say nobody has looked, above the pin of \
             {LEGACY_PIN}; `cargo xtask casts` refuses this list until the {arrived} new row(s) say \
             why they are safe. Written, because a row that is in the list and wrong is a row \
             somebody can find"
        );
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A run that finished and failed: the count it would print is the count of a
    /// failed compile, and it is refused rather than read.
    #[test]
    fn a_run_that_failed_is_red() {
        let code = verdict(
            "cargo",
            Run { started: Ok(()), ok: false, code: Some(1), stdout: Vec::new() },
        )
        .err()
        .expect("a clippy that exited non-zero is not a measurement");
        assert_eq!(code, 1, "a failed run is red");
    }

    /// A run that never started: no toolchain, or a cargo that is not there. The
    /// gate cannot measure, so it says so rather than reading an empty stream.
    #[test]
    fn a_run_that_could_not_start_is_red() {
        let code = verdict(
            "cargo",
            Run {
                started: Err("No such file or directory (os error 2)".to_string()),
                ok: false,
                code: None,
                stdout: Vec::new(),
            },
        )
        .err()
        .expect("a program that did not start is not a measurement");
        assert_eq!(code, 2, "a program that could not be started is red");
    }

    /// A `cargo` that is not on this machine at all, through the real spawn: the
    /// half of the check a test cannot build by hand.
    #[test]
    fn a_cargo_that_is_not_there_is_red() {
        let code = capture_with_program("cargo-that-rutrix-does-not-install")
            .err()
            .expect("a program that does not exist is not a measurement");
        assert_eq!(code, 2, "a program that could not be started is red");
    }

    /// A run that finished, exited zero, and named no cast: clippy measured
    /// nothing. That stream is a measurement of nothing, and the check that reads
    /// it has to be red rather than empty-and-therefore-fine.
    #[test]
    fn a_run_that_named_nothing_is_red_at_the_check() {
        let text = verdict(
            "cargo",
            Run { started: Ok(()), ok: true, code: Some(0), stdout: Vec::new() },
        )
        .expect("a run that exited zero is a run that finished");
        assert!(text.is_empty(), "the run wrote nothing to stdout");
        assert_eq!(
            check_text(&text),
            3,
            "a stream with no cast in it is a measurement of nothing: red, and red with its own \
             code, so a caller can tell it from a list that was measured and came out wrong"
        );
    }

    /// A run whose units were all fresh: cargo answered from the target directory
    /// and not from the tree. `--write` refuses it outright, and `--check` finds no
    /// cast in it and is red for that.
    #[test]
    fn a_warm_run_is_not_written_and_does_not_pass_the_check() {
        let text = verdict(
            "cargo",
            Run {
                started: Ok(()),
                ok: true,
                code: Some(0),
                stdout: b"{\"reason\":\"compiler-artifact\",\"fresh\":true}\n".to_vec(),
            },
        )
        .expect("a run that exited zero is a run that finished");
        let (fresh, total) = crate::clippy_sites::units(&text);
        assert_eq!((fresh, total), (1, 1), "the run says every unit was fresh");
        assert!(!may_write(fresh, total), "--write refuses a warm run");
        assert!(may_write(0, total), "a cold run is written");
        assert_ne!(check_text(&text), 0, "a warm stream names no cast, so the check is red");
    }

    /// `--write` from a run that measured nothing would replace the whole list
    /// with its header. The rows are the measurement; a run that found none is
    /// not evidence that there are none.
    /// One expression in two functions is one row: the reason is about the code and not the
    /// place, and the list used to carry one row per function.
    #[test]
    fn one_expression_in_two_functions_is_one_row() {
        let dir = std::env::temp_dir().join(format!("casts-write-dedup-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("casts.txt");
        std::fs::write(&path, "").unwrap();
        let rows = read_rows(&path);
        let sites = vec![Site { key: "x as u8".to_string() }, Site { key: "x as u8".to_string() }];
        // `--lower-pin`: two rows cannot stay above a pin of 88, and the pin is not what this
        // test is about.
        let code = write_list(&path, &rows, &sites, true);
        assert_eq!(code, 0, "the write went through");
        let after = std::fs::read_to_string(&path).unwrap();
        let rows: Vec<&str> = after.lines().filter(|l| !l.starts_with('#')).collect();
        assert_eq!(rows.len(), 1, "the same expression twice is one row, and this wrote {rows:?}");
    }

    /// A list written before the key was the expression is read under the expression, one
    /// entry per line, so the check and the write agree about what the list holds.
    #[test]
    fn an_old_key_is_read_as_its_expression() {
        let dir = std::env::temp_dir().join(format!("casts-read-old-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("casts.txt");
        std::fs::write(
            &path,
            "crates/a/src/lib.rs::f | x as u8\tlimit: the value is masked\n\
             crates/a/src/lib.rs::g | x as u8\tlimit: the value is masked\n",
        )
        .unwrap();
        let rows = read_rows(&path);
        assert_eq!(rows.len(), 1, "two functions writing one expression is one entry: {rows:?}");
        assert_eq!(rows.get("x as u8").map(|r| r.as_str()), Some("limit: the value is masked"));
    }

    /// A `cannot:` is a claim about a line, and the check reads the claim's
    /// words against that line. Backticks are not a place: the sentence the gate
    /// used to accept for twenty-one rows names nothing, and it is refused here.
    /// The list the tree carries passes the two rules about a `cannot:`. A rule
    /// that only the fixtures satisfy is a rule about the fixtures.
    #[test]
    fn every_cannot_in_the_list_names_a_place_and_its_own_reason() {
        let root = crate::repo_root().expect("the repository root");
        let rows = read_rows(&root.join(LIST));
        assert!(!rows.is_empty(), "the list was read");
        let mut by_reason: std::collections::BTreeMap<String, Vec<String>> = Default::default();
        for (k, r) in &rows {
            if !r.starts_with("cannot:") {
                continue;
            }
            assert!(names_a_place(r, k, &root), "`{k}` says `{r}`, which names no place");
            by_reason.entry(r.clone()).or_default().push(k.clone());
        }
        for (reason, keys) in &by_reason {
            if keys.len() < 2 {
                continue;
            }
            for k in keys {
                assert!(
                    names_a_sibling(reason, k, keys),
                    "`{k}` shares a sentence with {keys:?} that does not say what tells them apart"
                );
            }
        }
    }

    /// A sentence may cover two rows when it says what separates them, and it
    /// may not be pasted across rows that it says nothing about. The pair in
    /// `gates/laws/casts.txt` names the other row; the twenty-one rows that said
    /// `test scaffolding or a debug counter` named none of theirs.
    #[test]
    fn a_shared_reason_has_to_say_what_tells_the_rows_apart() {
        let x = "let x: Vec<u32> = (0..ctx).map(|i| (i * 7 % 251) as u32).collect();".to_string();
        let y = "let y: Vec<u32> = (0..ctx).map(|i| ((i * 7 + 1) % 251) as u32).collect();".to_string();
        let keys = vec![x.clone(), y.clone()];
        let pair = "cannot: the value is `i * 7 % 251` (plus 1 in `y`) with `i < ctx`, and `ctx` \
                    is 4 in this test, so it is below 251 before the cast";
        assert!(names_a_sibling(pair, &x, &keys), "the row written from x names y");
        assert!(
            !names_a_sibling(pair, &y, &keys),
            "the row written from y names only itself, so the sentence is written from one side"
        );

        let many: Vec<String> = (0..21).map(|n| format!("let v{n} = x as u8;")).collect();
        let template = "cannot: test scaffolding or a debug counter: the value is built by the test \
                        that reads it (`a scaffold value is built by the test that reads it`)";
        assert!(
            !names_a_sibling(template, &many[0], &many),
            "a sentence on twenty-one rows names none of them"
        );
    }

    #[test]
    fn a_cannot_that_names_nothing_is_refused() {
        let dir = std::env::temp_dir().join(format!("casts-names-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("crates/burhan")).unwrap();
        std::fs::write(
            dir.join("crates/burhan/library.proofs"),
            "=== lm_the_box_is_the_activation_range\nstate: closed\n",
        )
        .unwrap();
        std::fs::create_dir_all(dir.join("crates/a/src")).unwrap();
        std::fs::write(dir.join("crates/a/src/lib.rs"), "fn f() {\n    x as u8;\n}\n").unwrap();

        let line = "let v = ((s >> 33) as i32 % 255 - 127) as i8;";
        assert!(
            !names_a_place(
                "cannot: test scaffolding or a debug counter: the value is built by the test \
                 that reads it (`a scaffold value is built by the test that reads it`)",
                line,
                &dir
            ),
            "a sentence in backticks that names nothing is refused"
        );
        assert!(
            names_a_place("cannot: `s` is a xorshift word, so `s >> 33` fits", line, &dir),
            "a word the line holds is a place"
        );
        assert!(
            names_a_place(
                "cannot: the bound is the library's (`lm_the_box_is_the_activation_range`)",
                line,
                &dir
            ),
            "an entry the library carries is a place"
        );
        assert!(
            names_a_place("cannot: the guard is on `crates/a/src/lib.rs:2`", line, &dir),
            "a line the tree has is a place"
        );
        assert!(
            !names_a_place("cannot: the guard is on `crates/a/src/lib.rs:900`", line, &dir),
            "a line past the end of the file is not a place"
        );
    }

    #[test]
    fn writing_from_a_run_that_measured_nothing_leaves_the_list_alone() {
        let dir = std::env::temp_dir().join(format!("casts-write-empty-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("casts.txt");
        let row = "crates/a/src/lib.rs::f | x as u8\tlegacy: not examined\n";
        std::fs::write(&path, row).unwrap();
        let rows = read_rows(&path);
        assert_eq!(rows.len(), 1, "the fixture row is the list before the write");

        let code = write_list(&path, &rows, &[], false);

        assert_ne!(code, 0, "a list written from no sites is red");
        let after = std::fs::read_to_string(&path).unwrap();
        assert_eq!(after, row, "the list is where it was");
    }
}
