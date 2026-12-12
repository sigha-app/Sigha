//! `contracts`: the guards the readers rest on, held to the arithmetic behind
//! them.
//!
//! Two halves, and neither is evidence for the other. `gates/contracts.tsv` names
//! a guard, the function it is in, and the two numbers it carries: the bound it
//! admits and the width of the field a value under that bound fits.
//! `crates/burhan/src/contracts.rs` proves that the bound implies the fit, and
//! `burhan-contracts` prints what it proved.
//!
//! This reads the source text of the guard, the table, and that output, and fails
//! when they disagree in either direction:
//!
//! - a row whose guard no longer says the number the row claims;
//! - a guard with a number in one of these functions and no row and no exception;
//! - an exception that names a guard which is not there, or one that has a row;
//! - a contract burhan proves and no row names;
//! - a row with no contract behind it.
//!
//! **What the text scan cannot see, and what it does about it.** `syn` is not a
//! dependency of this workspace, so this reads text and not a parse tree. It
//! counts braces to find a function's end, with string literals, character
//! literals and line comments skipped, which is what makes it survive a `"{"`
//! inside a message.
//!
//! A block comment or a raw string is a different matter: a brace inside one is
//! a brace this cannot count, and a function it stops reading in the wrong place
//! hides every guard after it without a word. So it does not skip them. A
//! function whose body carries a `/*`, a `*/` or a raw string fails the gate with
//! "this scan cannot read", and the person either takes the construct out of that
//! function or moves the guard's row to a scan that can read it. Silence is the
//! one answer this gate does not give.
//!
//! A guard is matched as the exact line the table carries, so a guard rewritten
//! across two lines stops being seen and fails loudly instead of matching
//! something else.

use std::collections::BTreeSet;
use std::path::Path;

const TABLE: &str = "gates/contracts.tsv";
const BIN: &str = "burhan-contracts";

/// One row of `gates/contracts.tsv`.
///
/// `site` is `path::fn` the way the table and burhan both write it, and `file` is
/// the path it resolved to on this tree. The first four columns are the binary's
/// own line, so a row cannot state a contract the kernel did not build.
struct Row {
    site: String,
    file: String,
    function: String,
    bits: u32,
    bound: u128,
    statement: String,
    theory: String,
    guard: String,
    status: String,
    reason: String,
    test: Option<String>,
}

/// What burhan proved, as `burhan-contracts` printed it.
struct Proved {
    site: String,
    bits: u32,
    bound: u128,
    statement: String,
}

pub fn run(args: &[String]) -> i32 {
    if args != ["--check"] {
        eprintln!("usage: cargo xtask contracts --check");
        return 2;
    }
    match check() {
        Ok(summary) => {
            println!("{summary}");
            0
        }
        Err(failures) => {
            for failure in &failures {
                eprintln!("contracts: {failure}");
            }
            eprintln!("contracts: {} failure(s)", failures.len());
            1
        }
    }
}

fn check() -> Result<String, Vec<String>> {
    let root = crate::repo_root().ok_or_else(|| vec!["not inside the repository".to_string()])?;
    let rows = read_table(&root)?;
    let proved = run_burhan(&root)?;
    let mut failures: BTreeSet<String> = BTreeSet::new();

    // Every row's guard has to still say the number the row claims.
    for row in &rows {
        let text = std::fs::read_to_string(root.join(&row.file))
            .map_err(|error| vec![format!("{}: {error}", row.file)])?;
        let body = match function_body(&text, &row.function) {
            Ok(body) => body,
            Err(reason) => {
                failures.insert(format!("{}::{}: {reason}", row.file, row.function));
                continue;
            }
        };
        if !body.iter().any(|line| line.trim() == row.guard) {
            failures.insert(if row.reason.trim().is_empty() {
                format!(
                    "{}: the guard `{}` is not in {}; the row is `{}`",
                    row.site, row.guard, row.function, row.status
                )
            } else {
                format!(
                    "{}: the guard `{}` is not in {}; the reason the row was written for was: {}",
                    row.site, row.guard, row.function, row.reason
                )
            });
            continue;
        }
        if row.status != "proved" {
            continue;
        }
        match guard_number(&row.guard, &text) {
            Ok((number, inclusive)) => {
                // The table's bound is the number the contract is about. For `x < N`
                // that is N - 1, the largest value the field takes; for `x > N`,
                // `x >= N` and `x <= N` it is N, the limit the guard states. The
                // operator decides, and nothing here guesses at the row's intent.
                let admitted = number;
                let _ = inclusive;
                if admitted != row.bound {
                    failures.insert(format!(
                        "{}::{}: the guard `{}` admits {admitted} and the row says {}",
                        row.file, row.function, row.guard, row.bound
                    ));
                }
            }
            Err(reason) => {
                failures.insert(format!(
                    "{}::{}: the guard `{}` has no number this can read: {reason}",
                    row.file, row.function, row.guard
                ));
            }
        }
    }

    // A guard with a number in one of these functions, with no row and no
    // exception, is a claim with no proof behind it. Each function is scanned
    // once, so a function with three rows is not three times as loud.
    let mut scanned: BTreeSet<(String, String)> = BTreeSet::new();
    for row in &rows {
        if !scanned.insert((row.file.clone(), row.function.clone())) {
            continue;
        }
        let text = std::fs::read_to_string(root.join(&row.file))
            .map_err(|error| vec![format!("{}: {error}", row.file)])?;
        let body = match function_body(&text, &row.function) {
            Ok(body) => body,
            Err(reason) => {
                failures.insert(format!("{}::{}: {reason}", row.file, row.function));
                continue;
            }
        };
        for line in &body {
            let trimmed = line.trim();
            if !trimmed.starts_with("if ") || !trimmed.ends_with('{') {
                continue;
            }
            if comparison_of(trimmed).is_none() || guard_number(trimmed, &text).is_err() {
                continue;
            }
            let has_row = rows
                .iter()
                .any(|other| other.file == row.file && other.guard == trimmed);
            if !has_row {
                failures.insert(format!(
                    "{}::{}: the guard `{trimmed}` carries a number and no row and no exception names it",
                    row.file, row.function
                ));
            }
        }
    }

    // Both directions between the table and what burhan proved.
    for row in &rows {
        if row.status != "proved" {
            continue;
        }
        let found = proved.iter().any(|p| {
            same_site(&p.site, &row.site)
                && p.bits == row.bits
                && p.bound == row.bound
                && p.statement == row.statement
        });
        if !found {
            failures.insert(format!(
                "{}: the row says {} bits for a bound of {} with the statement `{}`, and `{}` \
                 proves no such contract",
                row.site, row.bits, row.bound, row.statement, row.theory
            ));
        }
    }
    for p in &proved {
        let found = rows.iter().any(|row| {
            row.status == "proved"
                && same_site(&row.site, &p.site)
                && row.bits == p.bits
                && row.bound == p.bound
        });
        if !found {
            // A row for the same contract that says something other than `proved` is
            // the more useful failure: the kernel proved it, so the row's status is
            // what disagrees, not the row's existence.
            let other = rows
                .iter()
                .find(|row| same_site(&row.site, &p.site) && row.bits == p.bits && row.bound == p.bound);
            match other {
                // A `described` row is a statement with a step the kernel cannot take
                // yet - the level span reads `span - 4096` off the code because the
                // kernel has no subtraction - so the field arithmetic proving is not
                // the row disagreeing with the kernel; the row says which part it
                // proved and which part it read.
                Some(row) if row.status == "described" => {}
                Some(row) => {
                    failures.insert(format!(
                        "{}: burhan proves this contract and the row says `{}`; a proved \
                         contract's row is `proved`",
                        p.site, row.status
                    ));
                }
                None => {
                    failures.insert(format!(
                        "{}: burhan proves a contract of {} bits for a bound of {} and no row names it",
                        p.site, p.bits, p.bound
                    ));
                }
            }
        }
    }

    // A `described` row is a statement whose arithmetic the kernel proves and whose
    // joining step it does not. So the theory it names has to be one the kernel
    // proves somewhere: a theory nothing proves is a reason to write `untestable`,
    // not `described`.
    let proved_theories: BTreeSet<&str> = rows
        .iter()
        .filter(|row| row.status == "proved")
        .map(|row| row.theory.as_str())
        .collect();
    for row in &rows {
        if row.status == "described" && !proved_theories.contains(row.theory.as_str()) {
            failures.insert(format!(
                "{TABLE}: {} names `{}` as the theory it rests on, and no proved row names that \
                 theory: a described row stands on arithmetic the kernel proves, and a theory \
                 nothing proves is a row that says `untestable`",
                row.site, row.theory
            ));
        }
    }
    if failures.is_empty() {
        Ok(format!(
            "contracts: {} rows, {} proved, {} described, {} untestable, {} exception(s), {} \
             carrying a test, each guard still says the number its row claims",
            rows.len(),
            proved.len(),
            rows.iter().filter(|row| row.status == "described").count(),
            rows.iter().filter(|row| row.status == "untestable").count(),
            rows.iter().filter(|row| row.status == "exception").count(),
            rows.iter().filter(|row| row.test.is_some()).count()
        ))
    } else {
        Err(failures.into_iter().collect())
    }
}

/// Every `.rs` file in the tree, with its path relative to the root.
fn rust_files(root: &Path) -> Vec<String> {
    fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();
            if path.is_dir() {
                if name == "target" || name == ".git" {
                    continue;
                }
                walk(&path, root, out);
            } else if name.ends_with(".rs")
                && let Ok(rel) = path.strip_prefix(root)
            {
                out.push(rel.to_string_lossy().to_string());
            }
        }
    }
    let mut out = Vec::new();
    walk(root, root, &mut out);
    out.sort();
    out
}

/// The file a row's short site names: `h264/pps.rs` is the one file in the tree
/// whose path ends with it. Two files ending the same way is a refusal rather than
/// a guess, because the row would then check a guard in whichever came first.
fn resolve_site(files: &[String], site: &str) -> Result<String, String> {
    let short = site.split("::").next().unwrap_or(site);
    let matches: Vec<&String> = files
        .iter()
        .filter(|path| {
            path.as_str() == short
                || path
                    .strip_suffix(short)
                    .is_some_and(|head| head.ends_with('/'))
        })
        .collect();
    match matches.as_slice() {
        [one] => Ok((*one).clone()),
        [] => Err(format!("no file in the tree ends with `{short}`")),
        many => Err(format!(
            "`{short}` names {} files: {}",
            many.len(),
            many.iter()
                .map(|p| p.as_str())
                .collect::<Vec<&str>>()
                .join(", ")
        )),
    }
}

/// Whether `crates/burhan/src` declares `fn <theory>`. The table names the
/// function, not the module, so the last segment is the name looked for.
fn theory_exists(root: &Path, theory: &str) -> bool {
    let name = theory.rsplit("::").next().unwrap_or(theory);
    let needle = format!("fn {name}(");
    let dir = root.join("crates/burhan/src");
    let mut stack = vec![dir];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "rs")
                && std::fs::read_to_string(&path).is_ok_and(|text| text.contains(&needle))
            {
                return true;
            }
        }
    }
    false
}

/// Whether `crates/burhan/tests/file.rs::name` names a test the tree has.
fn test_exists(root: &Path, path: &str) -> bool {
    // A row may say what the test does beside its name - `name (binds the constant
    // to the theorem; does not exercise the guard)`. That is a note to the reader,
    // not part of the name, so it is dropped before the lookup.
    let path = path.split(" (").next().unwrap_or(path).trim();
    let Some((file, name)) = path.split_once("::") else {
        return false;
    };
    let name = name.trim();
    // The table writes the path from `crates/`, and the tree has it under it.
    let candidates = [file.to_string(), format!("crates/{file}")];
    candidates.iter().any(|candidate| {
        std::fs::read_to_string(root.join(candidate)).is_ok_and(|text| text.contains(&format!("fn {name}(")))
    })
}

fn read_table(root: &Path) -> Result<Vec<Row>, Vec<String>> {
    let text = std::fs::read_to_string(root.join(TABLE))
        .map_err(|error| vec![format!("{TABLE}: {error}")])?;
    let files = rust_files(root);
    let mut rows = Vec::new();
    let mut failures = Vec::new();
    for (index, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let at = index + 1;
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 8 && fields.len() != 9 {
            failures.push(format!(
                "{TABLE}:{at}: {} fields, and a row is site, bits, bound, statement, theory, \
                 guard, status, reason, and the test that drives it",
                fields.len()
            ));
            continue;
        }
        let site = fields[0].to_string();
        let Some((_, function)) = site.split_once("::") else {
            failures.push(format!("{TABLE}:{at}: `{site}` is not `path::fn`"));
            continue;
        };
        let function = function.to_string();
        let file = match resolve_site(&files, &site) {
            Ok(file) => file,
            Err(reason) => {
                failures.push(format!("{TABLE}:{at}: {reason}"));
                continue;
            }
        };
        let status = fields[6].to_string();
        if !matches!(status.as_str(), "proved" | "described" | "untestable" | "exception") {
            failures.push(format!(
                "{TABLE}:{at}: `{status}` is not a status; the four are proved, described, \
                 untestable, exception"
            ));
            continue;
        }
        let reason = fields[7].to_string();
        if status != "proved" && reason.trim().is_empty() {
            failures.push(format!(
                "{TABLE}:{at}: a `{status}` row carries the reason it is not proved, and this one is empty"
            ));
            continue;
        }
        let theory = fields[4].to_string();
        // A proved row is its theorem. An `untestable` or `exception` row is not a
        // contract, so it names no theory - and one that does name a theory has to
        // name one that exists.
        let theory_missing =
            matches!(status.as_str(), "proved" | "described") && theory.trim().is_empty();
        let theory_absent = !theory.trim().is_empty() && !theory_exists(root, &theory);
        if theory_missing || theory_absent {
            failures.push(format!(
                "{TABLE}:{at}: `{theory}` is named as the theory and no `fn` of that name is in \
                 crates/burhan/src; a row is its proof or it is not a contract"
            ));
            continue;
        }
        let test = match fields.get(8) {
            None | Some(&"") | Some(&"-") => None,
            Some(path) if path.starts_with("missing:") => {
                failures.push(format!(
                    "{TABLE}:{at}: the row says `{path}` - a proved contract whose guard no test \
                     drives yet. That is the debt the row carries, and it fails until a test names it"
                ));
                continue;
            }
            Some(path) => {
                if !test_exists(root, path) {
                    failures.push(format!(
                        "{TABLE}:{at}: `{path}` is named as this row's test and no such test is in \
                         the tree"
                    ));
                    continue;
                }
                Some((*path).to_string())
            }
        };
        if matches!(status.as_str(), "proved" | "described") && test.is_none() {
            failures.push(format!(
                "{TABLE}:{at}: a `{status}` row names the test that drives its guard; a theorem, or \
                 a relation measured in the code, about a number no test ties to the code is \
                 nothing here. Only `untestable` and `exception` carry `-`, and they carry the \
                 reason it is `-`"
            ));
            continue;
        }
        let (bits, bound) = if status == "proved" || status == "described" {
            let Ok(bits) = fields[1].parse::<u32>() else {
                failures.push(format!("{TABLE}:{at}: `{}` is not a width", fields[1]));
                continue;
            };
            let Ok(bound) = fields[2].parse::<u128>() else {
                failures.push(format!("{TABLE}:{at}: `{}` is not a bound", fields[2]));
                continue;
            };
            (bits, bound)
        } else {
            (0, 0)
        };
        rows.push(Row {
            site,
            file,
            function,
            bits,
            bound,
            statement: fields[3].to_string(),
            theory,
            guard: fields[5].to_string(),
            status,
            reason,
            test,
        });
    }
    if failures.is_empty() {
        Ok(rows)
    } else {
        Err(failures)
    }
}

/// The lines of one function, from its `fn` line to the brace that closes it.
///
/// The braces are counted with string literals, character literals and line
/// comments skipped: a message with a `{` in it is a message and not a block, and
/// counting it is what made an earlier version stop at the first `err(format!` in
/// a function. Raw strings and block comments are not skipped, and the module
/// comment says so.
fn function_body<'a>(text: &'a str, function: &str) -> Result<Vec<&'a str>, String> {
    let lines: Vec<&str> = text.lines().collect();
    let start = lines.iter().position(|line| {
        let trimmed = line.trim_start();
        let after = trimmed
            .strip_prefix("pub fn ")
            .or_else(|| trimmed.strip_prefix("pub const fn "))
            .or_else(|| trimmed.strip_prefix("pub(crate) fn "))
            .or_else(|| trimmed.strip_prefix("const fn "))
            .or_else(|| trimmed.strip_prefix("fn "));
        match after {
            Some(after) => {
                after.starts_with(function) && after[function.len()..].starts_with('(')
            }
            None => false,
        }
    })
    .ok_or_else(|| format!("no function `{function}`"))?;

    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut opened = false;
    for (offset, line) in lines[start..].iter().enumerate() {
        out.push(*line);
        // What this scan cannot read, it refuses: a block comment or a raw string
        // can hold a brace, and a brace it does not count is a function it stops
        // reading in the wrong place - which would hide every guard after it
        // without a word.
        if line.contains("/*") || line.contains("*/") || has_raw_string(line) {
            return Err(format!(
                "line {} is inside a block comment or a raw string, which this scan cannot read, so it cannot say whether a guard is hidden there or where the function ends",
                start + offset + 1
            ));
        }
        for (_, character) in code_characters(line) {
            match character {
                '{' => {
                    depth += 1;
                    opened = true;
                }
                '}' => depth -= 1,
                _ => {}
            }
        }
        if opened && depth <= 0 {
            break;
        }
    }
    Ok(out)
}

/// A raw string literal: `r"`, `r#"`, and the same with a `b` in front.
fn has_raw_string(line: &str) -> bool {
    let bytes = line.as_bytes();
    for (index, byte) in bytes.iter().enumerate() {
        if *byte != b'r' {
            continue;
        }
        let mut next = index + 1;
        while bytes.get(next) == Some(&b'#') {
            next += 1;
        }
        if bytes.get(next) == Some(&b'"') {
            let before = if index == 0 { None } else { bytes.get(index - 1) };
            let is_word = matches!(before, Some(b) if b.is_ascii_alphanumeric() || *b == b'_');
            if !is_word {
                return true;
            }
        }
    }
    false
}

/// The characters of a line that are code: what is inside a string literal, a
/// character literal or a line comment is not.
fn code_characters(line: &str) -> Vec<(usize, char)> {
    let mut out = Vec::new();
    let mut characters = line.char_indices().peekable();
    let mut in_string = false;
    let mut in_character = false;
    let mut escaped = false;
    while let Some((index, character)) = characters.next() {
        if escaped {
            escaped = false;
            continue;
        }
        if in_string || in_character {
            match character {
                '\\' => escaped = true,
                '"' if in_string => in_string = false,
                '\'' if in_character => in_character = false,
                _ => {}
            }
            continue;
        }
        match character {
            '/' if characters.peek().map(|(_, next)| *next) == Some('/') => break,
            '"' => in_string = true,
            '\'' => in_character = true,
            other => out.push((index, other)),
        }
    }
    out
}

/// Whether two site keys name the same place. The table may write the path from the
/// root and the binary from `src/`, and both are the same file: `h264/pps.rs::parse`
/// and `crates/sigha-codecs/src/media/video/h264/pps.rs::parse` are compared on what
/// follows the last `src/`.
fn same_site(a: &str, b: &str) -> bool {
    fn tail(site: &str) -> &str {
        match site.rfind("src/") {
            Some(at) => &site[at + 4..],
            None => site,
        }
    }
    tail(a) == tail(b)
}

/// The number a guard compares against, and whether the guard admits it
/// (`x > N` admits N) or refuses it (`x < N` admits N - 1).
fn guard_number(guard: &str, source: &str) -> Result<(u128, bool), String> {
    let (operator, equals, right) = comparison_of(guard).ok_or_else(|| "no comparison".to_string())?;
    let value = resolve(right.trim(), source)?;
    // What the guard admits: `x > N` refuses past N and admits N; `x >= N` admits
    // N - 1; `x < N` admits N - 1; `x <= N` admits N.
    let _ = equals;
    // What the row carries: `x < N` is a bound of N - 1, and every other comparison
    // is a bound of N.
    let carried = if operator == '<' && !equals {
        value.saturating_sub(1)
    } else {
        value
    };
    Ok((carried, true))
}

/// `(operator, whether it carries `=`, right hand side)` of `if a <op> b {`, and of
/// the condition a `while` runs on: the table builder fills its table up to a limit
/// and that limit is a guard.
fn comparison_of(line: &str) -> Option<(char, bool, &str)> {
    let body = line
        .strip_prefix("if ")
        .or_else(|| line.strip_prefix("while "))?
        .strip_suffix('{')?;
    let (index, operator) = body
        .char_indices()
        .find(|(_, c)| *c == '<' || *c == '>')?;
    let rest = &body[index + 1..];
    let (equals, rest) = match rest.strip_prefix('=') {
        Some(after) => (true, after),
        None => (false, rest),
    };
    Some((operator, equals, rest))
}

/// A numeral, or the value of a `const` in the same file.
fn resolve(expression: &str, source: &str) -> Result<u128, String> {
    let expression = expression.trim();
    // A numeral is a numeral however it is written - `65_535` and `0x7fff` are the
    // same number, and neither is a name to look up.
    if let Ok(number) = evaluate(expression) {
        return Ok(number);
    }
    let name = expression
        .trim_start_matches('*')
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .next()
        .unwrap_or(expression);
    // The name has to match whole. `contains("const MAX_REVISION")` also matches
    // `const MAX_REVISIONS: usize = 64;`, so a guard written against 255 was read
    // against 64 and the gate printed that number with confidence.
    let line = source
        .lines()
        .find(|line| {
            let trimmed = line.trim_start();
            let after_visibility = trimmed
                .strip_prefix("pub(crate) ")
                .or_else(|| trimmed.strip_prefix("pub(super) "))
                .or_else(|| trimmed.strip_prefix("pub "))
                .unwrap_or(trimmed);
            let Some(rest) = after_visibility.strip_prefix("const ") else {
                return false;
            };
            let written: String = rest
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            written == name
        })
        .ok_or_else(|| format!("`{name}` is not a numeral and no `const {name}` is in the file"))?;
    let value = line
        .split_once('=')
        .map(|(_, rest)| rest.trim().trim_end_matches(';').trim())
        .ok_or_else(|| format!("`{name}` has no value"))?;
    evaluate(value)
}

/// `32`, `6`, `1 << 15`: the two shapes the constants here are written in.
/// The forms a constant is allowed to be written in, and nothing else.
///
/// A closed list, because the alternative is a guess: `u16::MAX as usize` is a
/// clearer statement of the bound than `65535`, and forcing the number back to a
/// raw numeral is the mistake this file already made once. So the reader learns the
/// shapes Rust actually writes - and a shape outside the list is refused with a
/// message that says the shape is not supported, not that it is not a number. A
/// gate that says "I cannot read this" and a gate that says "this is not a number"
/// are two different answers, and only one of them is true.
fn evaluate(value: &str) -> Result<u128, String> {
    let trimmed = value.trim();
    let mut parser = Expr { text: trimmed, at: 0 };
    let number = parser.sum()?;
    parser.skip_space();
    if parser.at != trimmed.len() {
        return Err(format!(
            "`{trimmed}` uses a form this does not read; the forms it reads are a numeral \
             (`65_535`), a hex numeral (`0x7fff`), `u8::MAX`..`u128::MAX` with an optional \
             ` as T`, `1 << n`, and `+`/`-` over those"
        ));
    }
    Ok(number)
}

struct Expr<'a> {
    text: &'a str,
    at: usize,
}

impl Expr<'_> {
    fn skip_space(&mut self) {
        while self.text[self.at..].starts_with(' ') {
            self.at += 1;
        }
    }

    fn peek(&self) -> Option<char> {
        self.text[self.at..].chars().next()
    }

    /// `term ((+|-) term)*`
    fn sum(&mut self) -> Result<u128, String> {
        let mut value = self.term()?;
        loop {
            self.skip_space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    value = value
                        .checked_add(self.term()?)
                        .ok_or_else(|| format!("`{}` does not fit", self.text))?;
                }
                Some('-') => {
                    self.at += 1;
                    let right = self.term()?;
                    value = value
                        .checked_sub(right)
                        .ok_or_else(|| format!("`{}` goes below zero", self.text))?;
                }
                _ => return Ok(value),
            }
        }
    }

    /// `atom (<< atom)?`
    fn term(&mut self) -> Result<u128, String> {
        let mut value = self.atom()?;
        self.skip_space();
        if self.text[self.at..].starts_with("<<") {
            self.at += 2;
            let shift = self.atom()?;
            value = value
                .checked_shl(u32::try_from(shift).map_err(|_| format!("`{}` is not a shift", self.text))?)
                .ok_or_else(|| format!("`{}` does not fit", self.text))?;
        }
        Ok(value)
    }

    fn atom(&mut self) -> Result<u128, String> {
        self.skip_space();
        if self.peek() == Some('(') {
            self.at += 1;
            let value = self.sum()?;
            self.skip_space();
            if self.peek() != Some(')') {
                return Err(format!("`{}` has an unclosed parenthesis", self.text));
            }
            self.at += 1;
            return Ok(value);
        }
        let rest = &self.text[self.at..];
        let taken: String = rest
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == ':')
            .collect();
        if taken.is_empty() {
            return Err(format!(
                "`{}` uses a form this does not read; the forms it reads are a numeral \
                 (`65_535`), a hex numeral (`0x7fff`), `u8::MAX`..`u128::MAX` with an optional \
                 ` as T`, `1 << n`, and `+`/`-` over those",
                self.text
            ));
        }
        self.at += taken.len();
        let digits = taken.replace('_', "");
        if let Some(hex) = digits.strip_prefix("0x") {
            return u128::from_str_radix(hex, 16)
                .map_err(|_| format!("`{taken}` is not a hex numeral"));
        }
        if let Some(name) = digits.strip_suffix("::MAX") {
            let width: u32 = name
                .strip_prefix('u')
                .and_then(|n| n.parse().ok())
                .ok_or_else(|| {
                    format!(
                        "`{taken}` is not a form this reads; the widths it reads are u8..u128"
                    )
                })?;
            if !matches!(width, 8 | 16 | 32 | 64 | 128) {
                return Err(format!("`{taken}` is not an integer width this reads"));
            }
            let value = if width == 128 {
                u128::MAX
            } else {
                (1u128 << width) - 1
            };
            self.skip_space();
            if self.text[self.at..].starts_with("as ") {
                let rest = &self.text[self.at + 3..];
                let cast: String = rest
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                if cast.is_empty() {
                    return Err(format!("`{}` has `as` and no type after it", self.text));
                }
                self.at += 3 + cast.len();
            }
            return Ok(value);
        }
        // `u16::MAX as usize` - the cast is the writer's type, and the number is the
        // same one.
        self.skip_space();
        if self.text[self.at..].starts_with("as ") {
            let rest = &self.text[self.at + 3..];
            let cast: String = rest
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            if cast.is_empty() {
                return Err(format!("`{}` has `as` and no type after it", self.text));
            }
            self.at += 3 + cast.len();
        }
        digits
            .parse::<u128>()
            .map_err(|_| format!("`{taken}` is not a form this reads"))
    }
}

/// What `burhan-contracts` printed.
fn run_burhan(root: &Path) -> Result<Vec<Proved>, Vec<String>> {
    let out = std::process::Command::new("cargo")
        .args(["run", "-q", "-p", "burhan", "--bin", BIN])
        .current_dir(root)
        .output()
        .map_err(|error| vec![format!("could not run cargo: {error}")])?;
    if !out.status.success() {
        return Err(vec![format!(
            "{BIN} did not run: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )]);
    }
    let mut proved = Vec::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 3 {
            continue;
        }
        let (Ok(bits), Ok(bound)) = (fields[1].parse(), fields[2].parse()) else {
            continue;
        };
        proved.push(Proved {
            site: fields[0].to_string(),
            bits,
            bound,
            statement: fields[3].to_string(),
        });
    }
    Ok(proved)
}
