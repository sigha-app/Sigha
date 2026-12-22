//! `cargo xtask decisions --check`: every decision the tree made carries the
//! number that made it, the date it was written down, and a pointer that resolves.
//!
//! A decision kept in an agent's working tree, in a chat, or in a wake prompt is a
//! decision the next agent re-makes. `docs/DECISIONS.md` is the table of the ones
//! that changed this tree, and this gate is what keeps the table from rotting into
//! a place where things are quietly blessed.
//!
//! Three things are refused, and they are the three ways a row can be an opinion
//! dressed as a record:
//!
//! - no date: nobody can tell whether the row describes the tree in front of them;
//! - no number: "faster", "cleaner" and "smaller" are not measurements, and a row
//!   that names one is a preference the tree cannot be held to;
//! - a pointer that does not resolve: a row whose evidence names a file or a
//!   library entry that is not here is a citation of something that never existed,
//!   or of something that left.
//!
//! WHAT IT DOES NOT DO, and the file says so too: it does not check that a number
//! is true. A row whose pointer resolves and whose number went stale passes. That
//! is not a corner case - the first draft of the table carried `proved 612` against
//! a tree that read 617, `326` rows against a file of 327, and a count of entries
//! closed by the identity that came from a filter nobody could reproduce. All three
//! resolved, and all three were wrong.
//!
//! So one column is read: where a row names a metric in backticks, the gate reads
//! the number out of the file and refuses a row that does not state it. The metrics
//! are the ones that can be counted without a compiler - `trust:proved`,
//! `trust:kernel_rules`, `trust:named`, `trust:unnamed`, `trust:steps`,
//! `trust:aux_vars` from `gates/trust.tsv`, and `unclosed:rows` and
//! `tautologies:rows` from the row count of those two files. Everything else in a
//! number column is prose the gate cannot read, and a row that states no metric is
//! exactly as trustworthy as its author.
//!
//! The number is read where the row writes it beside the metric's own label -
//! `<label> <digits>` or `<digits> <label>` - and a number anywhere else in the cell is
//! not the row stating that metric. The first draft matched the cell as a whole, and a
//! row that said `named 34` and `then to 35` two clauses later was green over a stale
//! number: a gate that passes on the wrong number is worse than no gate, because it is
//! the one a reader trusts.
//!
//! One hole is left open and named rather than hidden: a metric is read only where a row
//! names it in backticks, so dropping the token opts the row out. `docs/DECISIONS.md`
//! states it.
//!
//! `--write` is the one mode that edits the table, and it is narrow: a metric row that
//! states `<label> <digits>` (`named 34`) is rewritten from the file, and a row that
//! states its number some other way is refused rather than guessed at. The number was
//! typed by hand twice and went stale twice; the writer is why it does not happen a
//! third time.
//!
//! The evidence column is free text with one rule: a token in backticks that looks
//! like a path has to exist under the root, and at least one token in the row has
//! to name an existing path or an entry in `crates/burhan/library.proofs`. A row
//! that names only a pull request number is refused with everything else: the
//! number of a pull request is not a file the next reader can open.

use std::collections::BTreeSet;
use std::path::Path;

const DOC: &str = "docs/DECISIONS.md";
const LIBRARY: &str = "crates/burhan/library.proofs";
const TRUST: &str = "gates/trust.tsv";
const UNCLOSED: &str = "gates/unclosed.tsv";
const TAUTOLOGIES: &str = "gates/tautologies.tsv";
/// date, decision, why, the number, the evidence.
const COLUMNS: usize = 5;

/// Every entry name in the library: a line that starts with `=== `.
fn entries(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(text) = std::fs::read_to_string(root.join(LIBRARY)) else { return out };
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("=== ") {
            out.insert(name.trim().to_string());
        }
    }
    out
}

/// The rows of a table file that are not comments and not blank.
fn rows_of(root: &Path, file: &str) -> Option<usize> {
    let text = std::fs::read_to_string(root.join(file)).ok()?;
    Some(text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).count())
}

/// The value a named row of `gates/trust.tsv` carries.
fn trust_value(root: &Path, name: &str) -> Option<usize> {
    let text = std::fs::read_to_string(root.join(TRUST)).ok()?;
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let mut f = line.split('\t');
        if f.next() == Some(name) {
            return f.next().and_then(|v| v.trim().parse().ok());
        }
    }
    None
}

/// The number a metric token names, or `None` when the token is not a metric.
fn metric(root: &Path, token: &str) -> Option<Option<usize>> {
    let (file, key) = token.split_once(':')?;
    let value = match (file, key) {
        ("trust", name) => trust_value(root, name),
        ("unclosed", "rows") => rows_of(root, UNCLOSED),
        ("tautologies", "rows") => rows_of(root, TAUTOLOGIES),
        _ => return None,
    };
    Some(value)
}

/// `YYYY-MM-DD`, and a day that the month actually has.
fn is_date(s: &str) -> bool {
    if !s.is_ascii() {
        return false;
    }
    let b = s.as_bytes();
    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {
        return false;
    }
    let num = |from: usize, to: usize| -> Option<u32> {
        let part = &s[from..to];
        if part.bytes().all(|c| c.is_ascii_digit()) { part.parse().ok() } else { None }
    };
    let (Some(y), Some(m), Some(d)) = (num(0, 4), num(5, 7), num(8, 10)) else { return false };
    if !(1..=12).contains(&m) || d == 0 {
        return false;
    }
    let leap = (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
    let days = match m {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        _ if leap => 29,
        _ => 28,
    };
    d <= days
}

fn has_digit(s: &str) -> bool {
    s.bytes().any(|c| c.is_ascii_digit())
}

/// The backticked spans in a cell, in order.
fn quoted(cell: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = cell;
    while let Some(open) = rest.find('`') {
        let after = &rest[open + 1..];
        let Some(close) = after.find('`') else { break };
        out.push(after[..close].trim().to_string());
        rest = &after[close + 1..];
    }
    out
}

/// A token that reads as a path: it has a separator, or one of the tree's own
/// extensions. Anything else is a word, and a word is not a citation.
fn looks_like_path(t: &str) -> bool {
    t.contains('/')
        || [".md", ".rs", ".tsv", ".txt", ".proofs", ".yml", ".toml", ".sh"]
            .iter()
            .any(|e| t.ends_with(e))
}

/// The cells of one table row, or `None` when the line is not a row.
fn cells(line: &str) -> Option<Vec<String>> {
    let line = line.trim();
    if !line.starts_with('|') {
        return None;
    }
    let inner = line.trim_start_matches('|').trim_end_matches('|');
    Some(inner.split('|').map(|c| c.trim().to_string()).collect())
}

/// Where a row's cell sits inside the line: the offsets of the trimmed cell, so an edit
/// made against the cell lands in the line and not in the middle of another column.
fn cell_span(line: &str, index: usize) -> Option<(usize, usize)> {
    let bytes = line.as_bytes();
    let mut bounds: Vec<(usize, usize)> = Vec::new();
    let mut start = 0usize;
    for (at, byte) in bytes.iter().enumerate() {
        if *byte == b'|' {
            bounds.push((start, at));
            start = at + 1;
        }
    }
    bounds.push((start, bytes.len()));
    let (from, to) = *bounds.get(index)?;
    let slice = &line[from..to];
    let lead = slice.len() - slice.trim_start().len();
    let trimmed = slice.trim();
    Some((from + lead, from + lead + trimmed.len()))
}

/// The digits a row states for a metric's field. The number has to be written beside its
/// label - `<label> <digits>` or `<digits> <label>` - and a number elsewhere in the cell is
/// not the row stating this metric. That is the whole point: a cell that says `named 34`
/// and `then to 35` further along stated the stale number first, and a gate that accepted
/// the second one was green over a row that was wrong.
fn field(cell: &str, label: &str) -> Option<(usize, usize)> {
    let bytes = cell.as_bytes();
    let bounded = |at: usize| -> bool {
        at == 0 || !(bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_')
    };
    let ends = |at: usize| -> bool {
        at >= bytes.len() || !(bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_')
    };
    let mut from = 0;
    while let Some(at) = cell[from..].find(label) {
        let start = from + at;
        let end = start + label.len();
        if bounded(start) && ends(end) {
            // `<label> <digits>`
            if bytes.get(end) == Some(&b' ') {
                let rest = &cell[end + 1..];
                let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                if !digits.is_empty() && (digits.len() == rest.len() || !rest.as_bytes()[digits.len()].is_ascii_digit()) {
                    return Some((end + 1, end + 1 + digits.len()));
                }
            }
            // `<digits> <label>`
            if start >= 2 && bytes[start - 1] == b' ' {
                let head = &cell[..start - 1];
                let digits: String = head.chars().rev().take_while(|c| c.is_ascii_digit()).collect();
                if !digits.is_empty() {
                    let at = start - 1 - digits.len();
                    let before_ok = at == 0 || !bytes[at - 1].is_ascii_digit();
                    if before_ok {
                        return Some((at, start - 1));
                    }
                }
            }
        }
        from = start + 1;
    }
    None
}

pub fn run(args: &[String]) -> i32 {
    let write = args.iter().any(|a| a == "--write");
    if args.is_empty() || !args.iter().all(|a| a == "--check" || a == "--write") {
        eprintln!("decisions: the modes are --check and --write");
        return 2;
    }
    let root = crate::repo_root().unwrap_or_else(|| std::path::PathBuf::from("."));
    let path = root.join(DOC);
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("decisions: {DOC} cannot be read: {e}");
            return 2;
        }
    };
    let known = entries(&root);
    let mut failures: Vec<String> = Vec::new();
    let mut edits: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut rows = 0usize;
    let mut metrics = 0usize;
    let mut header_seen = false;
    for (i, line) in text.lines().enumerate() {
        let at = i + 1;
        let Some(c) = cells(line) else { continue };
        // The separator row: every cell is dashes.
        if c.iter().all(|x| !x.is_empty() && x.chars().all(|ch| ch == '-' || ch == ':')) {
            continue;
        }
        if !header_seen {
            header_seen = true;
            if c.len() != COLUMNS {
                failures.push(format!("{DOC}:{at}: the header has {} column(s), not {COLUMNS}", c.len()));
            }
            let lower: Vec<String> = c.iter().map(|x| x.to_ascii_lowercase()).collect();
            if !lower.iter().any(|x| x.contains("date")) || !lower.iter().any(|x| x.contains("number")) {
                failures.push(format!("{DOC}:{at}: the header names neither a date column nor a number column"));
            }
            continue;
        }
        rows += 1;
        if c.len() != COLUMNS {
            failures.push(format!("{DOC}:{at}: {} column(s), not {COLUMNS}", c.len()));
            continue;
        }
        let (date, decided, why, number, evidence) = (&c[0], &c[1], &c[2], &c[3], &c[4]);
        if !is_date(date) {
            failures.push(format!("{DOC}:{at}: `{date}` is not a date the calendar has"));
        }
        if decided.is_empty() {
            failures.push(format!("{DOC}:{at}: no decision"));
        }
        if why.is_empty() {
            failures.push(format!("{DOC}:{at}: no reason"));
        }
        if !has_digit(number) {
            failures.push(format!("{DOC}:{at}: no number (`{number}`)"));
        }
        let tokens = quoted(evidence);
        if tokens.is_empty() {
            failures.push(format!("{DOC}:{at}: no pointer; the evidence column names nothing"));
            continue;
        }
        let mut resolved = false;
        for t in &tokens {
            if looks_like_path(t) {
                if !root.join(t).exists() {
                    failures.push(format!("{DOC}:{at}: `{t}` is not in the tree"));
                } else {
                    resolved = true;
                }
            } else if let Some(value) = metric(&root, t) {
                match value {
                    None => failures.push(format!("{DOC}:{at}: `{t}` cannot be read out of the tree")),
                    Some(v) => {
                        metrics += 1;
                        let label = t.rsplit(':').next().unwrap_or(t);
                        match field(number, label) {
                            None => failures.push(format!(
                                "{DOC}:{at}: `{t}` reads {v} and the row does not write it as `{label} <digits>`; a number elsewhere in the cell is not this row stating this metric, so it stays red"
                            )),
                            Some((start, end)) => {
                                let stated: usize = number[start..end].parse().unwrap_or(usize::MAX);
                                if stated != v {
                                    let edit = match cell_span(line, COLUMNS - 1) {
                                        Some((cell, _)) => Some((i, cell + start, cell + end, v)),
                                        None => None,
                                    };
                                    match (write, edit) {
                                        (true, Some(edit)) => edits.push(edit),
                                        (true, None) => failures.push(format!(
                                            "{DOC}:{at}: `{t}` reads {v}, the row states {stated}, and the cell could not be found in the line to write it"
                                        )),
                                        (false, _) => failures.push(format!(
                                            "{DOC}:{at}: `{t}` reads {v} and the row states {stated}"
                                        )),
                                    }
                                }
                            }
                        }
                    }
                }
            } else if known.contains(t) {
                resolved = true;
            }
        }
        if !resolved {
            failures.push(format!(
                "{DOC}:{at}: nothing in the evidence column names a file that is here or an entry the library has"
            ));
        }
    }
    if !header_seen {
        eprintln!("decisions: {DOC} holds no table");
        return 1;
    }
    if write {
        if !failures.is_empty() {
            for f in failures.iter().take(30) {
                eprintln!("decisions: {f}");
            }
            eprintln!("decisions: nothing was written; the rows above are not a number --write can read");
            return 1;
        }
        let mut lines: Vec<String> = text.lines().map(|l| l.to_string()).collect();
        // From the end of a line backwards, so an earlier edit cannot move a later one.
        edits.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)));
        let mut written = 0usize;
        for (line, start, end, value) in &edits {
            let Some(text_line) = lines.get_mut(*line) else { continue };
            let (Some(before), Some(after)) = (text_line.get(..*start), text_line.get(*end..)) else {
                continue;
            };
            *text_line = format!("{before}{value}{after}");
            written += 1;
        }
        let mut out = lines.join("\n");
        if text.ends_with('\n') {
            out.push('\n');
        }
        if let Err(error) = std::fs::write(&path, out) {
            eprintln!("decisions: {DOC} cannot be written: {error}");
            return 2;
        }
        println!("decisions: {written} number(s) written into {DOC} from the tree; run `--check` for the verdict");
        return 0;
    }
    for f in failures.iter().take(30) {
        eprintln!("decisions: {f}");
    }
    if failures.is_empty() {
        println!(
            "decisions: {rows} row(s), every one with a date, a number and a pointer that resolves, and {metrics} metric(s) read out of the tree and stated"
        );
        0
    } else {
        eprintln!("decisions: {} failure(s) over {rows} row(s)", failures.len());
        1
    }
}
