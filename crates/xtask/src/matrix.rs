//! The claims matrix, checked in both directions.
//!
//! A cell is a `cell!` declaration in `crates/burhan`: the row, the column, the
//! state, the evidence, a risk, a shape and a note, written beside the theorem it
//! is about. `gates/matrix/unclaimed.tsv` is one line per theorem of the crate
//! that no cell names, with the reason it is not a cell, and
//! `gates/matrix/unbound-tests.tsv` is the same for a test. This command reads
//! all three and checks them against the tree.
//!
//! Why the cells are read out of the source and not out of a data file: the
//! matrix was `gates/matrix/burhan.tsv`, 66 cells in one file, and every theorem
//! pull request edited it. Measured on 12 December, every merge conflict across
//! the 34 open pull requests was in a shared data file - that tsv,
//! `gates/laws/*.txt`, `docs/lanes.md` - and none was in code. Collecting the
//! declarations at run time would take `inventory` or `linkme` and this tree
//! takes no third-party code, so the reader is this scan.
//!
//! A scan can lose a cell without saying so, which is what the rules below are
//! for, and each one exists because the other direction is invisible:
//!
//! - A declaration must be readable. The reader refuses a `cell!` it cannot
//!   parse, a field it does not know, a word that is not one of the vocabulary's,
//!   and a state whose shape or risk contradicts it. It never skips: a scan that
//!   skips what it does not understand reports a table it did not see.
//! - A cell is one claim. The same `(row, column)` declared twice is refused, and
//!   so is a place in the grid - `ROWS` by `COLUMNS` - that nobody declared,
//!   because the page would print `undefined` there and nobody would have decided
//!   it.
//! - A declaration the page does not carry is refused. The page check names the
//!   cell, so a renderer that drops a row, a column or a mark is a failure and not
//!   a page that looks complete.
//! - A cell's evidence must resolve. A `proved` cell names a theorem and the
//!   file it is in; a `refuted` cell names a test, because a counterexample
//!   nobody asserts is a claim and not a finding. A theorem that moved to
//!   another line is not a failure - the line is printed and the cell stands.
//! - A theorem's fingerprint must match the function it names. The evidence
//!   carries the digest of that function's own text, comments and whitespace
//!   removed, and the check recomputes it from the tree: a proof edited into
//!   proving something else fails the cell that claimed it, by name. A name and
//!   a line say a function is there; they say nothing about what it proves.
//!   `--print-digests` prints the fingerprint the tree has, and it is the same
//!   function the check compares with.
//! - Every function a proof is built out of carries a fingerprint: the cells'
//!   theorems in the declaration, and the helpers - the steps, rewrites and
//!   bridges no cell names - in `gates/matrix/helpers.tsv`. A helper with no row
//!   is a failure, because a function nobody fingerprinted can change and nothing
//!   is asked about it. The helpers are where most of the edges are: measured on
//!   this tree, a change to `le_elim` puts six cells on the suspect list and
//!   seven of the nine lines are one call away.
//! - A theorem must have a cell or a reason. Every `pub fn` in
//!   `crates/burhan/src` that returns a theorem is either a cell's evidence or
//!   a row in `unclaimed.tsv`, and a row whose theorem is now a cell is a list
//!   that stopped being true.
//! - The count cannot shrink. A matrix that loses cells is a matrix that
//!   stopped measuring.
//!
//! Every failure names the cell, not a line: a line moves, a cell does not.
//!
//! The page and the statements file are generated, and neither is in git. They
//! were, and every pull request regenerated them, so every pull request conflicted
//! with every other one on them. Measured on 12 December: 47 of the 50 open pull
//! requests conflicted on `.github/LANES.md` alone, and rebasing them with the
//! generated files resolved took the clean ones from 1 to 14. The two lists stay
//! in git - a reason is written by a person - and the two generated files are
//! written to `target/matrix/` and published by the run that checked them.
//!
//! `--check` therefore verifies what it just produced instead of comparing it with
//! a copy that every branch had to regenerate by hand. What that gives up is the
//! diff against the last commit: a renderer that changed its prose without
//! changing a cell is no longer refused, and it is visible in the published page
//! instead. What it keeps is every rule below, and the page itself: every row, one
//! mark per column, and each mark the state the declaration gives that cell.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::graph;
use crate::scan::digest_of;

const CELL_TREE: &str = "crates/burhan";
const RECORDS: &str = "gates/matrix/burhan-records.tsv";
const UNCLAIMED: &str = "gates/matrix/unclaimed.tsv";
const UNBOUND: &str = "gates/matrix/unbound-tests.tsv";

/// The tests that were removed, with the reason each went. An `owed` cell's
/// witness has to be in here: the word says the claim stands and the proof is
/// missing, and a record of the loss is what keeps it from reading as done.
const REMOVED: &str = "gates/matrix/removed-tests.tsv";
/// The fingerprints of the functions no cell names: the helpers a proof is built
/// out of. One row per function, `name<TAB>file<TAB>fingerprint`.
const HELPERS: &str = "gates/matrix/helpers.tsv";
const TESTS: &str = "crates/burhan/tests";
const SRC: &str = "crates/burhan/src";
const PAGE: &str = "target/matrix/burhan-matrix.md";
const STATEMENTS: &str = "target/matrix/burhan-statements.tsv";

/// The rows, in the order the page prints them. A row a declaration names and
/// this list does not is a row nobody decided where to put.
const ROWS: [&str; 6] = ["add", "mul", "le", "divmod", "pow", "z"];

/// The columns, in the order the page prints them. A column the data has and
/// this list does not is a column nobody decided where to put.
const COLUMNS: [&str; 11] = [
    "commutative",
    "associative",
    "distributive-left",
    "distributive-right",
    "identity",
    "cancellation",
    "monotone",
    "total",
    "distinct",
    "injective",
    "transport",
];

/// A matrix that loses cells stopped measuring. The floor is a minimum, not a
/// pin: cells may be added, and a cell may change state, but the two counts
/// below cannot go down without someone changing this line on purpose.
const FLOOR_CELLS: usize = 66;
/// Sixteen until `le/distinct` lost its witness: the test that proved it called
/// `le_antisym_at`, which left at `333e7b89`, and `<=` is the defined name
/// `Env::le` now. Fifteen until `z/identity` did: its only evidence was `z_refl`
/// in the library, a refused entry whose script never closed, and the entry is
/// deleted on the owner's instruction. Both withdrawals are in
/// `gates/matrix/withdrawn.tsv`, and the floor moves with the count the tool
/// prints - fourteen.
/// Twenty-six now. `mul/associative` was a cell whose proof was only a name:
/// the entry was already in the library and the cell cited `none("mul_assoc")`.
/// The rest are entries: the right distribution and the division by one at 4
/// steps each, the two integer laws at 5 and 7, the first power at 2, the two
/// transports of a division at 21 and 39, the integer distinction at 7, a
/// power's transport at 37, a division's two bounds at 35, and the two
/// monotone cells at 26 each, and comparability at 86. The withdrawals are out of
/// `gates/matrix/withdrawn.tsv`, and the floor moves with the count the tool
/// prints - twenty-six.
const FLOOR_PROVED: usize = 26;

/// The reasons a theorem is not a cell. A reason outside this list is a word
/// nobody defined, and the row is refused rather than counted.
const REASONS: [&str; 5] = ["rule", "structural", "instance", "applied", "pending"];

/// The reasons a test is not evidence for a cell.
const TEST_REASONS: [&str; 7] = [
    "rule",
    "structural",
    "kernel",
    "applied",
    "incidental",
    "report",
    "pending",
];

// `owed` is the fifth word and it says something none of the other four can: the
// claim stands and the witness is not in the tree. `proved` was doing that work
// for twenty cells whose evidence tests stopped compiling at `333e7b89`, and the
// citation gate could not see it because it compares line numbers rather than
// whether the witness builds. An `owed` cell must name the test it is owed by and
// that test must be recorded in `removed-tests.tsv` as owed, so the word cannot
// be used to make a claim quiet.
//
// `undefined` was the fourth word and it read as "nobody has decided yet" where
// the decision had been made: the property is not a property of that row. It is
// `not-a-shape` now, and the word `undefined` is refused by name below, so a
// branch that still writes it is told which word replaced it instead of being
// told it is not a state.
const STATES: [&str; 5] = ["proved", "refuted", "unwritten", "not-a-shape", "owed"];

/// The risks: the three a cell that is not proved can carry, and `-` on every
/// cell that is not `unwritten`. A risk on a proved cell is a number nobody
/// reads, and the page would not print it, so the reader refuses it.
const RISKS: [&str; 4] = ["1", "2", "3", "-"];

/// The records a proof leaves about a cell, in `gates/matrix/burhan-records.tsv`:
/// what an estimate said before the proof read it, what a statement said, and the
/// wording a proof has not yet had to read.
const RECORD_KINDS: [&str; 3] = ["wrong-estimate", "wrong-statement", "wording-review"];

/// The three answers a row gives about a bound: the tree proves one, has none, or
/// the row produces no value for a bound to be about.
const BOUNDS: [&str; 3] = ["proven", "none", "not-a-shape"];

/// One row's bound, as a `row_bound!` declaration wrote it.
#[derive(Debug)]
struct RowBound {
    row: String,
    bound: String,
    why: String,
    at: String,
}

/// The three category errors a cell can be. An `undefined` cell that does not
/// say which one it is has not been read, and a cell that is not `undefined`
/// cannot be any of them.
const SHAPES: [&str; 3] = ["order", "operation", "second-operation"];

/// One cell, as a `cell!` declaration wrote it.
///
/// The fields are text: the reader is a source scan, so the words arrive as the
/// author wrote them, and each one is checked against the vocabulary before it
/// reaches the page. `at` is where the declaration is, for a message that has to
/// point at one of two.
#[derive(Debug)]
struct Cell {
    row: String,
    column: String,
    state: String,
    evidence: String,
    risk: String,
    note: String,
    shape: String,
    at: String,
}

impl Cell {
    /// The name every message uses. A cell is `row/column` everywhere: in the
    /// declaration, in the generated page, and in a failure.
    fn name(&self) -> String {
        format!("{}/{}", self.row, self.column)
    }

    /// Everything the declaration said, in one line, for the fingerprint: two
    /// cell sets that differ anywhere must hash differently. The line the
    /// declaration is on is left out - a line moves and a cell does not.
    fn canonical(&self) -> String {
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}\n",
            self.name(),
            self.state,
            self.evidence,
            self.risk,
            self.shape,
            self.note
        )
    }
}

/// The seven fields a declaration carries, in the order a message lists them.
const FIELD_NAMES: [&str; 7] = ["row", "column", "state", "evidence", "risk", "shape", "note"];

/// A reader over the inside of one `cell!`.
///
/// It is not a Rust parser: it reads the one shape a declaration is written in,
/// and it answers an error for anything else rather than skipping to the next
/// field. Skipping is the failure this whole module exists to refuse - a scan
/// that walks past what it does not understand reports a table it did not see.
struct Fields<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Fields<'a> {
    fn new(text: &'a str) -> Self {
        Fields { text, at: 0 }
    }

    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    /// Whitespace, `//` to the end of the line, and `/* */` including the nesting
    /// Rust allows. A comment between two fields is not a field, and anything else
    /// ends the trivia: it is the next field's name, a brace, or the end.
    fn trivia(&mut self) -> Result<(), String> {
        loop {
            let Some(b) = self.peek() else { return Ok(()) };
            let next = self.text.as_bytes().get(self.at + 1).copied();
            if b.is_ascii_whitespace() {
                self.at += 1;
            } else if b == b'/' && next == Some(b'/') {
                self.at = past_line_comment(self.text.as_bytes(), self.at);
            } else if b == b'/' && next == Some(b'*') {
                self.at = past_block_comment(self.text.as_bytes(), self.at)?;
            } else {
                return Ok(());
            }
        }
    }

    fn ident(&mut self) -> Option<String> {
        let start = self.at;
        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.at += 1;
            } else {
                break;
            }
        }
        if self.at == start {
            None
        } else {
            Some(self.text[start..self.at].to_string())
        }
    }

    fn number(&mut self) -> Option<u32> {
        let start = self.at;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() {
                self.at += 1;
            } else {
                break;
            }
        }
        if self.at == start {
            None
        } else {
            self.text[start..self.at].parse().ok()
        }
    }

    fn eat(&mut self, b: u8) -> bool {
        if self.peek() == Some(b) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, b: u8, what: &str) -> Result<(), String> {
        if self.eat(b) {
            Ok(())
        } else {
            Err(format!("expected {what}, and the declaration has {}", self.found()))
        }
    }

    /// What is here, for a message: the next few bytes, or the end.
    fn found(&self) -> String {
        if self.peek().is_none() {
            return "nothing left".to_string();
        }
        let end = (self.at + 12).min(self.text.len());
        format!("`{}`", String::from_utf8_lossy(&self.text.as_bytes()[self.at..end]))
    }

    /// A string literal, unescaped. The four escapes are the four a declaration
    /// needs; anything else is refused rather than passed through, because a
    /// value the reader guesses is a value the page prints wrong.
    fn string(&mut self) -> Result<String, String> {
        self.expect(b'"', "a string literal")?;
        let mut out = String::new();
        loop {
            match self.peek() {
                None => return Err("a string literal is never closed".to_string()),
                Some(b'"') => {
                    self.at += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    self.at += 1;
                    match self.peek() {
                        Some(b'n') => {
                            out.push('\n');
                            self.at += 1;
                        }
                        Some(b't') => {
                            out.push('\t');
                            self.at += 1;
                        }
                        Some(b'\\') => {
                            out.push('\\');
                            self.at += 1;
                        }
                        Some(b'"') => {
                            out.push('"');
                            self.at += 1;
                        }
                        _ => {
                            return Err(
                                "a string literal carries an escape the reader does not know; it knows \\n, \\t, \\\\ and \\\""
                                    .to_string(),
                            );
                        }
                    }
                }
                Some(_) => {
                    let ch = match self.text[self.at..].chars().next() {
                        Some(c) => c,
                        None => return Err("a string literal ends early".to_string()),
                    };
                    out.push(ch);
                    self.at += ch.len_utf8();
                }
            }
        }
    }
}

/// Every `.rs` file under `dir`, sorted, with `target/` left out.
///
/// The population is the whole crate and not a list of files: a declaration in a
/// file the reader was not told about is a cell the page would not carry, and a
/// list of files is a thing to forget.
fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut here: Vec<PathBuf> = entries.filter_map(|e| e.ok()).map(|e| e.path()).collect();
    here.sort();
    for path in here {
        if path.is_dir() {
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            rs_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// The index just past a `//` comment that starts at `at`: the newline, or the
/// end of the file.
fn past_line_comment(bytes: &[u8], at: usize) -> usize {
    let mut i = at;
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

/// The index just past a `/* */` comment that starts at `at`, nesting included.
fn past_block_comment(bytes: &[u8], at: usize) -> Result<usize, String> {
    let mut i = at + 2;
    let mut nest = 1usize;
    while i < bytes.len() {
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            nest += 1;
            i += 2;
        } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
            nest -= 1;
            i += 2;
            if nest == 0 {
                return Ok(i);
            }
        } else {
            i += 1;
        }
    }
    Err("a `/*` comment is never closed".to_string())
}

/// The index just past a string literal that starts at `at`.
fn past_string(bytes: &[u8], at: usize) -> usize {
    let mut i = at + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return i + 1,
            _ => i += 1,
        }
    }
    i
}

/// Every `cell!` invocation in one file's text, with the line each one starts on.
///
/// The reader finds the token `cell!` in code and not in a comment or a string,
/// takes the braces that follow it, and hands the inside to `parse_cell`. A
/// `cell!` in code with no braces after it is a failure and not a skip: it is a
/// declaration somebody wrote that this reader could not see.
fn invocations(text: &str) -> Result<Vec<(usize, String)>, String> {
    invocations_of(text, "cell!")
}

/// The blocks of one macro invocation, by its keyword. `cell!` and `row_bound!`
/// are read by the same brace reader, so a form the reader learns applies to
/// both; a second reader would be a second set of edges.
fn invocations_of(text: &str, keyword: &str) -> Result<Vec<(usize, String)>, String> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'/' if bytes.get(i + 1) == Some(&b'/') => i = past_line_comment(bytes, i),
            b'/' if bytes.get(i + 1) == Some(&b'*') => i = past_block_comment(bytes, i)?,
            b'"' => i = past_string(bytes, i),
            _ if bytes[i..].starts_with(keyword.as_bytes()) => {
                let before = if i == 0 { b' ' } else { bytes[i - 1] };
                if before.is_ascii_alphanumeric() || before == b'_' {
                    i += 1;
                    continue;
                }
                let line = 1 + bytes[..i].iter().filter(|b| **b == b'\n').count();
                let mut skip = Fields::new(text);
                skip.at = i + keyword.len();
                skip.trivia().map_err(|e| format!("line {line}: {e}"))?;
                if bytes.get(skip.at) != Some(&b'{') {
                    return Err(format!(
                        "line {line}: `{keyword}` is not followed by `{{`, and the reader takes the braces that follow it"
                    ));
                }
                let (body, after) = braced(text, skip.at).map_err(|e| format!("line {line}: {e}"))?;
                out.push((line, body));
                i = after;
            }
            _ => i += 1,
        }
    }
    Ok(out)
}

/// The text between the brace at `at` and the one that closes it, and where that
/// closing brace ends. Strings and comments are walked over, so a brace in a note
/// is not a brace.
fn braced(text: &str, at: usize) -> Result<(String, usize), String> {
    let bytes = text.as_bytes();
    let mut i = at;
    let mut depth = 0usize;
    let start = at + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'{' => {
                depth += 1;
                i += 1;
            }
            b'}' => {
                depth -= 1;
                i += 1;
                if depth == 0 {
                    return Ok((text[start..i - 1].to_string(), i));
                }
            }
            b'"' => i = past_string(bytes, i),
            b'/' if bytes.get(i + 1) == Some(&b'/') => i = past_line_comment(bytes, i),
            b'/' if bytes.get(i + 1) == Some(&b'*') => i = past_block_comment(bytes, i)?,
            _ => i += 1,
        }
    }
    Err("an invocation is never closed: the braces that follow it do not balance".to_string())
}

/// One `cell!` body, as a `Cell`.
///
/// Every field is required and no field may be written twice. The words are
/// checked against the vocabulary the page can print, and the three pairs that
/// have to agree do: `undefined` with a shape and only `undefined` with one,
/// `unwritten` with a risk and only `unwritten` with one. A word outside the
/// vocabulary is refused here even though the crate would not compile either -
/// the page is what this command produces, and a page with a state it cannot
/// render is a page that says something nobody decided.
fn parse_cell(rel: &str, line: usize, body: &str) -> Result<Cell, String> {
    let at = |m: String| format!("{rel}:{line}: {m}");
    let mut f = Fields::new(body);
    let mut got: BTreeMap<String, String> = BTreeMap::new();
    let mut evidence: Vec<String> = Vec::new();
    f.trivia().map_err(at)?;
    while f.peek().is_some() {
        let name = match f.ident() {
            Some(n) => n,
            None => {
                return Err(at(format!(
                    "a field name is expected, and the declaration has {}",
                    f.found()
                )));
            }
        };
        if !FIELD_NAMES.contains(&name.as_str()) {
            return Err(at(format!(
                "`{name}` is not a field of a cell; the seven are {}",
                FIELD_NAMES.join(", ")
            )));
        }
        if got.contains_key(&name) {
            return Err(at(format!("`{name}` is written twice")));
        }
        f.trivia().map_err(at)?;
        f.expect(b':', "`:` after a field name").map_err(at)?;
        f.trivia().map_err(at)?;
        if name == "evidence" {
            f.expect(b'[', "`[` after `evidence:`").map_err(at)?;
            loop {
                f.trivia().map_err(at)?;
                if f.eat(b']') {
                    break;
                }
                let kind = match f.ident() {
                    Some(k) => k,
                    None => {
                        return Err(at(format!(
                            "an evidence piece is `theorem(..)` or `test(..)`, and the declaration has {}",
                            f.found()
                        )));
                    }
                };
                f.trivia().map_err(at)?;
                f.expect(b'(', "`(` after an evidence kind").map_err(at)?;
                match kind.as_str() {
                    "theorem" => {
                        f.trivia().map_err(at)?;
                        let tname = f.string().map_err(at)?;
                        f.trivia().map_err(at)?;
                        f.expect(b',', "`,` between a theorem's name and its file")
                            .map_err(at)?;
                        f.trivia().map_err(at)?;
                        let file = f.string().map_err(at)?;
                        f.trivia().map_err(at)?;
                        f.expect(b',', "`,` between a theorem's file and its line")
                            .map_err(at)?;
                        f.trivia().map_err(at)?;
                        let number = match f.number() {
                            Some(n) => n,
                            None => return Err(at("a theorem's line is a number".to_string())),
                        };
                        f.trivia().map_err(at)?;
                        // The fingerprint is the fourth argument and it is read
                        // here but judged in the rule below: a declaration that
                        // predates the field still parses, so the tree can be
                        // measured before every cell has one.
                        let mut digest = String::from("-");
                        if f.eat(b',') {
                            f.trivia().map_err(at)?;
                            digest = f.string().map_err(at)?;
                            f.trivia().map_err(at)?;
                        }
                        f.expect(
                            b')',
                            "`)` after a theorem's line and its fingerprint",
                        )
                        .map_err(at)?;
                        if digest == "-" {
                            evidence.push(format!("theorem {tname} {file}:{number}"));
                        } else {
                            evidence.push(format!("theorem {tname} {file}:{number} {digest}"));
                        }
                    }
                    "test" => {
                        f.trivia().map_err(at)?;
                        let path = f.string().map_err(at)?;
                        f.trivia().map_err(at)?;
                        f.expect(b')', "`)` after a test's path").map_err(at)?;
                        evidence.push(format!("test {path}"));
                    }
                    // A row that has a proof: the script the kernel runs. The citation
                    // is the file, and the gate reads it the same way it reads a theorem's.
                    "script" => {
                        f.trivia().map_err(at)?;
                        let sname = f.string().map_err(at)?;
                        f.trivia().map_err(at)?;
                        f.expect(b',', "`,` between a script's name and its file")
                            .map_err(at)?;
                        f.trivia().map_err(at)?;
                        let path = f.string().map_err(at)?;
                        f.trivia().map_err(at)?;
                        f.expect(b')', "`)` after a script's path").map_err(at)?;
                        evidence.push(format!("script {sname} {path}"));
                    }
                    // A row with no proof yet. It is a promise that the law should be
                    // proved, never a way to say "we gave up": a row nobody wants goes,
                    // with the reason in the commit.
                    "none" => {
                        f.trivia().map_err(at)?;
                        let nname = f.string().map_err(at)?;
                        f.trivia().map_err(at)?;
                        f.expect(b')', "`)` after a `none`'s name").map_err(at)?;
                        evidence.push(format!("none {nname}"));
                    }
                    other => {
                        return Err(at(format!(
                            "`{other}` is not an evidence kind; they are theorem, test, script and none"
                        )));
                    }
                }
                f.trivia().map_err(at)?;
                if f.eat(b',') {
                    continue;
                }
                f.expect(b']', "`,` or `]` after an evidence piece").map_err(at)?;
                break;
            }
            got.insert(name, String::new());
        } else {
            let value = f.string().map_err(at)?;
            got.insert(name, value);
        }
        f.trivia().map_err(at)?;
        if f.eat(b',') {
            f.trivia().map_err(at)?;
            continue;
        }
        break;
    }
    f.trivia().map_err(at)?;
    if f.peek().is_some() {
        return Err(at(format!(
            "the declaration carries {} after its last field",
            f.found()
        )));
    }
    let missing: Vec<&str> = FIELD_NAMES
        .iter()
        .copied()
        .filter(|n| !got.contains_key(*n))
        .collect();
    if !missing.is_empty() {
        return Err(at(format!(
            "a cell carries {}; this one has no {}",
            FIELD_NAMES.join(", "),
            missing.join(", ")
        )));
    }
    let row = got["row"].clone();
    let column = got["column"].clone();
    let state = got["state"].clone();
    let risk = got["risk"].clone();
    let shape = got["shape"].clone();
    let note = got["note"].clone();
    if !ROWS.contains(&row.as_str()) {
        return Err(at(format!("`{row}` is not a row; the six are {}", ROWS.join(", "))));
    }
    if !COLUMNS.contains(&column.as_str()) {
        return Err(at(format!(
            "`{column}` is not a column; the eleven are {}",
            COLUMNS.join(", ")
        )));
    }
    if state == "undefined" {
        return Err(at(
            "`undefined` is not a state: a cell that is not a property of its row says `not-a-shape` and names the category error, because `undefined` read as a cell nobody had decided".to_string(),
        ));
    }
    if !STATES.contains(&state.as_str()) {
        return Err(at(format!(
            "`{state}` is not a state; the four are {}",
            STATES.join(", ")
        )));
    }
    if !RISKS.contains(&risk.as_str()) {
        return Err(at(format!(
            "`{risk}` is not a risk; the four are {}",
            RISKS.join(", ")
        )));
    }
    if shape != "-" && !SHAPES.contains(&shape.as_str()) {
        return Err(at(format!(
            "`{shape}` is not a shape; the three are {}, and every cell that is not undefined says -",
            SHAPES.join(", ")
        )));
    }
    if state == "not-a-shape" && shape == "-" {
        return Err(at(
            "a `not-a-shape` cell says which category error it is; this one says `-`".to_string(),
        ));
    }
    if state != "not-a-shape" && shape != "-" {
        return Err(at(format!(
            "`{state}` carries the shape `{shape}`, and only a `not-a-shape` cell has one"
        )));
    }
    if state == "unwritten" && risk == "-" {
        return Err(at(
            "an `unwritten` cell carries the risk it would be: 1, 2 or 3".to_string(),
        ));
    }
    if state != "unwritten" && risk != "-" {
        return Err(at(format!(
            "`{state}` carries the risk `{risk}`, and only an `unwritten` cell has one"
        )));
    }
    if note.trim().is_empty() {
        return Err(at("a cell's note is at least `-`".to_string()));
    }
    Ok(Cell {
        row,
        column,
        state,
        evidence: if evidence.is_empty() {
            "-".to_string()
        } else {
            evidence.join("; ")
        },
        risk,
        note,
        shape,
        at: format!("{rel}:{line}"),
    })
}

/// Every cell one file's text declares.
fn cells_in_text(rel: &str, text: &str) -> Result<Vec<Cell>, String> {
    let mut out = Vec::new();
    for (line, body) in invocations(text).map_err(|e| format!("{rel}: {e}"))? {
        out.push(parse_cell(rel, line, &body)?);
    }
    Ok(out)
}

/// Every cell the crate declares, from every `.rs` file under it.
fn scan_cells(root: &Path) -> Result<Vec<Cell>, String> {
    let mut files = Vec::new();
    rs_files(&root.join(CELL_TREE), &mut files)?;
    files.sort();
    let mut out = Vec::new();
    for path in &files {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        out.extend(cells_in_text(&rel, &text)?);
    }
    if out.is_empty() {
        return Err(format!(
            "{CELL_TREE}: no `cell!` declaration in the crate, and the matrix is the whole of it"
        ));
    }
    // The page's order is the order of `ROWS` and `COLUMNS`, not the order of the
    // files and not the order the declarations were written in: a cell that moves
    // between files, or a theorem that gains its cell later, does not move on the
    // page. Sorting here is what makes every table below it stable.
    let row_of = |name: &str| ROWS.iter().position(|r| *r == name).unwrap_or(ROWS.len());
    let column_of = |name: &str| COLUMNS.iter().position(|c| *c == name).unwrap_or(COLUMNS.len());
    out.sort_by_key(|c| (row_of(&c.row), column_of(&c.column)));
    Ok(out)
}

/// The rules that need the whole set: one cell per place in the grid, and no
/// place declared twice.
///
/// The grid is `ROWS` by `COLUMNS` and every place in it is a claim, so a place
/// nobody declared is a cell the page would print as `undefined` without anyone
/// having decided it. That is the direction a scan loses without saying so, and
/// it is why this is a failure and not a note.
fn grid_failures(cells: &[Cell]) -> Vec<String> {
    let mut out = Vec::new();
    let mut places: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for c in cells {
        places.entry(c.name()).or_default().push(c.at.as_str());
    }
    for (name, at) in &places {
        if at.len() > 1 {
            out.push(format!(
                "{name}: declared {} times, at {}, and a cell is one claim",
                at.len(),
                at.join(" and ")
            ));
        }
    }
    for row in ROWS {
        for column in COLUMNS {
            let name = format!("{row}/{column}");
            if !places.contains_key(&name) {
                out.push(format!(
                    "{name}: the grid is {} rows by {} columns and this cell is not declared",
                    ROWS.len(),
                    COLUMNS.len()
                ));
            }
        }
    }
    out
}

/// `(name, reason, file)` for every theorem no cell names.
fn read_unclaimed(path: &Path) -> Result<Vec<(String, String, String)>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 3 {
            return Err(format!(
                "{}:{}: a row is name, reason, file; this line has {}",
                path.display(),
                n + 1,
                f.len()
            ));
        }
        if !REASONS.contains(&f[1]) {
            return Err(format!(
                "{}:{}: `{}` is not a reason; the five are {}",
                path.display(),
                n + 1,
                f[1],
                REASONS.join(", ")
            ));
        }
        out.push((f[0].to_string(), f[1].to_string(), f[2].to_string()));
    }
    Ok(out)
}

/// `(key, reason)` for every test no cell names. The key is
/// `crates/burhan/tests/<file>.rs::<test>`, the same shape a cell's evidence
/// uses, so the two files can be compared without translating between them.
fn read_unbound(path: &Path) -> Result<Vec<(String, String)>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 2 {
            return Err(format!(
                "{}:{}: a row is key and reason; this line has {}",
                path.display(),
                n + 1,
                f.len()
            ));
        }
        if !TEST_REASONS.contains(&f[1]) {
            return Err(format!(
                "{}:{}: `{}` is not a reason; the six are {}",
                path.display(),
                n + 1,
                f[1],
                TEST_REASONS.join(", ")
            ));
        }
        out.push((f[0].to_string(), f[1].to_string()));
    }
    Ok(out)
}

/// Every `#[test]` under this directory, keyed the way a cell names it.
fn tests_in(root: &Path) -> Result<BTreeSet<String>, String> {
    let dir = root.join(TESTS);
    let mut out = BTreeSet::new();
    let mut files: Vec<PathBuf> = match std::fs::read_dir(&dir) {
        Ok(rd) => rd.filter_map(|e| e.ok()).map(|e| e.path()).collect(),
        Err(e) => return Err(format!("{}: {e}", dir.display())),
    };
    files.sort();
    for path in files {
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let text = match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) => return Err(format!("{}: {e}", path.display())),
        };
        let rel = format!("{TESTS}/{}", path.file_name().and_then(|f| f.to_str()).unwrap_or(""));
        for (n, line) in text.lines().enumerate() {
            let t = line.trim_start();
            if let Some(rest) = t.strip_prefix("fn ") {
                let name: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                // A test is a `fn` with an attribute above it. Reading the line
                // above is enough here because the crate writes `#[test]` and
                // then the function, with nothing between them.
                let prev = text.lines().nth(n.wrapping_sub(1)).unwrap_or("");
                if prev.trim_start().starts_with("#[test]") && !name.is_empty() {
                    out.insert(format!("{rel}::{name}"));
                }
            }
        }
    }
    Ok(out)
}

/// One record a proof left about a cell.
///
/// A record is not a cell: it says what an estimate or a statement said before a
/// proof read it, and it belongs to a cell rather than describing one. It stays in
/// git because it is written by a person, and it is read strictly so that a record
/// about a cell that does not exist is refused instead of printed under a heading
/// that has lost its subject.
struct Record {
    kind: String,
    cell: String,
    text: String,
}

impl Record {
    /// The line the page prints. A wording review reads as a sentence about the
    /// cell (`pow/identity: ...`); a record of what an estimate said already
    /// begins with a verb (`le/cancellation said it needed a lemma`).
    fn line(&self) -> String {
        if self.kind == "wording-review" {
            format!("{}: {}", self.cell, self.text)
        } else {
            format!("{} {}", self.cell, self.text)
        }
    }
}

/// `kind<TAB>cell<TAB>text` for every record, in the order the file writes them.
fn read_records(path: &Path) -> Result<Vec<Record>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 3 {
            return Err(format!(
                "{}:{}: a record is kind, cell and text; this line has {}",
                path.display(),
                n + 1,
                f.len()
            ));
        }
        if !RECORD_KINDS.contains(&f[0]) {
            return Err(format!(
                "{}:{}: `{}` is not a record kind; the three are {}",
                path.display(),
                n + 1,
                f[0],
                RECORD_KINDS.join(", ")
            ));
        }
        if f[1].trim().is_empty() || f[2].trim().is_empty() {
            return Err(format!(
                "{}:{}: a record names a cell and says something about it",
                path.display(),
                n + 1
            ));
        }
        out.push(Record {
            kind: f[0].to_string(),
            cell: f[1].to_string(),
            text: f[2].trim().to_string(),
        });
    }
    Ok(out)
}

/// The crate has to build before any cell in it is `proved`. A cell says a
/// theorem with that name is in the tree, and a theorem in a crate that does not
/// compile is a name, not a proof.
fn burhan_builds(root: &Path) -> Result<(), String> {
    let out = std::process::Command::new("cargo")
        .args(["build", "-q", "-p", "burhan"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("could not run cargo: {e}"))?;
    if out.status.success() {
        return Ok(());
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    let first = stderr
        .lines()
        .find(|l| l.starts_with("error"))
        .unwrap_or("cargo build -p burhan failed");
    Err(first.to_string())
}

/// Every theorem the crate builds, with the statement the kernel gives it. The
/// matrix reads a proved cell's statement from here and not from its own data,
/// so a cell cannot say something the code does not prove.
fn kernel_statements(
    root: &Path,
    from: Option<&Path>,
) -> Result<BTreeMap<String, String>, String> {
    let text = match from {
        Some(path) => std::fs::read_to_string(path)
            .map_err(|e| format!("cannot read the census {}: {e}", path.display()))?,
        // One run answers for `catalogue --check` too: `tables` calls both in
        // this process, and the second call was the same 31 seconds again.
        None => crate::statements::text(root)?,
    };
    let mut map = BTreeMap::new();
    for line in text.lines() {
        if let Some((name, statement)) = line.split_once('\t') {
            map.insert(name.to_string(), statement.to_string());
        }
    }
    Ok(map)
}

/// A git answer, or `None` when git could not give one.
fn git(root: &Path, args: &[&str]) -> Option<String> {
    let out = std::process::Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// A fingerprint of the crate the matrix measures: every file it reads, by name
/// and by content, hashed. The stamp is this and not a commit, because the
/// question is "was the data measured on this content", and a commit answers
/// "where were we" instead. On `main` the two are never the same for long: the
/// merge commit is written after the files it merges, so a stamp that names a
/// commit makes the gate red on every merge that touches nothing.
///
/// The files are the ones the checker reads: the crate's `src/*.rs` (not `bin/`,
/// which holds the matrix's own printer) and its `tests/*.rs`.
fn crate_fingerprint(root: &Path) -> Result<String, String> {
    // The matrix reads names, not bytes: which theorems exist and in what order,
    // and which tests exist. A comment, a rename of a local, a line moved - none
    // of those can change a cell. The fingerprint used to hash the whole crate,
    // so any edit anywhere in it demanded a re-measure: on 11 December that cost
    // a batch of merges at a time, and the number it produced was a statement
    // about a file tree rather than about what the matrix reads.
    //
    // What it must include is everything that can change the output. That is the
    // theorem names (a new or renamed theorem changes `unclaimed` and can claim a
    // cell), the test names (they are what `unbound-tests.tsv` counts) and the
    // cells (they are the page). If a future reading is added, it goes in here, or
    // the stamp passes a change that matters - which is worse than re-measuring
    // too often.
    let mut files: Vec<PathBuf> = Vec::new();
    for dir in [SRC, TESTS] {
        let path = root.join(dir);
        let entries = match std::fs::read_dir(&path) {
            Ok(e) => e,
            Err(e) => return Err(format!("{}: {e}", path.display())),
        };
        let mut here: Vec<PathBuf> = entries
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.extension().and_then(|x| x.to_str()) == Some("rs"))
            .collect();
        here.sort();
        files.extend(here);
    }
    files.sort();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for path in &files {
        let name = path
            .strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        for b in name.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x100_0000_01b3);
        }
        for theorem in theorems_in(&text) {
            for b in theorem.bytes() {
                h ^= b as u64;
                h = h.wrapping_mul(0x100_0000_01b3);
            }
            h ^= b'\n' as u64;
            h = h.wrapping_mul(0x100_0000_01b3);
        }
        for test in test_names(&text) {
            for b in test.bytes() {
                h ^= b as u64;
                h = h.wrapping_mul(0x100_0000_01b3);
            }
            h ^= b'\t' as u64;
            h = h.wrapping_mul(0x100_0000_01b3);
        }
        // The cells are the page now, so a cell that changes is a change of the
        // thing the stamp is about. The declaration's text and not its line: a
        // cell that moved is the same cell.
        for cell in cells_in_text(&name, &text).unwrap_or_default() {
            for b in cell.canonical().bytes() {
                h ^= b as u64;
                h = h.wrapping_mul(0x100_0000_01b3);
            }
        }
    }
    Ok(format!("{h:016x}"))
}

/// The `#[test]` function names in a file, in the order they appear.
fn test_names(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(p) = text[at..].find("fn ") {
        let start = at + p + "fn ".len();
        let name: String = text[start..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        let before = &text[..at + p];
        let attributed = before
            .rsplit_once('\n')
            .map(|(_, line)| line.trim_start().starts_with("#[test]"))
            .unwrap_or(false);
        if attributed && !name.is_empty() {
            out.push(name);
        }
        at = start;
    }
    out
}



/// What the cells were before this branch, and which commit said so.
///
/// The regression rule is "a branch does not move a claim backwards", and a branch
/// is measured against the commit it was built on. That commit is `merge-base HEAD
/// origin/main`, not the tip of `origin/main`: the tip moves with every fetch, so a
/// branch would be judged on work that landed after it started, and the same tree
/// would answer differently depending on when somebody last fetched.
///
/// On main itself the merge base is HEAD, and there the commit worth comparing with
/// is the one before it - that is the state the numbers were measured on, and a
/// commit that turns a `proved` cell back is what this rule is for.
///
/// No `origin/main` (a fresh clone, a detached checkout) or no parent to compare
/// with is not a failure: there is nothing to regress from, and the run says so in
/// a line rather than passing silently.
enum Baseline {
    /// A commit was read, and this is what it says.
    Read { rev: String, cells: BTreeMap<String, String> },
    /// There is nothing to compare against, and why.
    Absent { why: String },
}

fn baseline(root: &Path) -> Baseline {
    if git(root, &["rev-parse", "--verify", "origin/main"]).is_none() {
        return Baseline::Absent {
            why: "there is no `origin/main` to compare with".to_string(),
        };
    }
    let head = match git(root, &["rev-parse", "HEAD"]) {
        Some(h) => h,
        None => {
            return Baseline::Absent {
                why: "HEAD could not be read".to_string(),
            };
        }
    };
    let merge_base = git(root, &["merge-base", "HEAD", "origin/main"]);
    let rev = match merge_base {
        Some(base) if base != head => base,
        _ => match git(root, &["rev-parse", "HEAD~1"]) {
            Some(parent) => parent,
            None => {
                return Baseline::Absent {
                    why: "HEAD has no parent, so there is no earlier state to compare with"
                        .to_string(),
                };
            }
        },
    };
    // Eight characters cut from the full sha, the same rule as tools/commit-short.sh
    // and build.rs: `--short=8` is "at least eight" and git lengthens it silently.
    let short = git(root, &["rev-parse", &rev])
        .map(|full| full.chars().take(8).collect::<String>())
        .unwrap_or_else(|| rev.clone());
    let listing = match git(root, &["ls-tree", "-r", "--name-only", &rev, CELL_TREE]) {
        Some(l) => l,
        None => {
            return Baseline::Absent {
                why: format!("{CELL_TREE} could not be listed at {short}"),
            };
        }
    };
    let mut cells = BTreeMap::new();
    for path in listing.lines() {
        if !path.ends_with(".rs") {
            continue;
        }
        let Some(text) = git(root, &["show", &format!("{rev}:{path}")]) else {
            return Baseline::Absent {
                why: format!("{path} could not be read at {short}"),
            };
        };
        // A state renamed since that commit is not a claim moved backwards: the old
        // word is read as the new one. A word this tree does not know is a
        // different thing and it says which word, in which file, at which commit -
        // the first version of this turned that refusal into "main could not be
        // read", and the rule went quiet under a message nobody could place.
        let text = text.replace("state: \"undefined\"", "state: \"not-a-shape\"");
        let parsed = match cells_in_text(path, &text) {
            Ok(c) => c,
            Err(e) => {
                return Baseline::Absent {
                    why: format!("{short}: {e} - a state this tree cannot read"),
                };
            }
        };
        for cell in parsed {
            cells.insert(cell.name(), cell.state);
        }
    }
    Baseline::Read {
        rev: short,
        cells,
    }
}


/// The tests `gates/contracts.tsv` names in its ninth column.
///
/// The column is `test`; a row that is not `proved` may leave it empty or write
/// `-`, and a row with eight columns predates the column and names no test.
fn contract_tests(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(text) = std::fs::read_to_string(root.join("gates/contracts.tsv")) else {
        return out;
    };
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if let Some(&path) = fields.get(8) {
            let path = path.split(" (").next().unwrap_or(path).trim();
            if path.is_empty() || path == "-" || path.starts_with("missing:") {
                continue;
            }
            // The table writes the path from `crates/`, and the tests this walks are
            // keyed by their path from the root.
            out.insert(if path.starts_with("crates/") {
                path.to_string()
            } else {
                format!("crates/{path}")
            });
        }
    }
    out
}

/// The tests that pin a number, and the number they pin.
///
/// A test that asserts a step count or an occurrence count is making a real claim
/// in this tree - the catalogue pins those numbers and the gates compare them - but
/// it is not the evidence of a cell: a cell is a property of an operation on a
/// carrier, and an instrument test is about the cost of a route. It is not a
/// contract row either, because those are keyed to a guard site and name the test
/// that drives the guard, not a measurement. So the matrix has a third home for
/// them, keyed by `path::test`, and the row says which number and which object.
///
/// The row is read, not trusted: a row whose test is not in the tree, that does
/// not say what the test pins, or that says nothing about what it measures, is a
/// failure here. What the test pins is a number, a bound or a state - several of
/// these tests pin `emittable` or a range rather than one count, and the row says
/// which.
const INSTRUMENTS: &str = "gates/matrix/instruments.tsv";

/// The `path::test` keys in `INSTRUMENTS`, and what is wrong with the rows.
fn instrument_tests(root: &Path) -> (BTreeSet<String>, Vec<String>) {
    let mut out = BTreeSet::new();
    let mut failures = Vec::new();
    let path = root.join(INSTRUMENTS);
    let Ok(text) = std::fs::read_to_string(&path) else {
        return (out, failures);
    };
    for (n, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 3 {
            failures.push(format!(
                "{INSTRUMENTS}:{}: a row needs three columns - the test, the number it asserts, and what the number measures",
                n + 1
            ));
            continue;
        }
        if fields[1].trim().is_empty() || fields[1].trim() == "-" {
            failures.push(format!(
                "{INSTRUMENTS}:{}: the row does not say what the test pins",
                n + 1
            ));
        }
        if fields[2].trim().is_empty() || fields[2].trim() == "-" {
            failures.push(format!(
                "{INSTRUMENTS}:{}: the row does not say what the number measures",
                n + 1
            ));
        }
        if !out.insert(fields[0].trim().to_string()) {
            failures.push(format!(
                "{INSTRUMENTS}:{}: `{}` is listed twice",
                n + 1,
                fields[0].trim()
            ));
        }
    }
    (out, failures)
}

/// The theorem names a `report()` rebuilds: the three `derived()` lists and
/// `TRUSTED`. A theorem in none of them is rebuilt by nothing.
fn reported(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for file in ["peano.rs", "divmod.rs", "order.rs"] {
        let Ok(text) = std::fs::read_to_string(root.join(SRC).join(file)) else {
            continue;
        };
        if let Some(i) = text.find("pub fn derived()")
            && let Some(j) = text[i..].find("\n}") {
                let body = &text[i..i + j];
                let mut rest = body;
                while let Some(k) = rest.find("(\"") {
                    let after = &rest[k + 2..];
                    let name: String = after.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                    let len = name.len();
                    if after[len..].starts_with("\", ") {
                        out.insert(name);
                    }
                    rest = &after[len.max(1)..];
                }
            }
    }
    if let Ok(text) = std::fs::read_to_string(root.join(SRC).join("peano.rs"))
        && let Some(i) = text.find("pub const TRUSTED") {
            let body = &text[i..];
            let mut rest = body;
            while let Some(k) = rest.find("\"") {
                let after = &rest[k + 1..];
                let name: String = after
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                let len = name.len();
                if !name.is_empty() {
                    out.insert(name);
                }
                rest = &after[len.max(1)..];
            }
        }
    out
}

/// Every test file's text, joined: a name is "called" when some test writes it
/// as a call. This is the count the page reports, and it is a scan, not a
/// judgement - a test that calls a theorem is not a test that asserts it.
fn tests_text(root: &Path) -> String {
    let mut out = String::new();
    if let Ok(rd) = std::fs::read_dir(root.join(TESTS)) {
        let mut files: Vec<PathBuf> = rd.filter_map(|e| e.ok()).map(|e| e.path()).collect();
        files.sort();
        for path in files {
            if path.extension().and_then(|e| e.to_str()) == Some("rs")
                && let Ok(t) = std::fs::read_to_string(&path) {
                    out.push_str(&t);
                    out.push('\n');
                }
        }
    }
    out
}

/// The line `pub fn NAME` starts on, if the file has that function.
fn theorem_line(src: &str, name: &str) -> Option<usize> {
    let needle = format!("pub fn {name}");
    for (i, line) in src.lines().enumerate() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix(&needle)
            && (rest.starts_with('(') || rest.starts_with('<')) {
                return Some(i + 1);
            }
    }
    None
}

/// The text of `pub fn <name>` in `src`, from the signature to the closing brace
/// that ends its body, with comments dropped and every run of whitespace
/// collapsed to one space.
///
/// This is the thing a cell's fingerprint is taken of, so it is the definition of
/// "the proof changed": a comment does not change it, a line that was split does
/// not change it, and one token inside the body does.
///
/// The scan knows the places a brace is not a brace. `burhan` formats into `{..}`
/// inside string literals and carries raw strings, byte strings and character
/// literals, so a scan over raw bytes would end a function at the first `}` of a
/// message and call the rest of the file a body.
fn theorem_text(src: &str, name: &str) -> Option<String> {
    fn_body(src, name).map(|(_, text)| text)
}

/// A function's body as one line, and whether the tree says `pub` about it.
///
/// The `pub` is optional here and that is not a detail: `gates/matrix/helpers.tsv`
/// records a private function a proof is built out of, and a private function has
/// a body and a digest the same way a public one does. What a row may not do is
/// stand for a function that takes no arguments - see `helper_problem`.
fn fn_body(src: &str, name: &str) -> Option<(bool, String)> {
    // The public function first. A row written before a private one could be
    // recorded has to keep meaning the function it meant, so a name the tree says
    // `pub` about is never read as the private one beside it.
    //
    // `pub(crate)` is the third spelling and it was invisible here: the scan asked
    // for `pub fn` and then for `fn` at the start of a line, and a wrapper declared
    // `pub(crate) fn` is neither, so a row for one was refused as a row about
    // nothing. The tree declares crate-visible functions and the scan reads the
    // tree, so it reads all three.
    if let Some(text) = body_of(src, name, "pub fn ") {
        return Some((true, text));
    }
    if let Some(text) = body_of(src, name, "pub(crate) fn ") {
        return Some((false, text));
    }
    body_of(src, name, "fn ").map(|text| (false, text))
}

/// The body of the `pub fn` or the `fn` called `name`, as one line.
fn body_of(src: &str, name: &str, prefix: &str) -> Option<String> {
    let b = src.as_bytes();
    let needle = format!("{prefix}{name}");
    let mut at = 0;
    let start = loop {
        let p = src.get(at..)?.find(&needle)?;
        let s = at + p;
        let rest = &src[s + needle.len()..];
        let line_start = src[..s].rfind('\n').map(|i| i + 1).unwrap_or(0);
        if (rest.starts_with('(') || rest.starts_with('<'))
            && src[line_start..s].trim().is_empty()
        {
            break s;
        }
        at = s + needle.len();
    };

    let mut out = String::new();
    let mut depth: i32 = 0;
    let mut opened = false;
    let mut i = start;
    while i < b.len() {
        match b[i] {
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
                out.push(' ');
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                i += 2;
                let mut nest = 1;
                while i < b.len() && nest > 0 {
                    if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
                        nest += 1;
                        i += 2;
                    } else if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
                        nest -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                out.push(' ');
            }
            b'r' if is_raw_string_start(b, i) => {
                let mut hashes = 0;
                let mut j = i + 1;
                while b.get(j) == Some(&b'#') {
                    hashes += 1;
                    j += 1;
                }
                // `j` is the opening quote.
                j += 1;
                let mut closed = false;
                while j < b.len() {
                    if b[j] == b'"' {
                        let mut k = 0;
                        while k < hashes && b.get(j + 1 + k) == Some(&b'#') {
                            k += 1;
                        }
                        if k == hashes {
                            j += 1 + hashes;
                            closed = true;
                            break;
                        }
                    }
                    j += 1;
                }
                out.push_str(&src[i..j.min(b.len())]);
                if !closed {
                    return None;
                }
                i = j;
            }
            b'"' => {
                let mut j = i + 1;
                let mut closed = false;
                while j < b.len() {
                    match b[j] {
                        b'\\' => j += 2,
                        b'"' => {
                            j += 1;
                            closed = true;
                            break;
                        }
                        _ => j += 1,
                    }
                }
                out.push_str(&src[i..j.min(b.len())]);
                if !closed {
                    return None;
                }
                i = j;
            }
            b'\'' => {
                // A character literal is three bytes of payload at most; anything
                // else is a lifetime and the quote stands for itself.
                let escaped = b.get(i + 1) == Some(&b'\\');
                let close = if escaped {
                    let mut j = i + 2;
                    while j < b.len() && b[j] != b'\'' {
                        j += 1;
                    }
                    Some(j)
                } else if b.get(i + 2) == Some(&b'\'') {
                    Some(i + 2)
                } else {
                    None
                };
                match close {
                    Some(j) if j < b.len() => {
                        out.push_str(&src[i..=j]);
                        i = j + 1;
                    }
                    _ => {
                        out.push('\'');
                        i += 1;
                    }
                }
            }
            b'{' => {
                depth += 1;
                opened = true;
                out.push('{');
                i += 1;
            }
            b'}' => {
                depth -= 1;
                out.push('}');
                i += 1;
                if opened && depth == 0 {
                    break;
                }
            }
            c => {
                out.push(c as char);
                i += 1;
            }
        }
    }
    if !opened || depth != 0 {
        return None;
    }
    Some(out.split_whitespace().collect::<Vec<_>>().join(" "))
}

/// Whether the first `(...)` in a function's text has anything in it.
///
/// This is the line between the two kinds of function a proof is built out of: a
/// function that takes arguments is a combinator or a builder, and one that takes
/// none can be a theorem. `None` means the signature could not be read at all.
fn takes_arguments(text: &str) -> Option<bool> {
    let open = text.find('(')?;
    let mut depth = 0i32;
    for (i, c) in text[open..].char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(!text[open + 1..open + i].trim().is_empty());
                }
            }
            _ => {}
        }
    }
    None
}

/// Why a `helpers.tsv` row for `name` is not one, or `None` when it is.
///
/// A row is evidence that somebody looked at a function a proof is built out of.
/// A public function may always be one. A private function may be one only when it
/// takes arguments: a function that takes none can be a theorem, and recording a
/// theorem as a helper would hide it from the catalogue, which counts exactly that
/// - a function that builds a theorem and no `derived()` list names. That is the
/// one rule this must not lose: a private helper becomes recordable, a theorem
/// does not become a helper.
fn helper_problem(src: &str, name: &str) -> Option<String> {
    let (public, text) = fn_body(src, name)?;
    if public {
        return None;
    }
    match takes_arguments(&text) {
        Some(true) => None,
        Some(false) => Some(format!(
            "`{name}` takes no arguments, so it is not a helper: a function with no arguments can be a theorem, and this row would record a theorem nobody registered as one somebody looked at"
        )),
        None => Some(format!(
            "`{name}` has no signature this can read, so it cannot be recorded as a helper"
        )),
    }
}

/// Whether `b[i]` opens a raw string: an `r`, not the tail of an identifier,
/// followed by any number of `#` and a `"`.
fn is_raw_string_start(b: &[u8], i: usize) -> bool {
    let before_is_ident = i > 0
        && (b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
    if before_is_ident {
        return false;
    }
    let mut j = i + 1;
    while b.get(j) == Some(&b'#') {
        j += 1;
    }
    b.get(j) == Some(&b'"')
}

/// Every theorem a cell names, with the fingerprint the tree has for it, one
/// `NAME<TAB>FILE<TAB>LINE<TAB>FINGERPRINT` line each.
fn print_digests(root: &Path, cells: &[Cell], all: bool) {
    let dir = root.join(SRC);
    let named: BTreeSet<(String, String)> = cells
        .iter()
        .flat_map(|c| evidence_theorems_in_files(&c.evidence))
        .collect();
    if all {
        // Every function a proof is built out of, including the ones no cell
        // names: a helper carries most of the edges a blast radius walks.
        let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
            .map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.path()).collect())
            .unwrap_or_default();
        files.sort();
        for path in &files {
            if path.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let Ok(src) = std::fs::read_to_string(path) else {
                continue;
            };
            let file = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            for name in recordable_fns_in(&src) {
                if named.contains(&(name.clone(), file.to_string())) {
                    continue;
                }
                match theorem_text(&src, &name) {
                    Some(text) => println!("{name}\t{file}\t{}", digest_of(&text)),
                    None => println!("{name}\t{file}\t-"),
                }
            }
        }
        return;
    }
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    for cell in cells {
        for piece in cell.evidence.split(';') {
            let piece = piece.trim();
            let Some(rest) = piece.strip_prefix("theorem ") else {
                continue;
            };
            let mut it = rest.split_whitespace();
            let (Some(tname), Some(where_)) = (it.next(), it.next()) else {
                continue;
            };
            let (file, line) = match where_.rsplit_once(':') {
                Some((f, l)) => (f, l),
                None => (where_, ""),
            };
            if !seen.insert((tname.to_string(), file.to_string())) {
                continue;
            }
            let Ok(src) = std::fs::read_to_string(dir.join(file)) else {
                continue;
            };
            match theorem_text(&src, tname) {
                Some(text) => println!("{tname}\t{file}\t{line}\t{}", digest_of(&text)),
                None => println!("{tname}\t{file}\t{line}\t-"),
            }
        }
    }
}

/// `matrix --renumber`: write into the source the line number the tree has for
/// every theorem a cell names, and nothing else unless asked.
///
/// Both are written by hand beside the cell -
/// `theorem("z_distinct", "z.rs", 161, "d9dde8494ffee8ab")` - and a commit that
/// inserts a line above a recorded theorem leaves the number behind. `--check`
/// refuses a number that is not where the name is, because the number is a claim
/// about the tree and a claim that no longer matches the tree is false. What this
/// does is write the number the tree has, so the next move is a one-command fix
/// instead of a list of fifty that everybody has learned to scroll past.
///
/// It touches the digits of the line number and nothing else. Everything else -
/// the spacing, the order of the arguments, the rest of the line - is copied
/// through, so `git diff` after a run is the numbers and no more. Running it twice
/// writes nothing the second time.
///
/// A fingerprint is a different kind of statement from a number. The number says
/// where the theorem is, and the tree answers it mechanically; the fingerprint says
/// the proof still says what the cell was written about, and only a person knows
/// that. So this refuses to write one unless `--digests` says so, and the refusal
/// is loud: a command that quietly re-blessed an edited proof body would be the
/// same defect as a check that stopped running - the failure loud, the fix silent.
fn renumber(root: &Path, digests: bool) -> i32 {
    let dir = root.join(SRC);
    let mut files: Vec<PathBuf> = match std::fs::read_dir(&dir) {
        Ok(rd) => rd.filter_map(|e| e.ok().map(|e| e.path())).collect(),
        Err(e) => {
            eprintln!("matrix: {}: {e}", dir.display());
            return 2;
        }
    };
    files.sort();
    // Every source file first: a cell in one file names a theorem in another, so
    // the line a cell records is read from the file it names and not from the one
    // it is written in.
    let mut sources: BTreeMap<String, String> = BTreeMap::new();
    for path in &files {
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let (Ok(text), Some(name)) = (
            std::fs::read_to_string(path),
            path.file_name().and_then(|n| n.to_str()),
        ) else {
            continue;
        };
        sources.insert(name.to_string(), text);
    }
    let mut moved_lines = 0usize;
    let mut moved_digests = 0usize;
    let mut refused_digests: Vec<String> = Vec::new();
    let mut rewritten = 0usize;
    for path in &files {
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        let mut out = String::with_capacity(text.len());
        let mut touched = false;
        for chunk in text.split_inclusive('\n') {
            match renumber_line(
                chunk,
                &sources,
                &mut moved_lines,
                &mut moved_digests,
                &mut refused_digests,
                digests,
            ) {
                Some(new) => {
                    out.push_str(&new);
                    touched = true;
                    rewritten += 1;
                }
                None => out.push_str(chunk),
            }
        }
        if touched {
            let written = std::fs::write(path, out);
            if let Err(e) = written {
                eprintln!("matrix: {}: {e}", path.display());
                return 2;
            }
        }
    }
    println!(
        "matrix: renumbered {rewritten} evidence record(s) in {SRC}: {moved_lines} line number(s) and {moved_digests} fingerprint(s)"
    );
    if refused_digests.is_empty() {
        return 0;
    }
    for r in &refused_digests {
        println!("matrix: fingerprint refused {r}");
    }
    eprintln!(
        "matrix: {} fingerprint(s) differ from the tree and this command does not write those; a \
         number says where the theorem is and the tree answers it, a fingerprint says the proof \
         still says the same thing and only a person knows that. Write the digest the check \
         printed, or pass --digests to have this command write it",
        refused_digests.len()
    );
    1
}

/// The `theorem(NAME, FILE, LINE, FINGERPRINT)` on one line, rewritten in place.
///
/// `None` when the line carries no such call, or when what it records is already
/// what the tree has. Only two spans are replaced; everything between them is
/// copied, so a line that moves one digit does not also change its spacing.
fn renumber_line(
    line: &str,
    sources: &BTreeMap<String, String>,
    moved_lines: &mut usize,
    moved_digests: &mut usize,
    refused_digests: &mut Vec<String>,
    digests: bool,
) -> Option<String> {
    const OPEN: &str = "theorem(";
    let mut out = String::with_capacity(line.len() + 8);
    let mut cursor = 0usize;
    let mut changed = false;
    while let Some(rel) = line[cursor..].find(OPEN) {
        let open_end = cursor + rel + OPEN.len();
        out.push_str(&line[cursor..open_end]);
        match rewrite_one(
            &line[open_end..],
            sources,
            moved_lines,
            moved_digests,
            refused_digests,
            digests,
        ) {
            Some((new, used)) => {
                out.push_str(&new);
                cursor = open_end + used;
                changed = true;
            }
            None => cursor = open_end,
        }
    }
    if !changed {
        return None;
    }
    out.push_str(&line[cursor..]);
    Some(out)
}

/// One `theorem(NAME, FILE, LINE, FINGERPRINT)` call, from the character after
/// `theorem(` to its closing bracket: the rewritten text and how much of `rest` it
/// used. `None` when the call is not one of these, or when it already records what
/// the tree has.
///
/// A line can carry two of them - `z/transport` names `z_trans` and `z_sym` - and a
/// pass that rewrote only the first would leave the second stale for ever.
fn rewrite_one(
    rest: &str,
    sources: &BTreeMap<String, String>,
    moved_lines: &mut usize,
    moved_digests: &mut usize,
    refused_digests: &mut Vec<String>,
    digests: bool,
) -> Option<(String, usize)> {
    let (name, i) = quoted(rest, 0)?;
    let i = skip_ws(rest, i);
    let i = expect(rest, i, ',')?;
    let i = skip_ws(rest, i);
    let (file, i) = quoted(rest, i)?;
    let i = skip_ws(rest, i);
    let i = expect(rest, i, ',')?;
    let i = skip_ws(rest, i);
    let number_start = i;
    let number_end = number_start
        + rest[number_start..]
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .count();
    if number_end == number_start {
        return None;
    }
    let recorded: usize = rest[number_start..number_end].parse().ok()?;
    let i = skip_ws(rest, number_end);
    let i = expect(rest, i, ',')?;
    let i = skip_ws(rest, i);
    let digest_start = i + 1;
    let (digest, digest_end) = quoted(rest, i)?;
    let close = digest_end - 1 + rest[digest_end - 1..].find(')')? + 1;

    let src = sources.get(&file)?;
    let want_line = theorem_line(src, &name)?;
    let want_digest = digest_of(&theorem_text(src, &name)?);
    let line_moved = recorded != want_line;
    let digest_moved = digest != want_digest;
    if !line_moved && !digest_moved {
        return None;
    }
    if line_moved {
        *moved_lines += 1;
    }
    let write_digest = digest_moved && digests;
    if write_digest {
        *moved_digests += 1;
    }
    if digest_moved && !digests {
        refused_digests.push(format!(
            "{file}: `{name}` records `{digest}` and the tree hashes to `{want_digest}`"
        ));
    }

    let mut new = String::with_capacity(close + 8);
    new.push_str(&rest[..number_start]);
    new.push_str(&want_line.to_string());
    new.push_str(&rest[number_end..digest_start]);
    if write_digest {
        new.push_str(&want_digest);
    } else {
        new.push_str(&digest);
    }
    // `digest_end - 1` is the closing quote, and it has to survive.
    new.push_str(&rest[digest_end - 1..close]);
    Some((new, close))
}

/// The string literal at `i`, and the index just past its closing quote.
fn quoted(text: &str, i: usize) -> Option<(String, usize)> {
    if text[i..].chars().next()? != '"' {
        return None;
    }
    let rest = &text[i + 1..];
    let end = rest.find('"')?;
    Some((rest[..end].to_string(), i + 1 + end + 1))
}

fn skip_ws(text: &str, mut i: usize) -> usize {
    while let Some(c) = text[i..].chars().next() {
        if !c.is_whitespace() {
            break;
        }
        i += c.len_utf8();
    }
    i
}

fn expect(text: &str, i: usize, want: char) -> Option<usize> {
    if text[i..].chars().next()? == want {
        Some(i + want.len_utf8())
    } else {
        None
    }
}

/// Every function `helpers.tsv` can carry a row for, by name, in the order they
/// are written: the public ones, and the private ones that take arguments and
/// give back a theorem.
///
/// A private function that takes no arguments is not here on purpose. It can be a
/// theorem, and a row for it would be a theorem recorded as a helper: the
/// catalogue counts exactly that, and this file is what it counts against.
fn recordable_fns_in(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for name in fn_names_in(text) {
        if body_of(text, &name, "pub fn ").is_some() {
            out.push(name);
            continue;
        }
        // A `pub(crate)` function is recordable the same way a private one is: it
        // takes arguments, it gives back a theorem, and a row for it is the only
        // thing that keeps it from being an unaccounted builder.
        let private = body_of(text, &name, "pub(crate) fn ")
            .or_else(|| body_of(text, &name, "fn "));
        let Some(body) = private else {
            continue;
        };
        if takes_arguments(&body) == Some(true) && returns_a_theorem(&body) {
            out.push(name);
        }
    }
    out
}

/// Every `fn` in this file, public or not, by name, in the order they are written.
fn fn_names_in(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in text.lines() {
        let t = line.trim_start();
        // `pub(crate)` is a spelling the scan did not know, so a crate-visible
        // function was never enumerated and its missing row was never asked for.
        let t = t
            .strip_prefix("pub(crate) ")
            .or_else(|| t.strip_prefix("pub "))
            .unwrap_or(t);
        let Some(rest) = t.strip_prefix("fn ") else {
            continue;
        };
        let name: String = rest
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        if !name.is_empty() && !out.contains(&name) {
            out.push(name);
        }
    }
    out
}

/// Whether the return type of a function carries a theorem.
fn returns_a_theorem(text: &str) -> bool {
    let Some(open) = text.find('(') else {
        return false;
    };
    let mut depth = 0i32;
    let mut close = None;
    for (i, c) in text[open..].char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(open + i);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(close) = close else {
        return false;
    };
    let sig = text[close + 1..].split('{').next().unwrap_or("");
    match sig.split_once("->") {
        Some((_, ret)) => ret.contains("Thm"),
        None => false,
    }
}

/// What is wrong with the reasons in `unclaimed.tsv`, given the theorems the
/// tree has and the ones a proved cell names.
///
/// Every key here is the pair, name and file. A name is not a key in this tree:
/// `le_trans` is a theorem in one module and again in another, so a reason filed
/// under one of them must not answer for the other, and a cell that names one
/// must not silence the other.
fn theorem_reason_failures(
    theorems: &[(String, String)],
    unclaimed: &[(String, String, String)],
    claimed: &BTreeSet<(String, String)>,
) -> Vec<String> {
    let mut failures = Vec::new();
    let excepted: BTreeSet<(String, String)> = unclaimed
        .iter()
        .map(|(n, _, f)| (n.clone(), f.clone()))
        .collect();
    let known: BTreeSet<(String, String)> =
        theorems.iter().map(|(n, f)| (n.clone(), f.clone())).collect();
    for (name, file) in theorems {
        let key = (name.clone(), file.clone());
        if claimed.contains(&key) || excepted.contains(&key) {
            continue;
        }
        failures.push(format!(
            "theorem `{name}` in {file}: no cell names it and {UNCLAIMED} does not carry a reason"
        ));
    }
    for (name, _, file) in unclaimed {
        let key = (name.clone(), file.clone());
        if !known.contains(&key) {
            failures.push(format!(
                "`{name}` is listed in {UNCLAIMED} as a theorem in {file}, and it is not one any more"
            ));
        }
        if claimed.contains(&key) {
            failures.push(format!(
                "`{name}` is a cell's evidence in {file} and also carries a reason in {UNCLAIMED}; drop the reason"
            ));
        }
    }
    failures
}

/// The helper fingerprints: one row per function no cell names.
fn read_helpers(path: &Path) -> Result<Vec<(String, String, String)>, String> {
    let text = match std::fs::read_to_string(path) {
        Ok(t) => t,
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 3 {
            return Err(format!(
                "{}:{}: a row is name, file, fingerprint; this line has {}",
                path.display(),
                n + 1,
                f.len()
            ));
        }
        out.push((f[0].to_string(), f[1].to_string(), f[2].to_string()));
    }
    Ok(out)
}

/// The cells that lean on a function, appended to `into`.
fn blast_radius(
    root: &Path,
    cells: &[Cell],
    callers: &mut Option<graph::Callers>,
    file: &str,
    name: &str,
    into: &mut Vec<String>,
) {
    if callers.is_none() {
        *callers = graph::Callers::of_tree(root);
    }
    let Some(index) = callers.as_ref() else {
        return;
    };
    for (qualified, hops) in index.callers_of(Path::new(file), name) {
        let leaning = qualified.rsplit("::").next().unwrap_or("");
        for other in cells {
            if evidence_theorems(&other.evidence).iter().any(|n| n == leaning) {
                into.push(format!(
                    "{} leans on `{leaning}`, which is {hops} call(s) from `{name}`",
                    other.name()
                ));
            }
        }
    }
}

/// Does this signature give back a theorem?
///
/// The path is part of the type: `Result<Thm, Error>` and
/// `Result<crate::kernel::Thm, crate::kernel::Error>` are the same return type.
/// The scan read the first spelling only, so four functions in `tensor.rs` that
/// build a theorem were counted as helpers, and `tensor` read as a module with
/// no theorems in it.
fn signature_returns_a_theorem(sig: &str) -> bool {
    let flat = sig.replace("crate::kernel::", "").replace("kernel::", "");
    flat.contains("Result<Thm") || flat.contains("-> Thm")
}

/// Every `pub fn` in this file whose return type is a theorem.
fn theorems_in(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(p) = text[at..].find("pub fn ") {
        let start = at + p + "pub fn ".len();
        let name: String = text[start..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        match text[start..].find('{') {
            Some(b) => {
                let sig = &text[start..start + b];
                if signature_returns_a_theorem(sig) && !name.is_empty() {
                    out.push(name);
                }
                at = start + b;
            }
            None => break,
        }
    }
    out
}

/// The theorem names a cell's evidence column carries.
fn evidence_theorems(evidence: &str) -> Vec<String> {
    let mut out = Vec::new();
    for piece in evidence.split(';') {
        let piece = piece.trim();
        if let Some(rest) = piece.strip_prefix("theorem ")
            && let Some(name) = rest.split_whitespace().next() {
                out.push(name.to_string());
            }
    }
    out
}

/// The theorems a cell names, each with the file it is in.
///
/// A name is not a key in this tree: `le_trans` and `le_antisym` are written in
/// `order.rs` and again beside other proofs, so a set of names alone lets one
/// file's theorem stand for another's - the row is skipped where it was needed,
/// or checked against the wrong body.
fn evidence_theorems_in_files(evidence: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for piece in evidence.split(';') {
        let piece = piece.trim();
        let Some(rest) = piece.strip_prefix("theorem ") else {
            continue;
        };
        let mut it = rest.split_whitespace();
        let (Some(name), Some(where_)) = (it.next(), it.next()) else {
            continue;
        };
        let file = where_.rsplit_once(':').map(|(f, _)| f).unwrap_or(where_);
        out.push((name.to_string(), file.to_string()));
    }
    out
}

fn evidence_tests(evidence: &str) -> Vec<String> {
    let mut out = Vec::new();
    for piece in evidence.split(';') {
        let piece = piece.trim();
        if let Some(rest) = piece.strip_prefix("test ") {
            out.push(rest.to_string());
        }
    }
    out
}

/// The keys `removed-tests.tsv` records, one per test or one per file.
fn owed_tests(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(text) = std::fs::read_to_string(root.join(REMOVED)) else {
        return out;
    };
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(key) = line.split('\t').next() {
            out.insert(key.trim().to_string());
        }
    }
    out
}

/// Whether the debt table covers a test: by its own key, or by its file, which is
/// how one row can name twenty claims without twenty rows.
/// The cells an owner has withdrawn: `gates/matrix/withdrawn.tsv`, one cell per
/// line, with the claim, the reason and the replacement.
///
/// A withdrawal is the one way a cell may move backwards on a branch. The
/// regression rule compares against the merge base, so without a record like this
/// a withdrawal could never be reviewed as a pull request at all - it would have
/// to be pushed to main, which is the thing the rule exists to prevent.
fn withdrawn_cells(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(text) = std::fs::read_to_string(root.join("gates/matrix/withdrawn.tsv")) else {
        return out;
    };
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(cell) = line.split('\t').next() {
            out.insert(cell.to_string());
        }
    }
    out
}

fn owed_covers(owed: &BTreeSet<String>, path: &str, test: &str) -> bool {
    owed.contains(&format!("{path}::{test}")) || owed.contains(path)
}

/// The kernel's own rules: a `pub fn` in `kernel.rs` that builds a theorem. A
/// rule is trusted by construction - it makes the theorem rather than deriving
/// it - so a cell whose only evidence is one of these is proved given a rule,
/// not proved from nothing. the kernel's rule list names 35 of them and not all of
/// them, which is why this reads `kernel.rs` and not the list.
fn kernel_rules(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let path = root.join(SRC).join("kernel.rs");
    if let Ok(text) = std::fs::read_to_string(path) {
        for name in theorems_in(&text) {
            out.insert(name);
        }
    }
    out
}

/// What a proved cell's evidence actually is. `closed` is a theorem the crate
/// derives; `trusted-rule` is a rule the kernel takes as given. They are not the
/// same strength, so they are not the same count.
fn evidence_kind(cell: &Cell, rules: &BTreeSet<String>) -> &'static str {
    let names = evidence_theorems(&cell.evidence);
    if names.is_empty() {
        return "none";
    }
    let trusted = names.iter().filter(|n| rules.contains(*n)).count();
    if trusted == names.len() {
        "trusted-rule"
    } else if trusted == 0 {
        "closed"
    } else {
        "mixed"
    }
}

/// What the kernel's rule list says a rule is, in its own words. The list's entries
/// read `name:  statement (why)`, so the statement is the text after the colon.
fn trusted_says(root: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let path = root.join(SRC).join("peano.rs");
    if let Ok(text) = std::fs::read_to_string(path) {
        let mut inside = false;
        for line in text.lines() {
            if line.contains("pub const TRUSTED") {
                inside = true;
                continue;
            }
            if inside {
                if line.trim() == "];" {
                    break;
                }
                if let Some(entry) = line.trim().strip_prefix('"')
                    && let Some((name, rest)) = entry.split_once(':') {
                        let statement = rest
                            .trim()
                            .trim_end_matches(['"', ','])
                            .trim()
                            .to_string();
                        out.insert(name.trim().to_string(), statement.to_string());
                    }
            }
        }
    }
    out
}

/// The two numbers the page reports about what the matrix cannot see: how many
/// of its theorem names no test calls, and how many no `report()` rebuilds.
fn counts(
    root: &Path,
    cells: &[Cell],
    records: &[Record],
) -> (String, usize, usize, Vec<String>, Vec<String>, Vec<String>) {
    let tree = crate_fingerprint(root).unwrap_or_else(|_| "unknown".to_string());
    let text = tests_text(root);
    let reported = reported(root);
    let mut names: BTreeSet<String> = BTreeSet::new();
    for c in cells.iter().filter(|c| c.state == "proved") {
        for n in evidence_theorems(&c.evidence) {
            names.insert(n);
        }
    }
    let not_called = names.iter().filter(|n| !text.contains(&format!("{n}("))).count();
    // A kernel rule is not a theorem a report can rebuild, so counting it as
    // unreported would turn a design decision into a defect.
    let rules = kernel_rules(root);
    let not_reported = names
        .iter()
        .filter(|n| !reported.contains(*n) && !rules.contains(*n))
        .count();
    let of_kind = |kind: &str| -> Vec<String> {
        records
            .iter()
            .filter(|r| r.kind == kind)
            .map(|r| r.line())
            .collect()
    };
    (
        tree,
        not_called,
        not_reported,
        of_kind("wrong-estimate"),
        of_kind("wrong-statement"),
        of_kind("wording-review"),
    )
}


/// The two ways a citation goes stale without anything failing.
///
/// A cell writes `theorem("name", "file.rs", line, "digest")` beside itself. The digest
/// catches a theorem whose body moved. Nothing caught a line number past the end of its
/// file - `order.rs:161` cited line 474 of a file with 341 lines - and nothing caught a
/// name the tree does not define at all (`zero_sum_all`). Both were true when written and
/// neither has been since.
///
/// Two checks, both over the rows already loaded, both naming the row:
/// 1. a cited file with fewer lines than the cited line number;
/// 2. a cited name with no definition anywhere in `crates/burhan/src`.
///
/// A script citation resolves against the library now that the proofs are one file:
/// `library.proofs` is the path, and the entry it names has to be in there.
/// Every entry in `crates/burhan/library.proofs` and the state its run recorded.
///
/// `probes --check` is what measures those states; this reads them, so a cell that cites a
/// script can be checked against the one file the scripts live in.
fn library_states(root: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let Ok(text) = std::fs::read_to_string(root.join("crates/burhan/library.proofs")) else {
        return out;
    };
    let mut cur: Option<String> = None;
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("=== ") {
            cur = Some(name.trim().to_string());
            continue;
        }
        if let (Some(name), Some(state)) = (cur.as_ref(), line.strip_prefix("state: ")) {
            out.insert(name.clone(), state.trim().to_string());
            cur = None;
        }
    }
    out
}

fn citations_resolve(root: &Path, cells: &[Cell]) -> Vec<String> {
    let dir = root.join("crates/burhan/src");
    let mut defined: Option<BTreeSet<String>> = None;
    let library = library_states(root);
    let mut out = Vec::new();
    // A `proved` cell has to be proved by something: `none(name)` says there is no
    // proof of `name`, which is the truth for an `owed` cell and a contradiction on a
    // `proved` one. `add/commutative` stood that way - proved, with `none(add_comm)`
    // as its whole evidence, and no theorem called `add_comm` anywhere.
    for cell in cells {
        if cell.state == "proved"
            && !cell.evidence.split(';').any(|piece| {
                let piece = piece.trim();
                piece.starts_with("script ") || piece.starts_with("theorem ") || piece.starts_with("test ")
            })
        {
            out.push(format!(
                "{}: is `proved` and every piece of its evidence is `none` - a cell proved on nothing: {}",
                cell.name(),
                cell.evidence.trim()
            ));
        }
    }
    for cell in cells {
        for piece in cell.evidence.split(';') {
            let piece = piece.trim();
            if let Some(nname) = piece.strip_prefix("none ") {
                let row = format!("{} / {}", cell.row, cell.column);
                // A script that exists is not a proof: `zero_le.script` sits there and does
                // not run, because the `le` tactic went. The rule is that a script which
                // *closes* makes `none` a lie; one that refuses is what `none` is for.
                let path = root.join("crates/burhan/proofs").join(format!("{nname}.script"));
                let state = library.get(nname).map(String::as_str).unwrap_or("");
                let closes = if path.exists() {
                    std::process::Command::new("./target/debug/burhan-script")
                        .arg(&path)
                        .current_dir(root)
                        .output()
                        .map(|o| o.status.success())
                        .unwrap_or(false)
                } else {
                    state.starts_with("closed")
                };
                if closes {
                    out.push(format!(
                        "{row}: says `none` for `{nname}` and the library records it closed - a proof nobody recorded"
                    ));
                }
                continue;
            }
            if let Some(rest) = piece.strip_prefix("script ") {
                let mut it = rest.split_whitespace();
                let (Some(sname), Some(path)) = (it.next(), it.next()) else { continue };
                let row = format!("{} / {}", cell.row, cell.column);
                if !root.join("crates/burhan").join(path).exists() {
                    out.push(format!("{row}: cites `{sname}` at {path}, and that file is not there"));
                } else if path.ends_with("library.proofs") && !library.contains_key(sname) {
                    out.push(format!("{row}: cites `{sname}` in the library, and it has no entry by that name"));
                } else if path.ends_with("library.proofs")
                    && !library[sname].starts_with("closed")
                {
                    // An entry can be there and never have closed: `z/identity` cited
                    // `z_refl` for weeks, and the row was `proved` on a script the
                    // kernel refused at step five. Resolving a name is not the check;
                    // the state the run recorded is.
                    out.push(format!(
                        "{row}: cites `{sname}` in the library, and its state is `{}` - a cell proved on an entry that did not close",
                        library[sname]
                    ));
                }
                continue;
            }
            let Some(rest) = piece.strip_prefix("theorem ") else { continue };
            let mut it = rest.split_whitespace();
            let (Some(tname), Some(where_)) = (it.next(), it.next()) else { continue };
            let (file, line) = match where_.rsplit_once(':') {
                Some((f, l)) => (f, l),
                None => (where_, ""),
            };
            let row = format!("{} / {}", cell.row, cell.column);
            match std::fs::read_to_string(dir.join(file)) {
                Ok(src) => {
                    if let Ok(n) = line.parse::<usize>() {
                        let lines = src.lines().count();
                        if n > lines {
                            out.push(format!(
                                "{row}: cites `{tname}` at {file}:{n} and {file} has {lines} lines"
                            ));
                        }
                    }
                }
                Err(e) => out.push(format!("{row}: cites {file} and it cannot be read: {e}")),
            }
            if defined.is_none() {
                let mut names = BTreeSet::new();
                if let Ok(entries) = std::fs::read_dir(&dir) {
                    for e in entries.flatten() {
                        let p = e.path();
                        if p.extension().and_then(|x| x.to_str()) != Some("rs") { continue }
                        if let Ok(text) = std::fs::read_to_string(&p) {
                            for l in text.lines() {
                                let t = l.trim_start();
                                for kw in ["pub fn ", "fn "] {
                                    if let Some(rest) = t.strip_prefix(kw) {
                                        let name: String =
                                            rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                                        if !name.is_empty() { names.insert(name); }
                                    }
                                }
                            }
                        }
                    }
                }
                defined = Some(names);
            }
            if let Some(names) = &defined {
                if !names.contains(tname) {
                    out.push(format!("{row}: cites `{tname}`, and no file in crates/burhan/src defines it"));
                }
            }
        }
    }
    out
}

pub fn run(args: &[String]) -> i32 {
    let mut root = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut write = false;
    let mut print_digests_wanted = false;
    let mut renumber_wanted = false;
    let mut digests_wanted = false;
    let mut all = false;
    let mut census_from: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--check" => {}
            "--write" => write = true,
            "--print-digests" => print_digests_wanted = true,
            "--census" => {
                i += 1;
                match args.get(i) {
                    Some(p) => census_from = Some(PathBuf::from(p)),
                    None => {
                        eprintln!("matrix: --census needs a file");
                        return 2;
                    }
                }
            }
            "--renumber" => renumber_wanted = true,
            "--digests" => digests_wanted = true,
            "--all" => all = true,
            "--root" => {
                i += 1;
                match args.get(i) {
                    Some(p) => root = PathBuf::from(p),
                    None => {
                        eprintln!("matrix: --root needs a directory");
                        return 2;
                    }
                }
            }
            other => {
                eprintln!("matrix: unknown argument `{other}`");
                eprintln!(
                    "usage: cargo xtask matrix [--check | --write | --renumber [--digests] | --print-digests [--all]] [--census PATH] [--root DIR]"
                );
                return 2;
            }
        }
        i += 1;
    }

    let cells = match scan_cells(&root) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("matrix: {e}");
            return 2;
        }
    };
    if print_digests_wanted {
        print_digests(&root, &cells, all);
        return 0;
    }
    if renumber_wanted {
        return renumber(&root, digests_wanted);
    }
    // A citation that was true when written and nothing since. Both checks name the row,
    // and both run before either mode does anything with the grid.
    // The backlog as a number that moves, on every run, next to the row count. A row that
    // says `none` is a promise the law should be proved; a silence would be a number that
    // nobody can see going down.
    let none_rows = cells.iter().filter(|c| c.evidence.split(';').any(|p| p.trim().starts_with("none "))).count();
    eprintln!("matrix: {} row(s), {none_rows} with no proof yet", cells.len());
    let stale = citations_resolve(&root, &cells);
    if !stale.is_empty() {
        for s in &stale {
            eprintln!("matrix: {s}");
        }
        eprintln!("matrix: {} citation(s) that do not resolve", stale.len());
        return 1;
    }
    // The rules that need the whole set, before either mode does anything with
    // it: a cell declared twice, and a place in the grid nobody declared. A page
    // written from a broken grid is a page that says `undefined` where nobody
    // decided anything.
    let grid = grid_failures(&cells);
    if !grid.is_empty() {
        for g in &grid {
            eprintln!("matrix: {g}");
        }
        return 1;
    }
    let records = match read_records(&root.join(RECORDS)) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("matrix: {e}");
            return 2;
        }
    };
    let unclaimed = match read_unclaimed(&root.join(UNCLAIMED)) {
        Ok(u) => u,
        Err(e) => {
            eprintln!("matrix: {e}");
            return 2;
        }
    };
    let unbound = match read_unbound(&root.join(UNBOUND)) {
        Ok(u) => u,
        Err(e) => {
            eprintln!("matrix: {e}");
            return 2;
        }
    };

    let rules = kernel_rules(&root);
    let trusted = trusted_says(&root);

    if write {
        if let Err(e) = burhan_builds(&root) {
            eprintln!("matrix: the crate does not build, so no cell in it is proved: {e}");
            return 1;
        }
        let statements = match kernel_statements(&root, census_from.as_deref()) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("matrix: {e}");
                return 2;
            }
        };
        let stamp = match crate_fingerprint(&root) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("matrix: {e}");
                return 2;
            }
        };
        let (tree, not_called, not_reported, wrong, wrong_statements, wording) =
        counts(&root, &cells, &records);
        let page = render(&cells, &unclaimed, &unbound, &tree, not_called, not_reported, &wrong, &wrong_statements, &wording, &statements, &rules, &trusted);
        if let Err(e) = write_generated(&root, &statements, &page) {
            eprintln!("matrix: {e}");
            return 2;
        }
        println!(
            "matrix: wrote {STATEMENTS} ({} statements) and {PAGE} ({} lines) from {} cells and {} unclaimed theorems, measured on {stamp}",
            statements.len(),
            page.lines().count(),
            cells.len(),
            unclaimed.len()
        );
        return 0;
    }

    // Every theorem in the crate, by name, with the file it is in.
    let mut theorems: Vec<(String, String)> = Vec::new();
    let dir = root.join(SRC);
    let mut files: Vec<PathBuf> = match std::fs::read_dir(&dir) {
        Ok(rd) => rd.filter_map(|e| e.ok()).map(|e| e.path()).collect(),
        Err(e) => {
            eprintln!("matrix: {}: {e}", dir.display());
            return 2;
        }
    };
    files.sort();
    for path in &files {
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let text = match std::fs::read_to_string(path) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("matrix: {}: {e}", path.display());
                return 2;
            }
        };
        let file = match path.file_name().and_then(|f| f.to_str()) {
            Some(f) => f.to_string(),
            None => continue,
        };
        for name in theorems_in(&text) {
            theorems.push((name, file.clone()));
        }
    }

    let bounds = match scan_bounds(&root) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("matrix: {e}");
            return 2;
        }
    };
    // The owner's rule of 12 December: the matrix decides every cell. A cell
    // nobody wrote is a cell that cannot fail, and a table of those is a review
    // list wearing a detector's name.
    let mut failures: Vec<String> = Vec::new();
    // The tests the debt table records, read once: an `owed` cell's witness has to
    // be in it, and a cell may move off `proved` only when it is.
    let owed = owed_tests(&root);
    let withdrawn = withdrawn_cells(&root);
    failures.extend(bound_failures(&bounds));
    for cell in &cells {
        if cell.state == "unwritten" {
            failures.push(format!(
                "{}: unwritten, and the matrix decides every cell: proved, refuted, or not-a-shape with the reason it is not one",
                cell.name()
            ));
        }
    }
    // The cells that lean on a theorem whose fingerprint moved, and the index
    // that answers it. Built on the first mismatch and not before: it costs a
    // second of scan and a tree with nothing to report has nothing to ask.
    let mut suspects: Vec<String> = Vec::new();
    let mut callers: Option<graph::Callers> = None;


    // Rule: a branch never moves a claim backwards. `origin/main` is the state the
    // numbers are already measured on, so a cell that is `proved` there and not
    // here makes the matrix worse when it lands, whatever the conflict resolution
    // said. A check that cannot read `main` says so instead of passing.
    match baseline(&root) {
        Baseline::Read { rev, cells: before } => {
            for cell in &cells {
                // A cell may move off `proved` to `owed` when the debt table names
                // the witness it lost: that is the claim weakening in the open, with
                // the reason recorded, and the rule against moving a claim backwards
                // is what stops it happening quietly. Any other move off `proved` is
                // still refused.
                // At least one witness has to be recorded as owed, and every
                // witness that is still in the tree is checked by the evidence rule
                // below. Requiring *all* of them to be owed refused the two cells
                // that cite a second, living test beside the lost one.
                let owed_move = cell.state == "owed"
                    && cell
                        .evidence
                        .split(';')
                        .filter_map(|piece| piece.trim().strip_prefix("test "))
                        .any(|rest| {
                            rest.split_once("::")
                                .map(|(p, t)| owed_covers(&owed, p, t))
                                .unwrap_or(false)
                        });
                let withdrawn_here = withdrawn.contains(&cell.name());
                if let Some(was) = before.get(&cell.name())
                    && was == "proved" && cell.state != "proved" && !owed_move && !withdrawn_here {
                        failures.push(format!(
                            "{}: proved at {rev} and {} here; a branch does not move a claim backwards",
                            cell.name(),
                            cell.state
                        ));
                    }
            }
        }
        Baseline::Absent { why } => {
            println!(
                "matrix: no baseline ({why}), so the regression check did not run - this run is not a verdict on it"
            );
        }
    }

    // Rule zero: the crate builds. Everything below says a theorem is in the
    // tree, and a theorem in a crate that does not compile is a name.
    if let Err(e) = burhan_builds(&root) {
        failures.push(format!("burhan does not build: {e}"));
    }
    // The statements are generated from the crate, so there is no committed copy
    // left to compare them with: the check is on the content the crate produced
    // just now, and the file is written where a build output belongs. A statement
    // with no name, with no text, or with a tab in it is a line the file cannot
    // hold, and the page prints every one of them.
    let statements = match kernel_statements(&root, census_from.as_deref()) {
        Ok(m) => m,
        Err(e) => {
            failures.push(e);
            BTreeMap::new()
        }
    };
    if let Err(e) = statements_are_well_formed(&statements) {
        failures.push(e);
    }

    // Rule one: a cell's evidence resolves.
    for cell in &cells {
        let name = cell.name();
        let has_evidence = cell.evidence.trim() != "-" && !cell.evidence.trim().is_empty();
        if !has_evidence {
            match cell.state.as_str() {
                "proved" => failures.push(format!(
                    "{name}: proved and names no theorem"
                )),
                "refuted" => failures.push(format!(
                    "{name}: refuted and names no test, and a counterexample nobody asserts is a claim and not a finding"
                )),
                _ => {}
            }
            continue;
        }
        if cell.state == "unwritten" || cell.state == "not-a-shape" {
            failures.push(format!(
                "{name}: {} and carries evidence `{}`; one of the two is wrong",
                cell.state, cell.evidence
            ));
            continue;
        }
        for piece in cell.evidence.split(';') {
            let piece = piece.trim();
            if let Some(rest) = piece.strip_prefix("theorem ") {
                let mut it = rest.split_whitespace();
                let (tname, where_, digest) = match (it.next(), it.next()) {
                    (Some(a), Some(b)) => (a, b, it.next().unwrap_or("-")),
                    _ => {
                        failures.push(format!(
                            "{name}: `{piece}` is not `theorem NAME file.rs:LINE FINGERPRINT`"
                        ));
                        continue;
                    }
                };
                let (file, line) = match where_.rsplit_once(':') {
                    Some((f, l)) => (f, l.parse::<usize>().ok()),
                    None => (where_, None),
                };
                let path = dir.join(file);
                let src = match std::fs::read_to_string(&path) {
                    Ok(s) => s,
                    Err(_) => {
                        failures.push(format!(
                            "{name}: `{tname}` is in {file}, which is not in {SRC}"
                        ));
                        continue;
                    }
                };
                match theorem_line(&src, tname) {
                    None => failures.push(format!(
                        "{name}: proved by `{tname}`, and there is no `pub fn {tname}` in {file}"
                    )),
                    Some(found) => {
                        // A cited line is a claim about the tree, and a claim
                        // that no longer matches the tree is false. It used to be
                        // printed and passed, which let the numbers drift in
                        // silence for as long as nobody read the list - the same
                        // shape of bug as a page that points at a line that has
                        // moved. Any difference fails, and `--renumber` is the
                        // tool that writes the number the tree has.
                        if let Some(said) = line
                            && said != found {
                                failures.push(format!(
                                    "{name}: `{tname}` is at {file}:{found}, the record says {file}:{said}; a cited line is a claim about the tree, and `cargo xtask matrix --renumber` writes the number the tree has"
                                ));
                            }
                        // The name says a function is there; the fingerprint says
                        // it is still the function the cell was written about. A
                        // proof edited into proving something else kept its cell
                        // `proved` until this check existed.
                        if digest == "-" {
                            failures.push(format!(
                                "{name}: `{tname}` carries no fingerprint; a theorem's evidence is `theorem NAME file.rs:LINE FINGERPRINT`, and `cargo xtask matrix --print-digests` prints the one the tree has"
                            ));
                        } else {
                            match theorem_text(&src, tname) {
                                None => failures.push(format!(
                                    "{name}: `{tname}` is at {file}:{found}, and its body cannot be read from there"
                                )),
                                Some(text) => {
                                    let now = digest_of(&text);
                                    if now != digest {
                                        failures.push(format!(
                                            "{name}: `{tname}` changed since the cell was written: the declaration carries `{digest}` and {file} hashes to `{now}`. If the cell is still true of the new proof, write `{now}`; if it is not, the cell's state is what has to change"
                                        ));
                                        blast_radius(
                                            &root,
                                            &cells,
                                            &mut callers,
                                            file,
                                            tname,
                                            &mut suspects,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            } else if let Some(rest) = piece.strip_prefix("test ") {
                let (path, test) = match rest.split_once("::") {
                    Some(p) => p,
                    None => {
                        failures.push(format!(
                            "{name}: `{piece}` is not `test path::name`"
                        ));
                        continue;
                    }
                };
                let text = match std::fs::read_to_string(root.join(path)) {
                    Ok(t) => t,
                    Err(_) => {
                        // An owed cell names the witness it lost, and the file is
                        // the loss. It is not a quiet absence: the key must be in
                        // the debt table, or the cell is a claim with nothing
                        // behind it and no record that anything is missing.
                        if cell.state == "owed" && owed_covers(&owed, path, test) {
                            continue;
                        }
                        failures.push(if cell.state == "owed" {
                            format!(
                                "{name}: owed and names test `{test}` in {path}, which does not exist and is not recorded as owed in {REMOVED}"
                            )
                        } else {
                            format!("{name}: names test `{test}` in {path}, which does not exist")
                        });
                        continue;
                    }
                };
                let needle = format!("fn {test}");
                let found = text.lines().any(|l| {
                    let t = l.trim_start();
                    t.strip_prefix(&needle)
                        .map(|rest| rest.starts_with('(') || rest.starts_with('<'))
                        .unwrap_or(false)
                });
                if !found && !(cell.state == "owed" && owed_covers(&owed, path, test)) {
                    failures.push(if cell.state == "owed" {
                        format!(
                            "{name}: owed and names test `{test}`, and {path} has no `fn {test}` and no record of it as owed in {REMOVED}"
                        )
                    } else {
                        format!("{name}: names test `{test}`, and {path} has no `fn {test}`")
                    });
                }
            } else if piece.starts_with("none ") || piece.starts_with("script ") {
                // Readable, and deliberately not a failure: a row that says `none` is a
                // promise the law should be proved, and a row that cites a script cites
                // something a command runs. The citation gate checks both; this reader
                // only refuses what it cannot parse.
            } else {
                failures.push(format!(
                    "{name}: cannot read evidence `{piece}`; it is `theorem NAME file.rs:LINE`, `test path::name`, `script NAME path` or `none NAME`"
                ));
            }
        }
        if cell.state == "refuted" && evidence_tests(&cell.evidence).is_empty() {
            failures.push(format!(
                "{name}: refuted without a test; a cell says `refuted` only when a test asserts the counterexample"
            ));
        }
    }

    // Rule one and a half: every function a proof is built out of carries a
    // fingerprint, and the tree still hashes to it. The cells' theorems carry
    // theirs in the declaration; the helpers carry theirs here, because a helper
    // is where most of the edges in a proof actually are.
    let named_by_cell: BTreeSet<(String, String)> = cells
        .iter()
        .flat_map(|c| evidence_theorems_in_files(&c.evidence))
        .collect();
    let helper_rows = match read_helpers(&root.join(HELPERS)) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("matrix: {e}");
            return 2;
        }
    };
    let mut recorded: BTreeSet<(String, String)> = BTreeSet::new();
    for (hname, hfile, hdigest) in &helper_rows {
        recorded.insert((hname.clone(), hfile.clone()));
        let path = dir.join(hfile);
        let src = match std::fs::read_to_string(&path) {
            Ok(s) => s,
            Err(_) => {
                failures.push(format!(
                    "helper `{hname}`: {hfile} is not in {SRC}, so its fingerprint is a row about nothing"
                ));
                continue;
            }
        };
        match fn_body(&src, hname) {
            None => failures.push(format!(
                "helper `{hname}`: {hfile} has no `fn {hname}`, so its fingerprint is a row about nothing"
            )),
            Some((_, text)) => {
                if let Some(why) = helper_problem(&src, hname) {
                    failures.push(format!("helper `{hname}` in {hfile}: {why}"));
                }
                let now = digest_of(&text);
                if now != *hdigest {
                    failures.push(format!(
                        "helper `{hname}` in {hfile} changed since its fingerprint was written: the file carries `{hdigest}` and the tree hashes to `{now}`. If nothing that proves anything through it moved, write `{now}`"
                    ));
                    blast_radius(&root, &cells, &mut callers, hfile, hname, &mut suspects);
                }
            }
        }
    }
    // A function nobody fingerprinted is a hole in the same wall: it can change
    // and nothing is asked about it.
    for path in &files {
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let file = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        for name in recordable_fns_in(&src) {
            if named_by_cell.contains(&(name.clone(), file.to_string()))
                || recorded.contains(&(name.clone(), file.to_string()))
            {
                continue;
            }
            failures.push(format!(
                "`{name}` in {file} has no fingerprint; `cargo xtask matrix --print-digests --all` prints the rows {HELPERS} is missing"
            ));
        }
    }

    // Rule two: a theorem has a cell or a reason, and a reason that is now a
    // cell is a list that stopped being true.
    let claimed: BTreeSet<(String, String)> = cells
        .iter()
        .filter(|c| c.state == "proved")
        .flat_map(|c| evidence_theorems_in_files(&c.evidence))
        .collect();
    for f in theorem_reason_failures(&theorems, &unclaimed, &claimed) {
        failures.push(f);
    }

    // Rule three: a test has a cell or a reason. The population is the tests in
    // `crates/burhan/tests`, not the whole tree: every test in the tree would
    // make this a work list rather than a gate, and the crate is where the
    // claims the matrix is about are proven.
    let tests = match tests_in(&root) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("matrix: {e}");
            return 2;
        }
    };
    let mut bound: BTreeSet<String> = cells
        .iter()
        .flat_map(|c| evidence_tests(&c.evidence))
        .collect();
    // A test can also be the witness of a contract row. The bounds a reader refuses
    // past are not a shape of the matrix, so `gates/contracts.tsv` names the test
    // that drives each guard in its ninth column, and a test named there is bound
    // too. The contract gate is what checks the name exists; this reads the column.
    bound.extend(contract_tests(&root));
    // The third home: a test that pins a number. `gates/matrix/instruments.tsv` names
    // the test, the number and what the number measures; the rows are checked below.
    let (instruments, instrument_failures) = instrument_tests(&root);
    failures.extend(instrument_failures);
    bound.extend(instruments);
    // The rule is a rule and not a list: every test in this crate has to be the
    // evidence of a cell. A test with no cell is not recorded with a reason any
    // more - it is removed, so a tree where one exists is a tree that did not
    // finish removing it. `removed-tests.tsv` is the record of what went, not a
    // place to put the next one.
    for test in &tests {
        if bound.contains(test) {
            continue;
        }
        let file = test.split("::").next().unwrap_or(test);
        failures.push(format!(
            "test `{test}` in {file}: no cell names it, no contract row carries it and no \
             instrument row records it, and every test in this crate has to be the evidence of \
             a cell, the witness of a contract row, or an instrument that pins a number. Name it \
             in a cell's `evidence`, in the ninth column of its row in gates/contracts.tsv, in \
             gates/matrix/instruments.tsv with the number it asserts, or remove it and record it \
             in gates/matrix/removed-tests.tsv"
        ));
    }
    if !unbound.is_empty() {
        failures.push(format!(
            "{} is not empty ({} row(s)): a test with no cell is removed, not given a reason there",
            UNBOUND,
            unbound.len()
        ));
    }
    for (key, _) in &unbound {
        if !tests.contains(key) {
            failures.push(format!(
                "`{key}` is listed in {UNBOUND}, and no test by that name is in the file"
            ));
        }
        if bound.contains(key) {
            failures.push(format!(
                "`{key}` is a cell's evidence and also carries a reason in {UNBOUND}; drop the reason"
            ));
        }
    }

    // Rule four: the count cannot shrink.
    let proved = cells.iter().filter(|c| c.state == "proved").count();
    if cells.len() < FLOOR_CELLS {
        failures.push(format!(
            "{} cells, and the floor is {FLOOR_CELLS}: a matrix that loses cells stopped measuring",
            cells.len()
        ));
    }
    if proved < FLOOR_PROVED {
        failures.push(format!(
            "{proved} proved cells, and the floor is {FLOOR_PROVED}: a theorem that left the matrix left it in silence"
        ));
    }

    let (tree, not_called, not_reported, wrong, wrong_statements, wording) =
        counts(&root, &cells, &records);

    // A record belongs to a cell, so a record about a cell that is not declared is
    // a line under a heading that has lost its subject.
    for r in &records {
        if !cells.iter().any(|c| c.name() == r.cell) {
            failures.push(format!(
                "{RECORDS}: a `{}` record names `{}`, and no cell has that name",
                r.kind, r.cell
            ));
        }
    }

    // A proved cell's statement is the theorem's, read from the crate. A record
    // that still calls the wording wrong is a record about a statement the cell no
    // longer holds, and it hides the cells that do still need one.
    for r in records.iter().filter(|r| r.kind == "wording-review") {
        if let Some(c) = cells.iter().find(|c| c.name() == r.cell)
            && c.state == "proved"
        {
            failures.push(format!(
                "{}: proved, so its statement is the theorem's; the `wording-review` record in {RECORDS} is stale",
                r.cell
            ));
        }
    }

    // The page is what the data produces, and it is no longer a file in git: every
    // pull request regenerated it and conflicted with every other one on it. What
    // stands where the comparison against a committed copy stood is the page this
    // tree produces: every row present, one mark per column, and every mark the
    // state the data gives that cell. A renderer that drops a cell drops a claim,
    // and that is what this refuses.
    let rendered = render(&cells, &unclaimed, &unbound, &tree, not_called, not_reported, &wrong, &wrong_statements, &wording, &statements, &rules, &trusted);
    match page_is_complete(&rendered, &cells) {
        Ok(marks) => println!("matrix: the page carries {marks} marks, one per row and column"),
        Err(e) => failures.push(e),
    }
    // The same data and the same tree render the same page twice: a page that
    // changes between two renders of one tree is a page a reader cannot compare
    // with the one the last run published.
    let again = render(&cells, &unclaimed, &unbound, &tree, not_called, not_reported, &wrong, &wrong_statements, &wording, &statements, &rules, &trusted);
    if again != rendered {
        failures.push(format!(
            "{PAGE} is not the same twice: two renders of one tree disagree"
        ));
    }
    // `--check` writes them too: the run that verified the page is the run that
    // publishes it, so a reader reaches the page without anyone committing it.
    if let Err(e) = write_generated(&root, &statements, &rendered) {
        failures.push(e);
    }

    let mut by_state: Vec<(String, usize)> = STATES
        .iter()
        .map(|s| (s.to_string(), cells.iter().filter(|c| c.state == *s).count()))
        .collect();
    by_state.retain(|(_, n)| *n > 0);
    let states: Vec<String> = by_state
        .iter()
        .map(|(s, n)| format!("{n} {s}"))
        .collect();
    let shapes: Vec<String> = SHAPES
        .iter()
        .map(|sh| {
            format!(
                "{} {sh}",
                cells.iter().filter(|c| c.shape == *sh).count()
            )
        })
        .collect();
    // The counter the owner asked for: a cell the matrix cannot decide. It is the
    // `unwritten` count, because every other state is a decision - proved, refuted,
    // or not-a-shape - and `--check` refuses a table where it is not zero.
    let undecided = cells.iter().filter(|c| c.state == "unwritten").count();
    println!("matrix: undecided cells: {undecided}, and a cell the matrix cannot decide cannot fail");
    // The bound column, one word per row: whether the operation the row is about
    // has a bound the tree proves, has none, or produces no value for a bound to
    // be about. The reasons for the rows that are not `proven` are printed under
    // it, because `none` with nothing beside it is a shrug.
    let column: Vec<String> = bounds.iter().map(|b| format!("{}={}", b.row, b.bound)).collect();
    println!("matrix: bounded: {}", column.join(" "));
    for b in bounds.iter().filter(|b| b.bound != "proven") {
        println!("matrix: bounded {}: {} - {}", b.row, b.bound, b.why);
    }
    println!(
        "matrix: {} cells ({}; not-a-shape by shape: {}), {} theorems in {SRC} ({} unclaimed), {} tests in {TESTS} ({} unbound)",
        cells.len(),
        states.join(", "),
        shapes.join(", "),
        theorems.len(),
        unclaimed.len(),
        tests.len(),
        unbound.len()
    );
    if let Some(index) = &callers {
        // A theorem two cells name is one function: its mismatch is reported for
        // each cell that wrote it down, and the blast radius is the same list
        // both times.
        suspects.sort();
        suspects.dedup();
        for s in &suspects {
            // A suspect, not an invalid cell: a body that changed under the same
            // statement leaves its callers alone, and the fingerprint cannot tell
            // the two apart. The list says who leans on what, and the hop count
            // says whether it is the cell next door or six calls away.
            println!("matrix: suspect {s}");
        }
        // Always, with the list and without it: three names from a scan that
        // could not see read as three names and complete coverage.
        println!(
            "matrix: suspects: scan limits: {} reference(s) inside crates/burhan named more than one definition and were not followed; calls a macro expands to, calls through a generic parameter or a trait object, and anything outside a function or item body are not followed",
            index.burhan_ambiguous()
        );
    }
    if failures.is_empty() {
        println!("matrix: 0 failures");
        return 0;
    }
    for f in &failures {
        println!("matrix: {f}");
    }
    println!("matrix: {} failure(s)", failures.len());
    1
}


/// The mark a state prints as in the grid.
fn mark(state: &str) -> &'static str {
    match state {
        "proved" => "✓",
        "refuted" => "✗",
        "unwritten" => "—",
        _ => "·",
    }
}

/// The statements, one line per theorem: the name, a tab, the statement.
fn statements_text(statements: &BTreeMap<String, String>) -> String {
    let mut dump = String::new();
    for (name, statement) in statements {
        dump.push_str(&format!("{name}\t{statement}\n"));
    }
    dump
}

/// The two generated files, written where a build output belongs. Both modes write
/// them: neither is a diff against a committed copy any more, and a page only a
/// command can produce has to be produced somewhere a reader can reach.
fn write_generated(
    root: &Path,
    statements: &BTreeMap<String, String>,
    page: &str,
) -> Result<(), String> {
    let files = [(STATEMENTS, statements_text(statements)), (PAGE, page.to_string())];
    for (path, text) in files {
        let full = root.join(path);
        if let Some(dir) = full.parent()
            && let Err(e) = std::fs::create_dir_all(dir) {
                return Err(format!("{}: {e}", dir.display()));
            }
        if let Err(e) = std::fs::write(&full, &text) {
            return Err(format!("{}: {e}", full.display()));
        }
    }
    Ok(())
}

/// Every statement the file can hold: a name, a line of text, no tab in it.
fn statements_are_well_formed(statements: &BTreeMap<String, String>) -> Result<usize, String> {
    if statements.is_empty() {
        // Zero is the true state: the proofs went at `333e7b89` by decision and the library
        // starts again from the kernel. A page with no lines is what that looks like, and it
        // must read as a measurement rather than as a broken command. A census that *errors*
        // is still a failure - that is the case this must not swallow.
        return Ok(0);
    }
    for (name, statement) in statements {
        if name.trim().is_empty() {
            return Err("a statement has no name, and a line with no name cannot be read".to_string());
        }
        if statement.trim().is_empty() {
            return Err(format!("`{name}` has no statement: the crate printed an empty line for it"));
        }
        if statement.contains('\t') || statement.contains('\n') {
            return Err(format!(
                "the statement for `{name}` carries a tab or a newline, and the file is one statement per line"
            ));
        }
    }
    Ok(statements.len())
}

/// Every declaration the page carries, where the page puts it: one line per row of
/// the grid, one place per column, and each place the mark the declaration's state
/// gives it.
///
/// Both directions, because each one is invisible from the other side. A page that
/// lost a row, a column or a mark says something the data does not; a place the
/// page marks and no declaration fills is a claim that reaches nobody, and that is
/// the direction a scan loses without saying so - the page would print `undefined`
/// where nobody decided anything.
///
/// It is a function so a test can hand it a page that lost a cell: a check nobody
/// has seen refuse is a check nobody knows works.
fn page_is_complete(page: &str, cells: &[Cell]) -> Result<usize, String> {
    let mut checked = 0usize;
    for row in ROWS {
        let head = format!("| **{row}** |");
        let line = page
            .lines()
            .find(|l| l.starts_with(&head))
            .ok_or_else(|| format!("the page has no row for `{row}`"))?;
        let marks: Vec<&str> = line.trim_matches('|').split('|').map(str::trim).collect();
        if marks.len() != COLUMNS.len() + 1 {
            return Err(format!(
                "the row for `{row}` has {} cells and {} columns need {}",
                marks.len(),
                COLUMNS.len(),
                COLUMNS.len() + 1
            ));
        }
        for (i, column) in COLUMNS.iter().enumerate() {
            let cell = cells.iter().find(|c| c.row == row && c.column == *column);
            let cell = match cell {
                Some(c) => c,
                None => {
                    return Err(format!(
                        "the page marks `{row}/{column}` and no declaration fills it: the grid is {} rows by {} columns and every place in it is a claim",
                        ROWS.len(),
                        COLUMNS.len()
                    ));
                }
            };
            let want = mark(&cell.state);
            if marks[i + 1] != want {
                return Err(format!(
                    "the page says `{}` for `{row}/{column}` and the declaration says `{want}`",
                    marks[i + 1]
                ));
            }
            checked += 1;
        }
    }
    if checked != cells.len() {
        return Err(format!(
            "{} declarations and {checked} places in the grid: a cell is declared outside it",
            cells.len()
        ));
    }
    Ok(checked)
}

/// The page, from the two data files and nothing else. `--write` writes this
/// and `--check` compares it: a page that is not what the data produces is a
/// page that stopped being generated.
fn render(
    cells: &[Cell],
    unclaimed: &[(String, String, String)],
    unbound: &[(String, String)],
    tree: &str,
    not_called: usize,
    not_reported: usize,
    wrong: &[String],
    wrong_statements: &[String],
    wording: &[String],
    statements: &BTreeMap<String, String>,
    rules: &BTreeSet<String>,
    trusted: &BTreeMap<String, String>,
) -> String {
    // The rows come from `ROWS`, not from the declarations, so a row the data
    // forgot is a page that prints the place and the check that refuses it, rather
    // than a row that quietly leaves the page.
    let rows: Vec<&str> = ROWS.to_vec();
    let count = |s: &str| cells.iter().filter(|c| c.state == s).count();
    let proved: Vec<&Cell> = cells.iter().filter(|c| c.state == "proved").collect();
    let closed_cells: Vec<&Cell> = proved
        .iter()
        .copied()
        .filter(|c| evidence_kind(c, rules) == "closed")
        .collect();
    let trusted_cells: Vec<&Cell> = proved
        .iter()
        .copied()
        .filter(|c| evidence_kind(c, rules) == "trusted-rule")
        .collect();
    let mixed_cells: Vec<&Cell> = proved
        .iter()
        .copied()
        .filter(|c| evidence_kind(c, rules) == "mixed")
        .collect();
    let unwritten: Vec<&Cell> = cells.iter().filter(|c| c.state == "unwritten").collect();
    let mut bound_tests = 0usize;
    let mut bound_cells = 0usize;
    for c in cells {
        let n = evidence_tests(&c.evidence).len();
        bound_tests += n;
        if n > 0 {
            bound_cells += 1;
        }
    }
    let total_tests = bound_tests + unbound.len();
    let mut names: Vec<String> = proved
        .iter()
        .flat_map(|c| evidence_theorems(&c.evidence))
        .collect();
    names.sort();
    names.dedup();

    let mut out: Vec<String> = vec![
        "# The claims matrix for `crates/burhan`".to_string(),
        String::new(),
    ];
    out.push("Generated from the `cell!` declarations in `crates/burhan/src` by `cargo xtask".into());
    out.push("matrix --write`; edit a declaration, not this page. The rows are the operations the".into());
    out.push("crate proves things about, the columns are the properties, and one cell is one claim.".into());
    out.push(format!(
        "The tree the declarations were measured on is `{tree}`: the fingerprint of the crate's"
    ));
    out.push("theorem names, test names and cells.".into());
    out.push(String::new());
    out.push("## This page is not coverage".into());
    out.push(String::new());
    let by_shape: Vec<String> = SHAPES
        .iter()
        .map(|sh| format!("{} {sh}", cells.iter().filter(|c| c.shape == *sh).count()))
        .collect();
    let kind_count = |k: &str| {
        cells
            .iter()
            .filter(|c| c.state == "proved" && evidence_kind(c, rules) == k)
            .count()
    };
    out.push(format!(
        "{} cells: **{} proved ({} closed, {} given a trusted rule), {} unwritten, {} undefined ({}), {} refuted**.",
        cells.len(),
        count("proved"),
        kind_count("closed"),
        kind_count("trusted-rule"),
        count("unwritten"),
        count("undefined"),
        by_shape.join(", "),
        count("refuted")
    ));
    out.push(String::new());
    out.push("A `proved` cell says a theorem with that name is in the tree. It does not say a test".into());
    out.push("calls it, and it does not say the theorem is right: every one of them rests on the".into());
    out.push("kernel rules, so a wrong rule makes all of them wrong at once and this page cannot".into());
    out.push("see it.".into());
    out.push(String::new());
    out.push(format!(
        "Read the unwritten column before the proved one. A matrix with {} of its {} cells",
        unwritten.len(),
        cells.len()
    ));
    out.push(format!(
        "empty is a work list, not a certificate. And {} of the crate's theorems are not cells",
        unclaimed.len()
    ));
    out.push("at all: they are in `gates/matrix/unclaimed.tsv` with the reason, listed below.".into());
    out.push(String::new());
    out.push(format!(
        "The tests are the other list. {} tests are in `crates/burhan/tests`, {} of them are not",
        total_tests,
        unbound.len()
    ));
    out.push("evidence for a cell, and each of those carries a reason in".into());
    out.push("`gates/matrix/unbound-tests.tsv`. A test that is neither bound nor accounted for is".into());
    out.push("refused.".into());
    out.push(String::new());
    out.push("## The matrix".into());
    out.push(String::new());
    out.push("`✓` proved, `✗` refuted, `—` unwritten, `·` not a property of that row.".into());
    out.push(String::new());
    out.push(format!("| row | {} |", COLUMNS.join(" | ")));
    out.push(format!("| --- |{}", " --- |".repeat(COLUMNS.len())));
    for row in &rows {
        let mut line = format!("| **{row}** |");
        for col in COLUMNS {
            let state = cells
                .iter()
                .find(|c| c.row == *row && c.column == col)
                .map(|c| c.state.as_str())
                .unwrap_or("undefined");
            line.push_str(&format!(" {} |", mark(state)));
        }
        out.push(line);
    }
    out.push(String::new());
    out.push(format!(
        "## The {} proved cells and the theorem behind each",
        closed_cells.len()
    ));
    out.push(String::new());
    out.push("| cell | theorem | in | what the kernel says | note |".into());
    out.push("| --- | --- | --- | --- | --- |".into());
    for c in &closed_cells {
        let mut thms: Vec<String> = Vec::new();
        let mut files: Vec<String> = Vec::new();
        for piece in c.evidence.split(';') {
            let piece = piece.trim();
            if let Some(rest) = piece.strip_prefix("theorem ") {
                let mut it = rest.split_whitespace();
                if let (Some(n), Some(w)) = (it.next(), it.next()) {
                    thms.push(format!("`{n}`"));
                    files.push(w.to_string());
                }
            }
        }
        let note = if c.note.trim().is_empty() || c.note.trim() == "-" {
            "-".to_string()
        } else {
            c.note.clone()
        };
        let said: Vec<String> = thms
            .iter()
            .zip(&files)
            .map(|(t, _)| {
                let name = t.trim_matches('`');
                match statements.get(name) {
                    Some(s) => format!("`{s}`"),
                    None => "(no report builds it: no statement to read)".to_string(),
                }
            })
            .collect();
        out.push(format!(
            "| `{}` | {} | `{}` | {} | {note} |",
            c.name(),
            thms.join(", "),
            files.join(", "),
            said.join("; ")
        ));
    }
    out.push(String::new());
    out.push(format!(
        "## The {} proved cells that are proved given a trusted rule",
        trusted_cells.len()
    ));
    out.push(String::new());
    out.push("A rule here is not a theorem: the kernel makes it, and nothing derives it. The".into());
    out.push("cell is still a claim about the crate and it still has a test, but it is not as".into());
    out.push("strong as a cell proved from theorems, so it is not counted with them.".into());
    out.push(String::new());
    out.push("| cell | rule, and what the crate says it is | note |".into());
    out.push("| --- | --- | --- |".into());
    for c in &trusted_cells {
        let mut rules_here: Vec<String> = Vec::new();
        for name in evidence_theorems(&c.evidence) {
            let said = match trusted.get(&name) {
                Some(s) => format!("`{s}`"),
                None => "(a kernel rule the kernel's rule list does not name)".to_string(),
            };
            rules_here.push(format!("`{name}`: {said}"));
        }
        let note = if c.note.trim().is_empty() || c.note.trim() == "-" {
            "-".to_string()
        } else {
            c.note.clone()
        };
        out.push(format!(
            "| `{}` | {} | {note} |",
            c.name(),
            rules_here.join("<br>")
        ));
    }
    if !mixed_cells.is_empty() {
        out.push(String::new());
        out.push(format!(
            "## The {} proved cells with a theorem and a trusted rule in one evidence",
            mixed_cells.len()
        ));
        out.push(String::new());
        for c in &mixed_cells {
            out.push(format!("- `{}`: {}", c.name(), c.evidence));
        }
    }
    out.push(String::new());
    out.push(format!(
        "## The {} unwritten cells, by risk",
        unwritten.len()
    ));
    out.push(String::new());
    out.push("The risk column is a judgement, one line of reason each, and it is the only ordering".into());
    out.push("in this file. 1: a number in the program rests on it. 2: it blocks another proof.".into());
    out.push("3: nothing uses it yet.".into());
    if !wording.is_empty() {
        out.push(String::new());
        out.push(format!(
            "### The {} cells whose wording is not yet a proposition",
            wording.len()
        ));
        out.push(String::new());
        out.push("A statement that names a value the relation does not give (`a^b`), or that is".into());
        out.push("false at a case nobody looked at (`c = 0`), or that was never written at all, is".into());
        out.push("work for a proof that has not started. This list is the review that has to happen".into());
        out.push("before the next proof, not after it.".into());
        out.push(String::new());
        for w in wording {
            out.push(format!("- {w}"));
        }
    }
    if !wrong_statements.is_empty() {
        out.push(String::new());
        out.push(format!(
            "### The {} statements that were wrong",
            wrong_statements.len()
        ));
        out.push(String::new());
        for w in wrong_statements {
            out.push(format!("- {w}"));
        }
        out.push(String::new());
        out.push("The wording of a cell is written by intuition about the mathematics, and the proof".into());
        out.push("is the first time anyone reads it carefully. Two statements and three estimates".into());
        out.push("changed after a proof started and not before it.".into());
    }
    if !wrong.is_empty() {
        out.push(String::new());
        out.push(format!(
            "### The {} estimates that were wrong",
            wrong.len()
        ));
        out.push(String::new());
        for w in wrong {
            out.push(format!("- {w}"));
        }
    }
    out.push(String::new());
    out.push("**Every note here is an estimate, not a measurement.** Each one was written by reading".into());
    out.push("the rules that exist, and the proof is the measurement. Three cells said a lemma was".into());
    out.push("missing and the proof found it was not: `le/cancellation` needed no new lemma,".into());
    out.push("`le/distinct` needed no `zero_sum_at`, and `z/total` was not a proof at all. Read a note".into());
    out.push("as \"where to start looking\", never as a size.".into());
    out.push(String::new());
    out.push("| risk | cell | what it would take |".into());
    out.push("| --- | --- | --- |".into());
    let mut sorted: Vec<&Cell> = unwritten.clone();
    sorted.sort_by_key(|c| {
        let risk = c.risk.parse::<u8>().unwrap_or(9);
        let row = rows.iter().position(|r| *r == c.row).unwrap_or(9);
        let col = COLUMNS.iter().position(|x| *x == c.column).unwrap_or(9);
        (risk, row, col)
    });
    for c in &sorted {
        out.push(format!("| {} | `{}` | {} |", c.risk, c.name(), c.note));
    }
    out.push(String::new());
    out.push(format!("## The {} theorems that are not cells", unclaimed.len()));
    out.push(String::new());
    out.push("Every `pub fn` in `crates/burhan/src` that returns a theorem is either a cell above".into());
    out.push("or a row in `gates/matrix/unclaimed.tsv`, and `cargo xtask matrix --check` refuses a".into());
    out.push("theorem that is neither. These are the ones that are not cells, by the reason the file".into());
    out.push("gives:".into());
    out.push(String::new());
    out.push("| reason | count | what it means |".into());
    out.push("| --- | --- | --- |".into());
    for reason in REASONS {
        let n = unclaimed.iter().filter(|(_, r, _)| r == reason).count();
        if n == 0 {
            continue;
        }
        let meaning = match reason {
            "rule" => "a trusted rule or the function behind one: pinned by `tests/trusted_lists.rs`, and a rule is not a property of an operation",
            "structural" => "a rule about the shape of a proof, not about an operation",
            "instance" => "a numeral instance of a theorem that does have a cell",
            "applied" => "a claim about a number the program uses: it belongs in an applied matrix, which does not exist yet",
            _ => "a theorem that should have a cell and does not",
        };
        out.push(format!("| {reason} | {n} | {meaning} |"));
    }
    out.push(String::new());
    for reason in REASONS {
        let list: Vec<String> = unclaimed
            .iter()
            .filter(|(_, r, _)| r == reason)
            .map(|(n, _, _)| format!("`{n}`"))
            .collect();
        if list.is_empty() {
            continue;
        }
        out.push(format!("- **{reason}** ({}): {}", list.len(), list.join(", ")));
    }
    out.push(String::new());
    out.push(format!(
        "## The {} tests that are not evidence for a cell",
        unbound.len()
    ));
    out.push(String::new());
    out.push(format!(
        "A cell's evidence can name a test, and {bound_cells} cells do, over {bound_tests} tests."
    ));
    out.push("The rest of the suite covers".into());
    out.push("rules, the kernel's own machinery, or the certificate about a program constant, and".into());
    out.push("`cargo xtask matrix --check` refuses a test that is neither bound nor listed here:".into());
    out.push(String::new());
    out.push("| reason | count | what it means |".into());
    out.push("| --- | --- | --- |".into());
    for reason in TEST_REASONS {
        let n = unbound.iter().filter(|(_, r)| r == reason).count();
        if n == 0 {
            continue;
        }
        let meaning = match reason {
            "rule" => "the test exercises a trusted rule or pins the trusted base, and a rule is not a cell",
            "structural" => "the test exercises the definition of negation, which is a rule about shape",
            "kernel" => "the test exercises the kernel's own machinery: definitions, chains, the evaluator, the parser",
            "applied" => "the test exercises a certificate about a number the program uses",
            "incidental" => "the test calls a cell's theorem as a step in something else, so binding it would claim it is evidence for a property it is not about",
            _ => "a test that should be evidence for a cell and is not",
        };
        out.push(format!("| {reason} | {n} | {meaning} |"));
    }
    out.push(String::new());
    out.push("## What the four states mean".into());
    out.push(String::new());
    out.push("- **proved** - a theorem with that name is in the tree, at the file named in the data.".into());
    out.push("- **refuted** - the property is false, and a test asserts the counterexample.".into());
    out.push("- **unwritten** - nobody wrote it: no theorem, no test, no counterexample. A claim".into());
    out.push("  that is false and unrecorded is also unwritten, and its note says so.".into());
    out.push("- **not-a-shape** - the property is not a property of that row, and no amount of work".into());
    out.push("  makes it one. `add/distributive-left` is the example: addition does not distribute".into());
    out.push("  over multiplication.".into());
    out.push(String::new());
    out.push("`not-a-shape` is a category error, not a missing proof: the law presupposes something".into());
    out.push("the row does not have. Three shapes cover all of them, and every `undefined` cell carries".into());
    out.push("the shape it is in its note: a law that needs an order where the row has none (`z.rs`".into());
    out.push("has no `<=`), a law that needs an operation where the row is a relation (`DivMod` and".into());
    out.push("`Pow` are relations, so there is no `a/k` or `a^b` to cancel, be injective or be".into());
    out.push("distinct in), and a law that needs a second operation (`*` distributes over `+`, which".into());
    out.push("is `mul`'s row and not `add`'s).".into());
    out.push(String::new());
    out.push("The state that does the most damage is `unwritten` on a property that does not belong".into());
    out.push("to its row: it says a proof is missing, a reader counts it as work, and nobody can ever".into());
    out.push("do it. `add/total` and `mul/total` said exactly that until the matrix was pointed at".into());
    out.push("`907f1d9` - comparability is a property of `<=`, and the note under `add/total` was".into());
    out.push("describing `le/total`. A cell that claims work that cannot exist is worse than an empty".into());
    out.push("one, because it looks like a plan.".into());
    out.push(String::new());
    out.push("## What this page does not say".into());
    out.push(String::new());
    out.push(format!(
        "- It does not say a proved cell is checked. Measured on `{tree}`: {not_called} of the {}",
        names.len()
    ));
    out.push(format!(
        "  theorem names this page lists are called by no test in `crates/burhan/tests/`, and {not_reported} of"
    ));
    out.push("  them are theorems no `report()` rebuilds (a kernel rule is left out of that count:".into());
    out.push("  a rule is not a theorem a report can rebuild). Both counts are read from the tree on".into());
    out.push("  every run,".into());
    out.push("  so they cannot go stale in this file.".into());
    out.push("- It does not say the program uses any of this: no crate depends on `burhan`, and no".into());
    out.push("  non-test code calls it. What connects a proof to a number in the program is a test".into());
    out.push("  that reads the constant, and those live beside the constant.".into());
    out.push("- It does not cover the trusted rules. the kernel's rule list and `tests/trusted_lists.rs`".into());
    out.push("  pin those by name and by count, and a rule is not a cell here.".into());
    out.push("- No cell is `refuted` today. That is not because every property holds:".into());
    out.push("  `le/commutative` is false and is marked unwritten, because a refuted cell needs a".into());
    out.push("  test that asserts the counterexample and no such test exists.".into());
    out.push(String::new());
    out.push("## Regenerating".into());
    out.push(String::new());
    out.push("`cargo xtask matrix --write` writes this page from the `cell!` declarations in the".into());
    out.push("crate and the two lists beside them, and `cargo xtask matrix --check` refuses a".into());
    out.push("declaration it cannot read, a cell declared twice, a place in the grid nobody".into());
    out.push("declared, a page that does not carry a declaration, a cell whose theorem or test is".into());
    out.push("gone, a theorem that is neither a cell nor a reason, a reason whose theorem is now a".into());
    out.push("cell, and a count below the floor. A theorem that moved to another line is a".into());
    out.push("failure too: the cited number is a claim about the tree, and `--renumber` writes the".into());
    out.push("number the tree has.".into());
    out.push(String::new());
    out.join("\n")
}

/// The `row_bound!` blocks in one file.
fn bounds_in_text(rel: &str, text: &str) -> Result<Vec<RowBound>, String> {
    let mut out = Vec::new();
    for (line, body) in invocations_of(text, "row_bound!").map_err(|e| format!("{rel}: {e}"))? {
        let at = |m: String| format!("{rel}:{line}: {m}");
        let mut got: BTreeMap<String, String> = BTreeMap::new();
        for line in body.lines() {
            let line = line.trim().trim_end_matches(',').trim();
            if line.is_empty() {
                continue;
            }
            let Some((k, v)) = line.split_once(':') else {
                return Err(at(format!("`{line}` is not `field: \"value\"`")));
            };
            let v = v.trim();
            let Some(v) = v.strip_prefix('"').and_then(|r| r.strip_suffix('"')) else {
                return Err(at(format!("`{}` is not a quoted string", k.trim())));
            };
            if got.insert(k.trim().to_string(), v.to_string()).is_some() {
                return Err(at(format!("`{}` is written twice", k.trim())));
            }
        }
        for key in got.keys() {
            if !matches!(key.as_str(), "row" | "bound" | "why") {
                return Err(at(format!(
                    "`{key}` is not a field of a row's bound; the three are row, bound, why"
                )));
            }
        }
        let row = match got.get("row") {
            Some(r) => r.clone(),
            None => return Err(at("a row's bound has no `row`".to_string())),
        };
        let bound = match got.get("bound") {
            Some(b) => b.clone(),
            None => return Err(at(format!("`{row}` has no `bound`; the three are {}", BOUNDS.join(", ")))),
        };
        let why = match got.get("why") {
            Some(w) => w.clone(),
            None => return Err(at(format!("`{row}` says nothing beside its bound"))),
        };
        if !BOUNDS.contains(&bound.as_str()) {
            return Err(at(format!(
                "`{bound}` is not a bound; the three are {}",
                BOUNDS.join(", ")
            )));
        }
        if why.trim().is_empty() || why.trim() == "-" {
            return Err(at(format!(
                "`{row}`'s bound is `{bound}` and says nothing why: the lemma that proves it, or the reason there is none"
            )));
        }
        out.push(RowBound { row, bound, why, at: format!("{rel}:{line}") });
    }
    Ok(out)
}

/// Every row's bound, read out of the crate.
fn scan_bounds(root: &Path) -> Result<Vec<RowBound>, String> {
    let mut files = Vec::new();
    rs_files(&root.join(CELL_TREE), &mut files)?;
    files.sort();
    let mut out = Vec::new();
    for path in &files {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        out.extend(bounds_in_text(&rel, &text)?);
    }
    let row_of = |name: &str| ROWS.iter().position(|r| *r == name).unwrap_or(ROWS.len());
    out.sort_by_key(|b| row_of(&b.row));
    Ok(out)
}

/// The rules the bound column needs the whole set for: one row, one answer, and
/// no row without one.
///
/// A row with no declaration is a row whose bound nobody asked about, which is
/// the state the column exists to end: the eleven defects of 12 December were all
/// a value reaching a use before its bound was checked, and a matrix that does
/// not ask the question cannot see them.
fn bound_failures(bounds: &[RowBound]) -> Vec<String> {
    let mut out = Vec::new();
    for row in ROWS {
        let n = bounds.iter().filter(|b| b.row == *row).count();
        if n == 0 {
            out.push(format!(
                "{row}: no `row_bound!` declaration, and every row says whether its operation has a bound the tree proves, has none, or produces no value for one"
            ));
        } else if n > 1 {
            out.push(format!("{row}: {n} bound declarations, and a row has one"));
        }
    }
    for b in bounds {
        if !ROWS.contains(&b.row.as_str()) {
            out.push(format!(
                "{}: `{}` is not a row, and the bound column is the rows'",
                b.at, b.row
            ));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const PRIVATE_HELPER: &str =
        "fn statement(x: &Affine, y: &Affine, names: &[String]) -> Result<Thm, Error> {\n    let mut acc = None;\n    acc\n}\n";

    #[test]
    fn the_tree_is_read_for_a_private_function_too() {
        let (public, text) = fn_body(PRIVATE_HELPER, "statement").expect("a private function has a body");
        assert!(!public);
        assert_eq!(takes_arguments(&text), Some(true));
    }

    #[test]
    fn a_private_function_that_takes_arguments_can_be_recorded() {
        assert_eq!(helper_problem(PRIVATE_HELPER, "statement"), None);
    }

    #[test]
    fn a_function_that_takes_no_arguments_cannot_be_recorded_as_a_helper() {
        let src = "fn compose_is_associative() -> Result<Thm, Error> {\n    let t = refl(&e)?;\n    Ok(t)\n}\n";
        let why = helper_problem(src, "compose_is_associative")
            .expect("a function that takes no arguments is not a helper");
        assert!(why.contains("takes no arguments"), "{why}");
    }

    #[test]
    fn a_theorem_whose_return_type_names_its_path_is_a_theorem() {
        let src = "pub fn pencil_determinant(mu: &Int, nu: &Int) -> Result<crate::kernel::Thm, crate::kernel::Error> {\n    Ok(t)\n}\n";
        assert_eq!(theorems_in(src), vec!["pencil_determinant".to_string()]);
    }

    #[test]
    fn a_theorem_whose_return_type_is_the_bare_name_is_still_a_theorem() {
        let src = "pub fn le_antisym(a: &Expr) -> Result<Thm, Error> {\n    Ok(t)\n}\n";
        assert_eq!(theorems_in(src), vec!["le_antisym".to_string()]);
    }

    #[test]
    fn a_public_function_is_a_helper_row_the_tree_already_prints() {
        let src = "pub fn identity() -> Affine {\n    Affine { m00: one() }\n}\n";
        assert_eq!(helper_problem(src, "identity"), None);
    }

    #[test]
    fn a_private_function_that_gives_back_a_theorem_is_recorded_by_the_printer() {
        let src = "fn merge(xs: &[Expr], ys: &[Expr]) -> Result<Thm, Error> {\n    let t = refl(&xs[0])?;\n    Ok(t)\n}\n";
        assert_eq!(recordable_fns_in(src), vec!["merge".to_string()]);
    }

    #[test]
    fn a_private_function_that_takes_nothing_is_not_recorded_by_the_printer() {
        let src = "fn add_comm_all() -> Result<Thm, Error> {\n    let t = refl(&e)?;\n    Ok(t)\n}\n";
        assert!(recordable_fns_in(src).is_empty());
    }

    fn pairs(items: &[(&str, &str)]) -> Vec<(String, String)> {
        items.iter().map(|(n, f)| (n.to_string(), f.to_string())).collect()
    }

    #[test]
    fn two_theorems_with_one_name_in_two_files_each_carry_their_own_reason() {
        let theorems = pairs(&[("le_trans", "parity.rs"), ("le_trans", "order.rs")]);
        let unclaimed: Vec<(String, String, String)> = vec![
            ("le_trans".into(), "structural".into(), "parity.rs".into()),
            ("le_trans".into(), "structural".into(), "order.rs".into()),
        ];
        let claimed = BTreeSet::new();
        assert!(theorem_reason_failures(&theorems, &unclaimed, &claimed).is_empty());
    }

    #[test]
    fn a_reason_that_is_dropped_fails_the_file_that_lost_it() {
        let theorems = pairs(&[("le_trans", "parity.rs"), ("le_trans", "order.rs")]);
        let unclaimed: Vec<(String, String, String)> =
            vec![("le_trans".into(), "structural".into(), "parity.rs".into())];
        let claimed = BTreeSet::new();
        let failures = theorem_reason_failures(&theorems, &unclaimed, &claimed);
        assert_eq!(failures.len(), 1, "{failures:?}");
        assert!(failures[0].contains("order.rs"), "{failures:?}");
    }

    #[test]
    fn a_cell_that_names_one_file_does_not_answer_for_the_other() {
        let theorems = pairs(&[("le_trans", "parity.rs"), ("le_trans", "order.rs")]);
        let unclaimed: Vec<(String, String, String)> = vec![];
        let claimed: BTreeSet<(String, String)> =
            pairs(&[("le_trans", "parity.rs")]).into_iter().collect();
        let failures = theorem_reason_failures(&theorems, &unclaimed, &claimed);
        assert_eq!(failures.len(), 1, "{failures:?}");
        assert!(failures[0].contains("order.rs"), "{failures:?}");
    }

    #[test]
    fn a_private_function_that_gives_back_no_theorem_is_not_recorded() {
        let src = "fn numeral(e: &Expr) -> Option<u128> {\n    None\n}\n";
        assert!(recordable_fns_in(src).is_empty());
    }
}
