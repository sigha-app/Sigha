//! Every tactic the surface knows, with the line that documents it.
//!
//! `burhan-calc --tactics` prints this table, and its point is that the words a
//! script may write are read out of `enum Tactic` rather than remembered. A
//! reader who guesses `elim` where the surface says `obtain` is guessing about a
//! list that exists: the word was there and documented, and nothing said so.
//!
//! The list is `include_str!` of the file the enum lives in, so a variant added
//! tomorrow appears here without being written down a second time, and
//! `tests/tactic_doc.rs` fails on a variant that carries no doc line - a variant
//! nobody documented is a word a reader cannot find.

/// `source.rs` at compile time. The enum is its own documentation, and a copy of
/// it here would be a second list that drifts from the first.
const SOURCE: &str = include_str!("source.rs");

/// The body of `pub enum Tactic`, the braces excluded.
///
/// Returns an empty slice when the declaration is not found, which the caller
/// turns into a failure rather than into an empty list: a parser that found
/// nothing has measured nothing, and an empty table reads exactly like a surface
/// with no tactics in it.
fn enum_body(text: &str) -> &str {
    let Some(at) = text.find("pub enum Tactic") else {
        return "";
    };
    let Some(open) = text[at..].find('{').map(|i| at + i) else {
        return "";
    };
    let mut depth = 0i32;
    for (i, c) in text[open..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return &text[open + 1..open + i];
                }
            }
            _ => {}
        }
    }
    ""
}

/// Every variant of `Tactic`, in declaration order, with the first line of the
/// doc comment that introduces it.
///
/// The first line is the one that carries the syntax - `obtain <fresh> first`,
/// `induction on <name>` - and the lines under it are the argument for the word,
/// which a reader who wants it can find in the enum.
pub fn table() -> Vec<(String, String)> {
    let body = enum_body(SOURCE);
    let mut out: Vec<(String, String)> = Vec::new();
    let mut doc: Vec<&str> = Vec::new();
    let mut decl = String::new();
    let mut depth = 0i32;
    for line in body.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("///") {
            doc.push(rest.trim());
            continue;
        }
        if trimmed.is_empty() {
            continue;
        }
        decl.push_str(trimmed);
        for c in trimmed.chars() {
            match c {
                '(' | '[' | '<' => depth += 1,
                ')' | ']' | '>' => depth -= 1,
                _ => {}
            }
        }
        if depth > 0 || !decl.ends_with(',') {
            decl.push(' ');
            continue;
        }
        let name: String = decl
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        // Only the line that is kept is built as a `String`: the rest of the block's
        // doc lines are read and dropped, so they are borrowed from the source.
        let first = doc
            .iter()
            .find(|l| !l.is_empty())
            .copied()
            .unwrap_or_default()
            .to_string();
        if !name.is_empty() {
            out.push((name, first));
        }
        decl.clear();
        doc.clear();
        depth = 0;
    }
    out
}
