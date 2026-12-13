//! Two readers the checks share: a mask that blanks comments and strings, and
//! the fingerprint every pin in this tree is written with.
//!
//! They live here rather than beside one check because a check that calls a
//! function in another check's module is read by `checks-wired` as a check that
//! runs it. `cargo xtask catalogue` uses both, and it runs neither `graph` nor
//! `matrix`: it only wants the same answer they get.
//!
//! One implementation each. Two implementations of the same sum would
//! eventually disagree, and a gate that compares a value with a value computed
//! differently is a gate that says green about nothing.

/// A `mod`/`use` reader that keeps the line count stable and the braces honest,
/// by blanking comments and string literals. Same rule as the rest of xtask: no
/// Rust parser, and no claim to be one.
/// Blank `c` with one space per byte it occupies, so the mask is the same length
/// as the text it came from and an offset in the mask is an offset in the source.
///
/// `push(' ')` is one byte. A comment or a string holding `ω`, `²` or `≤` is
/// three bytes, so blanking it with one space shortened the mask, and every
/// offset after it in that file pointed at the wrong byte. `eisenstein.rs` is
/// written in those characters, and its `derived()` list parsed as one entry of
/// seventeen because of it.
fn blank(out: &mut String, c: char) {
    for _ in 0..c.len_utf8() {
        out.push(' ');
    }
}

pub(crate) fn mask(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    #[derive(PartialEq)]
    enum S {
        Code,
        Line,
        Block,
        Str,
    }
    let mut state = S::Code;
    while let Some(c) = chars.next() {
        match state {
            S::Code => {
                if c == '/' && chars.peek() == Some(&'/') {
                    state = S::Line;
                    out.push(' ');
                } else if c == '/' && chars.peek() == Some(&'*') {
                    state = S::Block;
                    out.push(' ');
                } else if c == '"' {
                    state = S::Str;
                    out.push(' ');
                } else {
                    out.push(c);
                }
            }
            S::Line => {
                if c == '\n' {
                    state = S::Code;
                    out.push('\n');
                } else {
                    blank(&mut out, c);
                }
            }
            S::Block => {
                if c == '*' && chars.peek() == Some(&'/') {
                    chars.next();
                    state = S::Code;
                    out.push_str("  ");
                } else if c == '\n' {
                    out.push('\n');
                } else {
                    blank(&mut out, c);
                }
            }
            S::Str => {
                if c == '\\' {
                    out.push(' ');
                    if let Some(escaped) = chars.next() {
                        blank(&mut out, escaped);
                    }
                } else if c == '"' {
                    state = S::Code;
                    out.push(' ');
                } else if c == '\n' {
                    state = S::Code;
                    out.push('\n');
                } else {
                    blank(&mut out, c);
                }
            }
        }
    }
    out
}

/// The fingerprint of a function's text: FNV-1a over its bytes, sixteen
/// lowercase hex digits.
///
/// One function computes every fingerprint in the tree, and the gate and the
/// command that prints them both call it. Two implementations of the same sum
/// would eventually disagree, and a gate that compares a value with a value
/// computed differently is a gate that says green about nothing.
pub(crate) fn digest_of(text: &str) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        h ^= *byte as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{h:016x}")
}
