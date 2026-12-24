//! The token stream of a content stream, read once for both readers.
//!
//! A content stream is a sequence of operands and operators, and both readers
//! had a scanner for it. The two scanners disagreed in six ways, and each
//! disagreement is decided here, once, with the reason:
//!
//! - **A number is what the format says a number is.** `1e5` is not a number in
//!   PDF: an integer or a real, no exponent. The scanner reads a number's
//!   characters (`+ - . 0-9`) and stops at anything else, so `1e5` is the number
//!   1 followed by the operator `e5` and never a silent 100000.
//! - **A name's `#XX` escape is decoded.** `/F#31` and `/F1` name the same font,
//!   and the format says so.
//! - **A hexadecimal string is its own token.** `<41>` is the byte `A` and a
//!   reader that has to tell a string's bytes from a name's has to know which
//!   one it holds.
//! - **An array carries every token inside it.** A `[` opens a list of operands
//!   and operators of its own; a scanner that keeps the numbers and drops the
//!   names answers a different question from the one the file asked.
//! - **An inline image's bytes are skipped, not tokenized.** `BI ... ID <bytes>
//!   EI` carries binary data between `ID` and `EI`; reading it as operators is
//!   reading noise, and a `Do` or a `q` inside a photograph is not an
//!   instruction.
//! - **Nesting has a limit.** An array inside an array inside an array is
//!   bounded by `MAX_DEPTH`, and a file past it is refused rather than followed.

use crate::Error;
use crate::pdf::MAX_DEPTH;

use super::strings;

/// One operand or operator of a content stream.
#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Num(f64),
    Str(Vec<u8>),
    Hex(Vec<u8>),
    Name(String),
    Op(String),
    Arr(Vec<Tok>),
}

/// Reads a content stream into tokens.
///
/// no-claim: the six rules above are decisions about the format, and what
/// stands behind them is the corpus digest through both readers, not a theorem.
/// A claim arrives with the theorem that would state them.
pub fn lex(bytes: &[u8]) -> Result<Vec<Tok>, Error> {
    lex_at(bytes, 0)
}

fn lex_at(bytes: &[u8], depth: usize) -> Result<Vec<Tok>, Error> {
    if depth > MAX_DEPTH {
        return Err(Error::Limit { what: "content-stream array nesting", limit: MAX_DEPTH as u64 });
    }
    let mut out: Vec<Tok> = Vec::new();
    let mut i = 0;
    while let Some(&b) = bytes.get(i) {
        match b {
            b' ' | b'\t' | b'\r' | b'\n' | b'\x0c' | b'\0' => i += 1,
            b'%' => {
                while bytes.get(i).is_some_and(|c| *c != b'\n' && *c != b'\r') {
                    i += 1;
                }
            }
            b'(' => {
                let (s, next) = strings::literal(bytes, i);
                out.push(Tok::Str(s));
                i = next;
            }
            b'<' if bytes.get(i + 1) == Some(&b'<') => {
                i += 2;
                let mut nested = 1;
                while nested > 0 {
                    match bytes.get(i) {
                        None => break,
                        Some(b'<') if bytes.get(i + 1) == Some(&b'<') => {
                            nested += 1;
                            i += 2;
                        }
                        Some(b'>') if bytes.get(i + 1) == Some(&b'>') => {
                            nested -= 1;
                            i += 2;
                        }
                        Some(_) => i += 1,
                    }
                }
            }
            b'<' => {
                let (hex, next) = strings::hex(bytes, i);
                out.push(Tok::Hex(hex));
                i = next;
            }
            b'[' => {
                let (items, next) = array(bytes, i, depth)?;
                out.push(Tok::Arr(items));
                i = next;
            }
            b']' | b'>' | b'{' | b'}' => i += 1,
            b'/' => {
                let start = i + 1;
                let mut j = start;
                while bytes.get(j).is_some_and(|c| !is_delim(*c)) {
                    j += 1;
                }
                out.push(Tok::Name(unescape_name(bytes.get(start..j).unwrap_or(&[]))));
                i = j;
            }
            _ if b == b'+' || b == b'-' || b == b'.' || b.is_ascii_digit() => {
                let start = i;
                let mut j = i;
                while bytes.get(j).is_some_and(|c| c.is_ascii_digit() || matches!(c, b'+' | b'-' | b'.')) {
                    j += 1;
                }
                let text = String::from_utf8_lossy(bytes.get(start..j).unwrap_or(&[])).into_owned();
                match text.parse::<f64>() {
                    Ok(v) => out.push(Tok::Num(v)),
                    Err(_) => out.push(Tok::Op(text)),
                }
                i = j;
            }
            _ => {
                let start = i;
                let mut j = i;
                while bytes.get(j).is_some_and(|c| !is_delim(*c)) {
                    j += 1;
                }
                let word = String::from_utf8_lossy(bytes.get(start..j).unwrap_or(&[])).into_owned();
                i = j.max(i + 1);
                if word == "BI" {
                    i = skip_inline_image(bytes, i);
                } else {
                    out.push(Tok::Op(word));
                }
            }
        }
    }
    Ok(out)
}

/// The tokens between `[` and its matching `]`, read by the same scanner, so an
/// array holds the operands and the operators the file wrote and not a subset.
fn array(bytes: &[u8], start: usize, depth: usize) -> Result<(Vec<Tok>, usize), Error> {
    let mut i = start + 1;
    let mut nested = 0usize;
    let mut end = bytes.len();
    while let Some(&b) = bytes.get(i) {
        match b {
            b']' if nested == 0 => {
                end = i;
                break;
            }
            b']' => nested -= 1,
            b'[' => nested += 1,
            b'(' => {
                let (_, next) = strings::literal(bytes, i);
                i = next;
                continue;
            }
            b'<' if bytes.get(i + 1) == Some(&b'<') => {
                let mut j = i + 2;
                let mut d = 1;
                while d > 0 {
                    match bytes.get(j) {
                        None => break,
                        Some(b'<') if bytes.get(j + 1) == Some(&b'<') => {
                            d += 1;
                            j += 2;
                        }
                        Some(b'>') if bytes.get(j + 1) == Some(&b'>') => {
                            d -= 1;
                            j += 2;
                        }
                        Some(_) => j += 1,
                    }
                }
                i = j;
                continue;
            }
            b'<' => {
                let (_, next) = strings::hex(bytes, i);
                i = next;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let inner = bytes.get(start + 1..end).unwrap_or(&[]);
    let toks = lex_at(inner, depth + 1)?;
    Ok((toks, (end + 1).min(bytes.len())))
}

/// The bytes of an inline image are not operators: from `ID` to the `EI` that
/// closes it, the scanner steps over them.
fn skip_inline_image(bytes: &[u8], mut i: usize) -> usize {
    while let Some(&c) = bytes.get(i) {
        if c == b'I'
            && bytes.get(i + 1) == Some(&b'D')
            && (i == 0 || bytes.get(i - 1).is_some_and(|p| is_delim(*p)))
        {
            i += 2;
            break;
        }
        i += 1;
    }
    while let Some(&c) = bytes.get(i) {
        if c == b'E'
            && bytes.get(i + 1) == Some(&b'I')
            && (i == 0 || bytes.get(i - 1).is_some_and(|p| is_delim(*p)))
            && bytes.get(i + 2).is_none_or(|p| is_delim(*p))
        {
            return i + 2;
        }
        i += 1;
    }
    bytes.len()
}

fn unescape_name(raw: &[u8]) -> String {
    let mut out: Vec<u8> = Vec::with_capacity(raw.len());
    let mut i = 0;
    while let Some(&b) = raw.get(i) {
        if b == b'#'
            && let Some(hi) = raw.get(i + 1).and_then(|c| strings::hex_digit(*c))
            && let Some(lo) = raw.get(i + 2).and_then(|c| strings::hex_digit(*c))
        {
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(b);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// no-claim: it is the format's delimiter set, a constant, and it decides
/// nothing about a file.
pub fn is_delim(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b'\x0c' | b'\0' | b'(' | b')' | b'<' | b'>' | b'[' | b']' | b'{' | b'}' | b'/' | b'%')
}

#[cfg(test)]
mod tests {
    use super::{Tok, lex};

    #[test]
    fn a_number_is_what_the_format_says_a_number_is() {
        assert_eq!(
            lex(b"1e5 Tj").unwrap_or_default(),
            vec![Tok::Num(1.0), Tok::Op("e5".to_string()), Tok::Op("Tj".to_string())],
            "PDF has no exponent, so `1e5` is the number 1 and the operator `e5`, not 100000"
        );
    }

    #[test]
    fn a_name_escape_is_decoded() {
        assert_eq!(
            lex(b"/F#31 12 Tf").unwrap_or_default(),
            vec![Tok::Name("F1".to_string()), Tok::Num(12.0), Tok::Op("Tf".to_string())],
            "`/F#31` and `/F1` name the same font, and the format says so"
        );
    }

    #[test]
    fn a_hex_string_is_its_own_token() {
        assert_eq!(
            lex(b"<41> Tj").unwrap_or_default(),
            vec![Tok::Hex(vec![0x41]), Tok::Op("Tj".to_string())],
            "a hexadecimal string is not a literal one and a reader has to tell them apart"
        );
    }

    #[test]
    fn an_array_keeps_every_token_inside_it() {
        assert_eq!(
            lex(b"[(a) /Name 1] TJ").unwrap_or_default(),
            vec![
                Tok::Arr(vec![Tok::Str(b"a".to_vec()), Tok::Name("Name".to_string()), Tok::Num(1.0)]),
                Tok::Op("TJ".to_string())
            ],
            "an array holds the operands and operators the file wrote, not the numbers only"
        );
    }

    #[test]
    fn an_inline_image_is_skipped() {
        assert_eq!(
            lex(b"q BI /W 4 ID \x00q Do\x01 EI Q").unwrap_or_default(),
            vec![Tok::Op("q".to_string()), Tok::Op("Q".to_string())],
            "the bytes between ID and EI are a picture, and a `q` or a `Do` inside one is not an instruction"
        );
    }

    #[test]
    fn nesting_past_the_limit_is_refused() {
        let at = crate::pdf::MAX_DEPTH;
        let mut ok = vec![b'['; at];
        ok.extend(std::iter::repeat_n(b']', at));
        assert!(lex(&ok).is_ok(), "an array {at} deep is read: the ceiling is a ceiling and not a wall in the middle");
        let mut past = vec![b'['; at + 2];
        past.extend(std::iter::repeat_n(b']', at + 2));
        assert!(lex(&past).is_err(), "an array past MAX_DEPTH is refused rather than followed");
    }
}
