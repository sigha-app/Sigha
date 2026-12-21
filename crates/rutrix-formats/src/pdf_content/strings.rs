//! The two string scanners of a content stream, and the digit a name's escape
//! is read by.
//!
//! A PDF content stream carries strings two ways: a literal string, `(...)`,
//! with backslash escapes and balanced parentheses inside it, and a hexadecimal
//! string, `<...>`, whose digits are a byte per pair. Both readers had a copy of
//! each, and the copies were the same algorithm written twice.

/// Reads a literal string, `start` on its opening `(`, and returns the bytes it
/// carries and the offset past its closing `)`.
///
/// The escapes are the format's: `\n \r \t \b \f \( \) \\`, a backslash before
/// a line end joins the line, one to three octal digits make a byte, and a
/// backslash before anything else is that character. A `(` inside opens a
/// nesting level and a `)` closes one, so a string can carry unbalanced
/// parentheses as long as they are balanced together. A string that never
/// closes ends at the end of the input.
///
/// no-claim: it is the scanner both readers already ran, line for line, and
/// this change moves it rather than deciding anything about it. What would have
/// to be known first is whether the two copies agreed - that is the corpus
/// digest over both paths, not a proof about the format.
pub fn literal(bytes: &[u8], start: usize) -> (Vec<u8>, usize) {
    let mut out = Vec::new();
    let mut i = start + 1;
    let mut depth = 1;
    while let Some(&b) = bytes.get(i) {
        match b {
            b'\\' => {
                i += 1;
                let Some(&escaped) = bytes.get(i) else { break };
                match escaped {
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    b'b' => out.push(8),
                    b'f' => out.push(12),
                    b'(' => out.push(b'('),
                    b')' => out.push(b')'),
                    b'\\' => out.push(b'\\'),
                    b'\n' | b'\r' => {}
                    d if d.is_ascii_digit() => {
                        let mut value: u32 = 0;
                        let mut count = 0;
                        while count < 3 {
                            let Some(&digit) = bytes.get(i) else { break };
                            if !digit.is_ascii_digit() {
                                break;
                            }
                            value = value * 8 + u32::from(digit - b'0');
                            i += 1;
                            count += 1;
                        }
                        out.push((value & 0xFF) as u8);
                        continue;
                    }
                    other => out.push(other),
                }
                i += 1;
            }
            b'(' => {
                depth += 1;
                out.push(b'(');
                i += 1;
            }
            b')' => {
                depth -= 1;
                i += 1;
                if depth == 0 {
                    break;
                }
                out.push(b')');
            }
            other => {
                out.push(other);
                i += 1;
            }
        }
    }
    (out, i)
}

/// Reads a hexadecimal string, `start` on its opening `<`, and returns the bytes
/// its digits carry and the offset past its closing `>`.
///
/// Every hexadecimal digit counts and anything else between the brackets is
/// skipped, which is how a producer writes whitespace inside one. An odd number
/// of digits is padded on the right with a zero, the format's rule, so `<41 4>`
/// is the two bytes `A` and `@`. A string that never closes ends at the end of
/// the input.
///
/// no-claim: it is the scanner both readers already ran, line for line, and
/// this change moves it rather than deciding anything about it. What would have
/// to be known first is whether the two copies agreed - that is the corpus
/// digest over both paths, not a proof about the format.
pub fn hex(bytes: &[u8], start: usize) -> (Vec<u8>, usize) {
    let mut digits: Vec<u8> = Vec::new();
    let mut i = start + 1;
    while let Some(&c) = bytes.get(i) {
        if c == b'>' {
            i += 1;
            break;
        }
        if let Some(v) = hex_digit(c) {
            digits.push(v);
        }
        i += 1;
    }
    let mut out = Vec::with_capacity(digits.len() / 2);
    for pair in digits.chunks(2) {
        out.push(match pair {
            [a, b] => (a << 4) | b,
            [a] => a << 4,
            _ => 0,
        });
    }
    (out, i)
}

/// The value of one hexadecimal digit, or `None` for a byte that is not one.
///
/// no-claim: it is a lookup over ASCII that decides nothing; the caller decides
/// what a non-digit means, and that is where the format's rule lives.
pub(crate) fn hex_digit(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
