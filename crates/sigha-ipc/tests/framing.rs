//! The line limit is `MAX_LINE` bytes, read at the boundary.

use std::io::Cursor;

use sigha_ipc::framing::{read_message, Fault, MAX_LINE};

/// A JSON object of exactly `n` bytes, newline-terminated.
fn line_of(n: usize) -> Vec<u8> {
    let mut s = String::with_capacity(n);
    s.push_str("{\"k\":\"");
    while s.len() < n - 2 {
        s.push('a');
    }
    s.push_str("\"}");
    assert_eq!(s.len(), n);
    s.push('\n');
    s.into_bytes()
}

/// `src/framing.rs::read_message`, `if line.len() + take > MAX_LINE {`
#[test]
fn a_line_of_the_limit_is_read_and_one_byte_more_is_refused() {
    let mut at_limit = Cursor::new(line_of(MAX_LINE));
    let got = read_message(&mut at_limit).expect("a line of exactly MAX_LINE bytes is read");
    assert!(got.is_some(), "the message at the limit is there");
    let mut over = Cursor::new(line_of(MAX_LINE + 1));
    match read_message(&mut over) {
        Err(Fault::TooLong { limit, seen }) => {
            assert_eq!(limit, MAX_LINE, "the limit the fault names is the constant");
            assert_eq!(seen, MAX_LINE + 1, "one byte past the limit is what was read");
        }
        other => panic!("one byte past the limit is refused, and it was: {other:?}"),
    }
    println!("line = {MAX_LINE} bytes read, one more refused");
}
