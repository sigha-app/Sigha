//! The tokenizer with no loss: every byte is a token, and its id is its own value.
//!
//! The table is `0..=255`. A text is its UTF-8 bytes, one id each, so:
//!
//! - `unknown_bytes` is zero for every text there is, because there is no byte the table
//!   does not have,
//! - `decode(encode(x)) == x` for every text, because the bytes that come back are the
//!   bytes that went in and they were already a text,
//! - `decode` answers `None` only for a stream that is not a text at all: an id is a
//!   `u8`, so no id is out of range, and the one stream this refuses is bytes that do not
//!   form UTF-8, which is a stream no `encode` produced.
//!
//! # What it costs
//!
//! A byte-level table spends an id per byte, and a byte is not a letter. Arabic is two
//! bytes a letter, so `مرحبا بالعالم` is thirteen letters and twenty-five ids; an emoji is
//! four ids. That is the price of losing nothing, and it is paid in sequence length, which
//! is the thing this model's fixed width is shortest on.
//!
//! The other side of the same trade is a table of sixty-four chosen bytes, one per
//! English letter, digit and space, and everything else lost. It was measured on the same
//! texts and lost fifty-three of ninety-two bytes, so this is the table that is here.

/// The id of a byte: the byte itself, because the table is every byte there is.
pub const fn token(byte: u8) -> u8 {
    byte
}

/// The byte an id names: the id itself.
///
/// `Some` for every id, since the table is the whole `u8` range. The `Option` is kept
/// because a table that can name nothing is the other table, and a caller written against
/// that one reads here without a change.
pub const fn byte(id: u8) -> Option<u8> {
    Some(id)
}

/// A text as ids: its UTF-8 bytes, one id each.
pub fn encode(text: &str) -> Vec<u8> {
    text.bytes().collect()
}

/// The text an id stream spells, or `None` when the stream is not UTF-8.
///
/// A stream that no text produced is not a text, and joining its bytes would be an answer
/// nobody could see was wrong.
pub fn decode(ids: &[u8]) -> Option<String> {
    // The bytes are read where they are and copied once, into the `String`: taking the
    // `Vec` that `String::from_utf8` wants would copy the stream first and then copy it
    // again into the answer.
    std::str::from_utf8(ids).ok().map(str::to_owned)
}

/// How many bytes of `text` the table does not have: always zero, and the zero is the
/// point of this table.
pub fn unknown_bytes(_text: &str) -> usize {
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The texts the two tables are measured on: English, Arabic, mixed, an emoji, and
    /// nothing.
    const TEXTS: [&str; 6] = [
        "",
        "hi",
        "hello يا أحمد, 42",
        "The model reads 64 tokens: مرحبا!",
        "مرحبا بالعالم",
        "🙂",
    ];

    #[test]
    fn every_text_round_trips() {
        for text in TEXTS {
            let ids = encode(text);
            assert_eq!(decode(&ids).as_deref(), Some(text), "{text:?} round trips");
            assert_eq!(ids.len(), text.len(), "{text:?}: one id per byte");
        }
    }

    #[test]
    fn nothing_is_unknown() {
        for text in TEXTS {
            assert_eq!(unknown_bytes(text), 0, "{text:?} loses nothing");
            assert!(encode(text).iter().all(|&id| byte(id).is_some()), "{text:?}: every id names a byte");
        }
    }

    #[test]
    fn every_byte_is_its_own_id() {
        for value in u8::MIN..=u8::MAX {
            assert_eq!(token(value), value, "the id of {value} is {value}");
            assert_eq!(byte(value), Some(value), "the id {value} names {value}");
        }
    }

    #[test]
    fn an_id_is_never_out_of_range() {
        assert_eq!(decode(&[u8::MIN]), Some(String::from("\0")), "a zero byte is a text");
        assert_eq!(decode(&[u8::MAX]), None, "a lone 0xff is not UTF-8");
        assert_eq!(decode(&[0x80]), None, "a lone continuation byte is not UTF-8");
        assert_eq!(decode(&[0xc3]), None, "a truncated pair is not UTF-8");
        assert_eq!(decode(&[]), Some(String::new()), "no ids, no text");
    }

    #[test]
    fn an_emoji_is_four_ids_and_comes_back() {
        let ids = encode("🙂");
        assert_eq!(ids.len(), 4, "an emoji is four bytes");
        assert_eq!(decode(&ids).as_deref(), Some("🙂"));
    }

    #[test]
    fn arabic_is_two_ids_a_letter_and_comes_back() {
        let ids = encode("مرحبا");
        assert_eq!(ids.len(), 10, "five letters of two bytes each");
        assert_eq!(decode(&ids).as_deref(), Some("مرحبا"));
        assert_eq!(unknown_bytes("مرحبا"), 0, "and none of it is lost");
    }

    #[test]
    fn a_mixed_line_costs_its_bytes() {
        // The same line the sixty-four table loses thirteen bytes of: here it costs
        // twenty-three ids and loses nothing.
        let text = "hello يا أحمد, 42";
        assert_eq!(encode(text).len(), 23);
        assert_eq!(unknown_bytes(text), 0);
        assert_eq!(decode(&encode(text)).as_deref(), Some(text));
    }
}
