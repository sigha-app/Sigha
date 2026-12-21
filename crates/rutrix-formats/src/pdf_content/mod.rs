//! The byte-level pieces a PDF content stream is read by, in one place.
//!
//! Two readers walk a content stream: this crate's `pdf_text`, which extracts
//! the text, and the application's `pdf_text`, which draws the page. Each had
//! its own copy of every scanner under the token stream, so a fix to how a
//! string's escapes are read had to be made twice and could disagree between
//! the two.
//!
//! What is here is the scanning and nothing above it: the bytes of a literal
//! string, the bytes of a hexadecimal one, and the digit a name's `#XX` escape
//! is read by. The token stream each reader builds on top of it is still its
//! own, because the two token streams are not the same stream yet - that is the
//! next slice, and it is where the two readers' disagreements are settled.

pub mod lex;
pub mod strings;
