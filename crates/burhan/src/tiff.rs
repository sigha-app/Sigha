//! The arithmetic a TIFF strip is sized by.
//!
//! A strip's byte count is `ceil(width * samples * bits / 8) * rows`, and the
//! field that holds it is a 32-bit one. The harness rows for TIFF state that
//! computation, so it is a claim here rather than a comment: a ceiling by eight
//! exists for every input, and a count under a stated bound below the field's
//! maximum is carried by the field whole.
//!
//! The second half is `machine::prove_len_is_exact`, which already proves it at
//! any width. What is new is the first: the ceiling, because that is where the
//! reader does arithmetic the kernel had no lemma for.





