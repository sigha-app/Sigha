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

use crate::kernel::{Error, Term, Prop, Thm};
use crate::peano::*;
use crate::recorder::*;
use crate::total::zero_or_succ_all;
use crate::recorder::nat_env;

/// The divisor, written the way `divmod_total` states it: `S(7)`.
///
/// `succ_lit` is the equation between this and the numeral eight; it is not
/// applied here because rewriting a divisor inside a `DivMod` would need a
/// congruence rule the kernel does not have.
fn divisor() -> Term {
    Term::Succ(Box::new(Term::lit(7)))
}

fn zero() -> Term {
    Term::lit(0)
}

fn seven() -> Term {
    Term::lit(7)
}




