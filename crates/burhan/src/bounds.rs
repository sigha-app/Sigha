//! The bounds a guard states, and the use each one makes safe.
//!
//! Eleven defects found in the video readers on 2026-12-11 have one shape: a
//! value read from the stream reaches a shift, a sum, a product or a narrowing
//! cast before anything checked its range. Each fix added a guard, and the
//! arithmetic half of every one of those guards is one of four claims:
//!
//! - a sum of two bounded values stays under the type's ceiling (`sum_fits`),
//! - a product of two bounded values stays under it (`mul_fits`),
//! - a power of two with a bounded exponent stays under it (`shift_fits`),
//! - a value under a field's bound is carried by that field whole
//!   (`cast_fits`, which is `machine::prove_field_is_exact_from` under a name a
//!   reader of this module can find).
//!
//! Nothing here mentions a width except the caller's argument: the same proof
//! serves a u32, an i32, a u64 and an i64, which is what makes one lemma cover
//! sites in four types.
//!
//! What this module does not do is find the guard. A theorem here says "if the
//! value is under this bound, the use is safe"; that the code establishes the
//! bound at that site is a source check, and it belongs in the test that names
//! the site (see `tests/bounds.rs`).

use crate::divmod;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::order;
use crate::pow;
use crate::recorder::*;
use crate::recorder::nat_env;

/// The largest value a field of `bits` bits carries.
pub fn top(bits: u32) -> Result<u128, Error> {
    if bits == 0 || bits >= 127 {
        sigha_base::law!(limits, format, "a field wider than 126 bits has no top in u128, and bounds::top refuses the width instead of proving a claim about a number the checker cannot hold");
        return Err(Error::Refused("bounds: a field of 0 bits or of 127 has no top".to_string()));
    }
    Ok((1u128 << bits) - 1)
}










/// The term and the top of an inequality `x <= Lit(top)`.
fn split_top(t: &Thm, why: &'static str) -> Result<(Term, u128), Error> {
    // `x <= Lit(top)` is the existential `exists k. x + k = Lit(top)`, and the
    // sum is what names the left side.
    let Prop::Exists(_, body) = t.concl() else {
        return Err(Error::Shape(why));
    };
    let Prop::Eq(sum, Term::Lit(top)) = body.as_ref() else {
        return Err(Error::Shape(why));
    };
    let Some((x, _)) = crate::term_ops::add_parts(sum) else {
        return Err(Error::Shape(why));
    };
    Ok((x.clone(), *top))
}

/// The witness an inequality carries, which the monotone law wants as its `k`.
fn bound_witness(t: &Thm) -> Result<Term, Error> {
    // The witness of an inequality is the name its existential binds.
    match t.concl() {
        Prop::Exists(k, _) => Ok(Term::var(k)),
        _ => Err(Error::Shape("bounds: an inequality has a witness")),
    }
}
