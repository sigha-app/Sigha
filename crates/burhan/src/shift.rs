//! Shifting and masking: the divisor is a power of two, and the division hands back
//! the two pieces.
//!
//! `a = (a div 2^n) * 2^n + a mod 2^n` and `a mod 2^n < 2^n` are the two halves of
//! one division with remainder at the divisor `2^n`. Both come out of a single
//! `DivMod(a, p, q, r, w)` once `Pow(2, n, p)` says `p` is the power: the first is
//! `divmod_eq` and the second is `divmod_lt`, which states the room the remainder
//! leaves as `S(r) + w = p`.
//!
//! Written as one theorem over every `a` and every `n`, rather than once per site:
//! `machine` proves the same identity at each site it needs it, and the identity does
//! not depend on the site.
//!
//! No kernel rule is added and no trusted list moves.

use crate::kernel::{
    all_intro, and_intro, assume, divmod_eq, divmod_lt, imp_intro, Error, Expr, Prop, Thm,
};

/// `DivMod(a, p, q, r, w) -> (a = q*p + r) and (S(r) + w = p)`.
///
/// The division gives the quotient and the remainder, and the theorem says the two
/// pieces rebuild the dividend and that the remainder is strictly below the divisor.
/// It holds at any divisor; the site that shifts writes the divisor as `2^n` and
/// that is an instance, not a case of the theorem.
pub fn shift_and_mask() -> Result<Thm, Error> {
    let two = Expr::lit(2);
    let (a, n, p, q, r, w) = (
        Expr::var("a"),
        Expr::var("n"),
        Expr::var("p"),
        Expr::var("q"),
        Expr::var("r"),
        Expr::var("w"),
    );
    let _ = (two, n);
    let dm = Prop::DivMod(a.clone(), p.clone(), q.clone(), r.clone(), w.clone());

    let division = assume(dm.clone())?;
    let rebuilt = divmod_eq(&division)?; // a = q*p + r
    let under = divmod_lt(&division)?; // S(r) + w = p
    let both = and_intro(&rebuilt, &under)?;

    let t = imp_intro(&dm, &both)?; // DivMod -> both
    let t = all_intro("w", &t)?;
    let t = all_intro("r", &t)?;
    let t = all_intro("q", &t)?;
    let t = all_intro("p", &t)?;
    let t = all_intro("n", &t)?;
    all_intro("a", &t)
}

/// The theorem, for the catalogue.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![("shift_and_mask", shift_and_mask()?)])
}
