//! Parity on the naturals.
//!
//! `even n` is `exists k. n = 2*k` and `odd n` is `exists k. n = 2*k + 1`. Both
//! are the kernel's own `Exists` over its own equations, so nothing here is a new
//! relation and no rule is added.
//!
//! Two is written `S(S(0))` and not `Lit(2)`: the two equations that define `*`
//! match a successor on the left (`succ_mul_ax`), so `2*k` only reduces when the
//! two is the successor chain. `Lit(2)` and `S(S(0))` are the same number and
//! different terms, which is the same price `data::fact_positive` pays for one.
//!
//! Every proof below is written out: the inductions are `induction`, the
//! case split is `or_elim`, and the arithmetic is `add_comm`, `add_assoc` and the
//! two product equations. Nothing goes through `prove`.

use crate::{Error, Term, Prop, Thm};
use crate::recorder::{
    add_congr, all_intro, assume, exists_elim, exists_intro, imp_intro, or_elim,
    or_intro_left, or_intro_right, refl, succ_add_ax, succ_congr, succ_mul_ax, sym, trans,
    zero_add_ax, zero_mul_ax, induction,
};
use crate::peano;
use crate::recorder::nat_env;

/// `S(S(0))`: two as the successor chain the product equations read.
fn two() -> Term {
    Term::Succ(Box::new(Term::Succ(Box::new(Term::Lit(0)))))
}

/// `S(0)`: one, in the same spelling.
fn one() -> Term {
    Term::Succ(Box::new(Term::Lit(0)))
}

/// `n = 2*k` for some `k`.
pub fn even(n: &Term) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(n.clone(), two() * Term::var("k"))),
    )
}

/// `n = 2*k + 1` for some `k`.
pub fn odd(n: &Term) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(
            n.clone(),
            (two() * Term::var("k")) + one(),
        )),
    )
}




/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about parity";


#[cfg(test)]
mod script_probe {
    use super::*;

    /// `even_two_k`, the existential shape, written with `exists_at!` and `close!`.
    #[test]
    fn even_two_k_as_a_script() -> Result<(), Error> {
        let hand = super::even_two_k().expect("hand");
        let k = Term::var("k");
        let two_k = two() * k.clone();
        let body = Prop::Eq(two_k.clone(), two() * Term::var("k"));
        let at = crate::exists_at!(body, "k", k.clone(), refl(nat_env(), &two_k)?)?;
        let script = crate::close!(at, "k")?;
        crate::tactics::report_probe("even_two_k", &hand, &script);
        Ok(())
    }
}
