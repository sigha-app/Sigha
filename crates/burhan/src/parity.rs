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

/// `even 0`: zero is `2*0`.
pub fn even_zero() -> Result<Thm, Error> {
    // `2*k = k + k`: the definition of `*` twice, the zero product, and `+ 0`.
    // A closure and not a `fn`: a named function that builds a `Thm` is a theorem
    // the index has to account for, and this is a step inside a proof.
        let twice = |k: &Term| -> Result<Thm, Error> {
            trans(nat_env(), 
                &succ_mul_ax(&one(), k)?, // S(S 0)*k = k + S(0)*k
                &trans(nat_env(), 
                    &add_congr(nat_env(), 
                        &refl(nat_env(), k)?,
                        &trans(nat_env(), 
                            &succ_mul_ax(&Term::Lit(0), k)?, // S(0)*k = k + 0*k
                            &add_congr(nat_env(), &refl(nat_env(), k)?, &zero_mul_ax(k)?)?, // = k + 0
                        )?,
                    )?, // = k + (k + 0)
                    &add_congr(nat_env(), &refl(nat_env(), k)?, &peano::add_zero_at(k)?)?, // = k + k
                )?,
            )
        };
    let zero = Term::Lit(0);
    // 0 = 2*0, from 2*0 = 0 + 0 = 0
    let spine = trans(nat_env(), 
        &refl(nat_env(), &zero)?,
        &sym(nat_env(), &trans(nat_env(), &twice(&zero)?, &peano::add_zero_at(&zero)?)?)?,
    )?;
    exists_intro(nat_env(), &Prop::Eq(zero.clone(), two() * Term::var("k")), "k", &zero, &spine)
}

/// `forall k. even (2*k)`: two times anything is even, at the witness itself.
pub fn even_two_k() -> Result<Thm, Error> {
    let k = Term::var("k");
    let two_k = two() * k.clone();
    let body = Prop::Eq(two_k.clone(), two() * Term::var("k"));
    let at_witness = exists_intro(nat_env(), &body, "k", &k, &refl(nat_env(), &two_k)?)?;
    all_intro(nat_env(), "k", &at_witness)
}

/// `forall n. even n or odd n`: every natural is one or the other.
///
/// Induction on `n`. Zero is even at the witness zero. The step splits the
/// hypothesis: if `n` is `2k` then `S n` is `2k + 1`, which is odd at `k`; if `n`
/// is `2k + 1` then `S n` is `2k + 2`, which is even at `k + 1`.
pub fn even_or_odd() -> Result<Thm, Error> {
    let n = Term::var("n");
    let motive = Prop::Or(Box::new(even(&n)), Box::new(odd(&n)));

    let base = or_intro_left(nat_env(), &even_zero()?, &odd(&Term::Lit(0)))?;

    let step = {
        let ih = assume(nat_env(), motive.clone())?;
        let succ_n = Term::Succ(Box::new(n.clone()));
        // `x + 1 = S x`: `+` is defined on its right argument, so the one has to
        // cross to the left first.
        let plus_one = |x: &Term| -> Result<Thm, Error> {
            trans(nat_env(), 
                &peano::add_comm_at(x, &one())?, // x + S(0) = S(0) + x
                &trans(nat_env(), 
                    &succ_add_ax(&Term::Lit(0), x)?, // = S(0 + x)
                    &succ_congr(nat_env(), &zero_add_ax(x)?)?, // = S x
                )?,
            )
        };
        let twice = |k: &Term| -> Result<Thm, Error> {
            trans(nat_env(), 
                &succ_mul_ax(&one(), k)?, // S(S 0)*k = k + S(0)*k
                &trans(nat_env(), 
                    &add_congr(nat_env(), 
                        &refl(nat_env(), k)?,
                        &trans(nat_env(), 
                            &succ_mul_ax(&Term::Lit(0), k)?, // S(0)*k = k + 0*k
                            &add_congr(nat_env(), &refl(nat_env(), k)?, &zero_mul_ax(k)?)?, // = k + 0
                        )?,
                    )?, // = k + (k + 0)
                    &add_congr(nat_env(), &refl(nat_env(), k)?, &peano::add_zero_at(k)?)?, // = k + k
                )?,
            )
        };


        // `n = 2k`, so `S n = 2k + 1` is odd at `k`.
        let from_even = {
            let hyp = assume(nat_env(), even(&n))?;
            let k0 = Term::var("k0");
            let inner = Prop::Eq(n.clone(), two() * k0.clone());
            let h = assume(nat_env(), inner.clone())?;
            // S n = S(2k0) = 2k0 + 1
            let at_succ = trans(nat_env(), 
                &succ_congr(nat_env(), &h)?,
                &sym(nat_env(), &plus_one(&(two() * k0.clone()))?)?,
            )?;
            let is_odd = exists_intro(nat_env(), 
                &Prop::Eq(succ_n.clone(), (two() * Term::var("k")) + one()),
                "k",
                &k0,
                &at_succ,
            )?;
            let branch = or_intro_right(nat_env(), &even(&succ_n), &is_odd)?;
            let opened = exists_elim(nat_env(), &hyp, "k0", &branch)?;
            imp_intro(nat_env(), &even(&n), &opened)?
        };

        // `n = 2k + 1`, so `S n = (2k + 1) + 1 = 2k + (1 + 1) = 2(k + 1)`.
        let from_odd = {
            let hyp = assume(nat_env(), odd(&n))?;
            let k0 = Term::var("k0");
            let two_k = two() * k0.clone();
            let inner = Prop::Eq(n.clone(), two_k.clone() + one());
            let h = assume(nat_env(), inner.clone())?;
            // S n = (2k0 + 1) + 1
            let opened_one = trans(nat_env(), 
                &succ_congr(nat_env(), &h)?,
                &sym(nat_env(), &plus_one(&(two_k.clone() + one()))?)?,
            )?;
            // (2k0 + 1) + 1 = 2k0 + (1 + 1)
            let regrouped = peano::add_assoc_at(&two_k, &one(), &one())?;
            // 1 + 1 = 2, and 2*1 = 2, so 2k0 + (1+1) = 2k0 + 2*1
            let one_plus_one = trans(nat_env(), 
                &succ_add_ax(&Term::Lit(0), &one())?, // S(0) + S(0) = S(0 + S(0))
                &succ_congr(nat_env(), &zero_add_ax(&one())?)?, // = S(S(0))
            )?;
            let two_times_one = trans(nat_env(), 
                &twice(&one())?, // 2*1 = 1 + 1
                &one_plus_one,   // = S(S(0)), which is 2
            )?;
            // 1 + 1 = S(S(0)) = 2*1
            let bridge = trans(nat_env(), &one_plus_one, &sym(nat_env(), &two_times_one)?)?;
            let to_product = trans(nat_env(), 
                &regrouped,
                &add_congr(nat_env(), &refl(nat_env(), &two_k)?, &bridge)?,
            )?;
            // 2k0 + 2*1 = 2*(k0 + 1)
            let distrib = peano::distrib_at(&two(), &k0, &one())?; // 2*(k0+1) = 2*k0 + 2*1
            let spine = trans(nat_env(), &opened_one, &trans(nat_env(), &to_product, &sym(nat_env(), &distrib)?)?)?;
            let witness = k0.clone() + one();
            let is_even = exists_intro(nat_env(), 
                &Prop::Eq(succ_n.clone(), two() * Term::var("k")),
                "k",
                &witness,
                &spine,
            )?;
            let branch = or_intro_left(nat_env(), &is_even, &odd(&succ_n))?;
            let opened = exists_elim(nat_env(), &hyp, "k0", &branch)?;
            imp_intro(nat_env(), &odd(&n), &opened)?
        };

        // `induction` wants the step as `p at the successor` under the hypothesis
        // `p`, not as an implication: the case split already carries it.
        or_elim(nat_env(), &ih, &from_even, &from_odd)?
    };

    induction(nat_env(), "n", &motive, &base, &step)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about parity";

/// The list this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("even_zero", even_zero()?),
        ("even_two_k", even_two_k()?),
        ("even_or_odd", even_or_odd()?),
    ])
}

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
