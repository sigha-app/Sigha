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

use crate::{Error, Expr, Prop, Thm};
use crate::recorder::{
    add_congr, all_intro, assume, exists_elim, exists_intro, imp_intro, or_elim,
    or_intro_left, or_intro_right, refl, succ_add_ax, succ_congr, succ_mul_ax, sym, trans,
    zero_add_ax, zero_mul_ax, induction,
};
use crate::peano;

/// `S(S(0))`: two as the successor chain the product equations read.
fn two() -> Expr {
    Expr::Succ(Box::new(Expr::Succ(Box::new(Expr::Lit(0)))))
}

/// `S(0)`: one, in the same spelling.
fn one() -> Expr {
    Expr::Succ(Box::new(Expr::Lit(0)))
}

/// `n = 2*k` for some `k`.
pub fn even(n: &Expr) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(n.clone(), two() * Expr::var("k"))),
    )
}

/// `n = 2*k + 1` for some `k`.
pub fn odd(n: &Expr) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(
            n.clone(),
            (two() * Expr::var("k")) + one(),
        )),
    )
}

/// `even 0`: zero is `2*0`.
pub fn even_zero() -> Result<Thm, Error> {
    // `2*k = k + k`: the definition of `*` twice, the zero product, and `+ 0`.
    // A closure and not a `fn`: a named function that builds a `Thm` is a theorem
    // the index has to account for, and this is a step inside a proof.
        let twice = |k: &Expr| -> Result<Thm, Error> {
            trans(
                &succ_mul_ax(&one(), k)?, // S(S 0)*k = k + S(0)*k
                &trans(
                    &add_congr(
                        &refl(k)?,
                        &trans(
                            &succ_mul_ax(&Expr::Lit(0), k)?, // S(0)*k = k + 0*k
                            &add_congr(&refl(k)?, &zero_mul_ax(k)?)?, // = k + 0
                        )?,
                    )?, // = k + (k + 0)
                    &add_congr(&refl(k)?, &peano::add_zero_at(k)?)?, // = k + k
                )?,
            )
        };
    let zero = Expr::Lit(0);
    // 0 = 2*0, from 2*0 = 0 + 0 = 0
    let spine = trans(
        &refl(&zero)?,
        &sym(&trans(&twice(&zero)?, &peano::add_zero_at(&zero)?)?)?,
    )?;
    exists_intro(&Prop::Eq(zero.clone(), two() * Expr::var("k")), "k", &zero, &spine)
}

/// `forall k. even (2*k)`: two times anything is even, at the witness itself.
pub fn even_two_k() -> Result<Thm, Error> {
    let k = Expr::var("k");
    let two_k = two() * k.clone();
    let body = Prop::Eq(two_k.clone(), two() * Expr::var("k"));
    let at_witness = exists_intro(&body, "k", &k, &refl(&two_k)?)?;
    all_intro("k", &at_witness)
}

/// `forall n. even n or odd n`: every natural is one or the other.
///
/// Induction on `n`. Zero is even at the witness zero. The step splits the
/// hypothesis: if `n` is `2k` then `S n` is `2k + 1`, which is odd at `k`; if `n`
/// is `2k + 1` then `S n` is `2k + 2`, which is even at `k + 1`.
pub fn even_or_odd() -> Result<Thm, Error> {
    let n = Expr::var("n");
    let motive = Prop::Or(Box::new(even(&n)), Box::new(odd(&n)));

    let base = or_intro_left(&even_zero()?, &odd(&Expr::Lit(0)))?;

    let step = {
        let ih = assume(motive.clone())?;
        let succ_n = Expr::Succ(Box::new(n.clone()));
        // `x + 1 = S x`: `+` is defined on its right argument, so the one has to
        // cross to the left first.
        let plus_one = |x: &Expr| -> Result<Thm, Error> {
            trans(
                &peano::add_comm_at(x, &one())?, // x + S(0) = S(0) + x
                &trans(
                    &succ_add_ax(&Expr::Lit(0), x)?, // = S(0 + x)
                    &succ_congr(&zero_add_ax(x)?)?, // = S x
                )?,
            )
        };
        let twice = |k: &Expr| -> Result<Thm, Error> {
            trans(
                &succ_mul_ax(&one(), k)?, // S(S 0)*k = k + S(0)*k
                &trans(
                    &add_congr(
                        &refl(k)?,
                        &trans(
                            &succ_mul_ax(&Expr::Lit(0), k)?, // S(0)*k = k + 0*k
                            &add_congr(&refl(k)?, &zero_mul_ax(k)?)?, // = k + 0
                        )?,
                    )?, // = k + (k + 0)
                    &add_congr(&refl(k)?, &peano::add_zero_at(k)?)?, // = k + k
                )?,
            )
        };


        // `n = 2k`, so `S n = 2k + 1` is odd at `k`.
        let from_even = {
            let hyp = assume(even(&n))?;
            let k0 = Expr::var("k0");
            let inner = Prop::Eq(n.clone(), two() * k0.clone());
            let h = assume(inner.clone())?;
            // S n = S(2k0) = 2k0 + 1
            let at_succ = trans(
                &succ_congr(&h)?,
                &sym(&plus_one(&(two() * k0.clone()))?)?,
            )?;
            let is_odd = exists_intro(
                &Prop::Eq(succ_n.clone(), (two() * Expr::var("k")) + one()),
                "k",
                &k0,
                &at_succ,
            )?;
            let branch = or_intro_right(&even(&succ_n), &is_odd)?;
            let opened = exists_elim(&hyp, "k0", &branch)?;
            imp_intro(&even(&n), &opened)?
        };

        // `n = 2k + 1`, so `S n = (2k + 1) + 1 = 2k + (1 + 1) = 2(k + 1)`.
        let from_odd = {
            let hyp = assume(odd(&n))?;
            let k0 = Expr::var("k0");
            let two_k = two() * k0.clone();
            let inner = Prop::Eq(n.clone(), two_k.clone() + one());
            let h = assume(inner.clone())?;
            // S n = (2k0 + 1) + 1
            let opened_one = trans(
                &succ_congr(&h)?,
                &sym(&plus_one(&(two_k.clone() + one()))?)?,
            )?;
            // (2k0 + 1) + 1 = 2k0 + (1 + 1)
            let regrouped = peano::add_assoc_at(&two_k, &one(), &one())?;
            // 1 + 1 = 2, and 2*1 = 2, so 2k0 + (1+1) = 2k0 + 2*1
            let one_plus_one = trans(
                &succ_add_ax(&Expr::Lit(0), &one())?, // S(0) + S(0) = S(0 + S(0))
                &succ_congr(&zero_add_ax(&one())?)?, // = S(S(0))
            )?;
            let two_times_one = trans(
                &twice(&one())?, // 2*1 = 1 + 1
                &one_plus_one,   // = S(S(0)), which is 2
            )?;
            // 1 + 1 = S(S(0)) = 2*1
            let bridge = trans(&one_plus_one, &sym(&two_times_one)?)?;
            let to_product = trans(
                &regrouped,
                &add_congr(&refl(&two_k)?, &bridge)?,
            )?;
            // 2k0 + 2*1 = 2*(k0 + 1)
            let distrib = peano::distrib_at(&two(), &k0, &one())?; // 2*(k0+1) = 2*k0 + 2*1
            let spine = trans(&opened_one, &trans(&to_product, &sym(&distrib)?)?)?;
            let witness = k0.clone() + one();
            let is_even = exists_intro(
                &Prop::Eq(succ_n.clone(), two() * Expr::var("k")),
                "k",
                &witness,
                &spine,
            )?;
            let branch = or_intro_left(&is_even, &odd(&succ_n))?;
            let opened = exists_elim(&hyp, "k0", &branch)?;
            imp_intro(&odd(&n), &opened)?
        };

        // `induction` wants the step as `p at the successor` under the hypothesis
        // `p`, not as an implication: the case split already carries it.
        or_elim(&ih, &from_even, &from_odd)?
    };

    induction("n", &motive, &base, &step)
}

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

    /// `even_two_k`, the existential shape: a witness, then the binder closed.
    #[test]
    fn even_two_k_as_a_script() -> Result<(), Error> {
        let hand = super::even_two_k().expect("hand");
        let k = Expr::var("k");
        let two_k = two() * k.clone();
        let body = Prop::Eq(two_k.clone(), two() * Expr::var("k"));
        // No macro closes an existential at a term: `wrap_at!` closes at the binder's
        // own name, and here the witness is `k` while the binder is also `k` but the
        // proof is `refl(two * k)`, so this call stays hand-written.
        let at = exists_intro(&body, "k", &k, &refl(&two_k).expect("refl")).expect("exists_intro");
        let script = crate::close!(at, "k").expect("close");
        crate::tactics::report_probe("even_two_k", &hand, &script);
        Ok(())
    }
}
