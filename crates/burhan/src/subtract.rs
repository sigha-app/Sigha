//! Subtraction as a relation, not a function.
//!
//! `Sub(a, b, c)` says `a = b + c`: `c` is what is left of `a` when `b` is taken
//! out of it. It is a proposition built from `Eq` and `+`, so the kernel never sees
//! a new name and no rule is added. The two theorems here are the ones a relation
//! needs before it can stand in for a function: for every `a` and `b` with `b <= a`
//! there is such a `c`, and there is only one.
//!
//! Existence is `le_elim` and nothing else: `b <= a` is `b + k = a` for some `k`,
//! and that `k` is the witness. Uniqueness is `add_cancel`: two candidates give
//! `b + c = b + c'`, and the common `b` cancels.
//!
//! The tree has no subtraction anywhere else - the norm carries the distance as a
//! witness, `kraft` carries a difference of depths, and `zorder` carries the sign in
//! a pair - so this is the one place that says what `a - b` means.

use crate::kernel::{
    add_congr, all_intro, assume, exists_intro, imp_elim, imp_intro, sym, trans, Error, Expr, Prop,
    Thm,
};
use crate::peano;

/// `Sub(a, b, c)` is `a = b + c`.
pub fn sub(a: &Expr, b: &Expr, c: &Expr) -> Prop {
    Prop::Eq(a.clone(), b.clone() + c.clone())
}

/// `forall a b k. b + k = a -> exists c. a = b + c`.
///
/// The witness is the `k` the inequality hands over, and the equation is the same
/// one read the other way round.
pub fn sub_exists() -> Result<Thm, Error> {
    let (a, b, k) = (Expr::var("a"), Expr::var("b"), Expr::var("k"));
    let c = Expr::var("c");
    let premise = Prop::Eq(b.clone() + k.clone(), a.clone());
    let h = assume(premise.clone())?;
    let eq = sym(&h)?; // a = b + k
    let body = sub(&a, &b, &c);
    let ex = exists_intro(&body, "c", &k, &eq)?;
    let t = imp_intro(&premise, &ex)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b c c'. a = b + c -> a = b + c' -> c = c'`.
///
/// The two equations give `b + c = b + c'`, the common `b` is moved to the right of
/// both sums, and `add_cancel` drops it.
pub fn sub_unique() -> Result<Thm, Error> {
    let (a, b, c, c2) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("c"),
        Expr::var("c2"),
    );
    let left = sub(&a, &b, &c);
    let right = sub(&a, &b, &c2);
    let h1 = assume(left.clone())?;
    let h2 = assume(right.clone())?;
    let both = trans(&sym(&h1)?, &h2)?; // b + c = b + c2
    // `add_cancel` wants the common term on the right of both sides
    let commuted = trans(
        &trans(&sym(&peano::add_comm_at(&b, &c)?)?, &both)?, // c + b = b + c2
        &peano::add_comm_at(&b, &c2)?,                       // c + b = c2 + b
    )?;
    let eq = imp_elim(&peano::add_cancel_at(&c, &c2, &b)?, &commuted)?; // c = c2
    let t = imp_intro(&right, &eq)?;
    let t = imp_intro(&left, &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// The two theorems, for the catalogue.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("sub_exists", sub_exists()?),
        ("sub_unique", sub_unique()?),
    ])
}
