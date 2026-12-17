//! Strong induction, derived from the primitive case principle.
//!
//! `induction_on` is the eliminator for `Nat`: one premise per constructor. The
//! strong form is not a second primitive, it is the weak form at an accumulated
//! property - `all m. m < n -> p m` - which is exactly the hypothesis a strong step
//! is handed. So the derivation is:
//!
//! - `Q(n) := all m. m < n -> p m`;
//! - `Q(0)` is vacuous, because `S m + k = 0` has no constructor to stand for;
//! - `Q(n) -> Q(S n)`: a witness `k` for `S m + k = S n` is either `0` - then
//!   `m = n` and the strong step at `n` gives `p n` - or a successor, and then
//!   `S m + j = n`, which is `m < n` and `Q(n)` gives `p m`;
//! - `all n. Q(n)` from `induction_on`, and `p n` from the strong step applied to
//!   `Q(n)`.
//!
//! The case split on the witness is the lemma `induction_on` makes available;
//! nothing here needs a rule the kernel does not have.

use crate::kernel::{
    all_elim, all_intro, and_elim_right, and_intro, assume, exists_elim, exists_intro,
    false_elim, identity, imp_elim, imp_intro, induction_on, nat_no_confusion, or_elim,
    or_intro_left, or_intro_right, refl, subst_eq, subst_var, Env, Error, Prop, Side, Term, Thm,
};

/// `m < n` in the spelling the strong step uses: `exists k. S m + k = n`.
pub fn below(m: &Term, n: &Term) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(
            Term::succ(m.clone()) + Term::var("k"),
            n.clone(),
        )),
    )
}

/// `n = 0 or exists j. n = S j`: the split between the two constructors of `Nat`.
pub fn zero_or_succ(n: &Term) -> Prop {
    Prop::Or(
        Box::new(Prop::Eq(n.clone(), Term::Lit(0))),
        Box::new(Prop::Exists(
            "j".to_string(),
            Box::new(Prop::Eq(n.clone(), Term::succ(Term::var("j")))),
        )),
    )
}

/// `all n. n = 0 or exists j. n = S j`, from the primitive.
pub fn case_split(env: &Env) -> Result<Thm, Error> {
    let n = Term::var("n");
    let zero = refl(env, &Term::Lit(0))?;
    let base = or_intro_left(
        env,
        &zero,
        &Prop::Exists(
            "j".to_string(),
            Box::new(Prop::Eq(Term::Lit(0), Term::succ(Term::var("j")))),
        ),
    )?;
    let assumed = assume(env, &zero_or_succ(&n))?;
    let reflexivity = refl(env, &Term::succ(n.clone()))?;
    let witness = exists_intro(
        env,
        &Prop::Eq(Term::succ(n.clone()), Term::succ(Term::var("j"))),
        "j",
        &n,
        &reflexivity,
    )?;
    let at_succ = or_intro_right(
        env,
        &Prop::Eq(Term::succ(n.clone()), Term::Lit(0)),
        &witness,
    )?;
    let carried = and_intro(env, &assumed, &at_succ)?;
    let at_succ = and_elim_right(env, &carried)?;
    let discharged = imp_intro(env, &zero_or_succ(&n), &at_succ)?;
    let step = all_intro(env, "n", &discharged)?;
    induction_on(env, "n", &zero_or_succ(&n), &base, &step)
}
