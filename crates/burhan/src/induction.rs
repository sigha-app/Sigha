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

/// `all m. m < n -> p[m]`, the property the weak rule is asked to carry.
fn accumulated(name: &str, p: &Prop, n: &Term) -> Result<Prop, Error> {
    let m = Term::var("m");
    let at_m = subst_var(p, name, &m)?;
    Ok(Prop::All(
        "m".to_string(),
        Box::new(Prop::Imp(Box::new(below(&m, n)), Box::new(at_m))),
    ))
}

/// `Q(0)`: nothing is below zero, so the step holds with nothing to prove.
fn base(env: &Env, name: &str, p: &Prop) -> Result<Thm, Error> {
    let m = Term::var("m");
    let k = Term::var("k");
    let at_m = subst_var(p, name, &m)?;
    let assumed = assume(env, &below(&m, &Term::Lit(0)))?;
    let h = assume(
        env,
        &Prop::Eq(Term::succ(m.clone()) + k.clone(), Term::Lit(0)),
    )?;
    let definitional = identity(
        env,
        &Prop::Eq(
            Term::succ(m.clone()) + k.clone(),
            Term::succ(m.clone() + k.clone()),
        ),
    )?;
    let h = subst_eq(env, &definitional, &h, Side::Both, false)?;
    let falsum = nat_no_confusion(env, &h)?;
    let at_m = false_elim(env, &falsum, &at_m)?;
    let discharged = exists_elim(env, &assumed, "k", &at_m)?;
    let arrow = imp_intro(env, &below(&m, &Term::Lit(0)), &discharged)?;
    all_intro(env, "m", &arrow)
}

/// `Q(n) -> Q(S n)`, with the case split on the witness inside it.
fn step(env: &Env, name: &str, p: &Prop, strong: &Thm) -> Result<Thm, Error> {
    let n = Term::var(name);
    let m = Term::var("m");
    let k = Term::var("k");
    let j = Term::var("j");
    let at_m = subst_var(p, name, &m)?;
    let at_n = subst_var(p, name, &n)?;
    let q = accumulated(name, p, &n)?;
    let q_succ = accumulated(name, p, &Term::succ(n.clone()))?;
    let assumed_q = assume(env, &q)?;
    let assumed_below = assume(env, &below(&m, &Term::succ(n.clone())))?;
    let h = assume(
        env,
        &Prop::Eq(Term::succ(m.clone()) + k.clone(), Term::succ(n.clone())),
    )?;

    // The witness is zero: `S m = S n`, so `m = n`, and the strong step at `n`
    // gives `p n`, which is `p m` under that equation.
    let left = assume(env, &Prop::Eq(k.clone(), Term::Lit(0)))?;
    let at_zero = subst_eq(env, &left, &h, Side::Both, false)?;
    let definitional = identity(
        env,
        &Prop::Eq(
            Term::succ(m.clone()) + Term::Lit(0),
            Term::succ(m.clone()),
        ),
    )?;
    let at_zero = subst_eq(env, &definitional, &at_zero, Side::Both, false)?;
    let m_eq_n = nat_no_confusion(env, &at_zero)?;
    let strong_at_n = all_elim(env, strong, &n)?;
    let p_n = imp_elim(env, &strong_at_n, &assumed_q)?;
    let p_n = subst_eq(env, &m_eq_n, &p_n, Side::Both, true)?;
    // The branch assumes the left disjunct already: it came in with `h`.
    let left_branch = imp_intro(env, &Prop::Eq(k.clone(), Term::Lit(0)), &p_n)?;
    let _ = &at_n;
    let _ = &left;

    // The witness is a successor: `S m + j = n`, which is `m < n`, so `Q(n)`
    // gives `p m`.
    let right = assume(
        env,
        &Prop::Exists(
            "j".to_string(),
            Box::new(Prop::Eq(k.clone(), Term::succ(j.clone()))),
        ),
    )?;
    let witness_eq = assume(env, &Prop::Eq(k.clone(), Term::succ(j.clone())))?;
    let at_succ = subst_eq(env, &witness_eq, &h, Side::Both, false)?;
    let definitional = identity(
        env,
        &Prop::Eq(
            Term::succ(m.clone()) + Term::succ(j.clone()),
            Term::succ(Term::succ(m.clone()) + j.clone()),
        ),
    )?;
    let at_succ = subst_eq(env, &definitional, &at_succ, Side::Both, false)?;
    let below_m_n = nat_no_confusion(env, &at_succ)?;
    let below_thm = exists_intro(
        env,
        &Prop::Eq(Term::succ(m.clone()) + Term::var("k"), n.clone()),
        "k",
        &j,
        &below_m_n,
    )?;
    let q_at_m = all_elim(env, &assumed_q, &m)?;
    let p_m = imp_elim(env, &q_at_m, &below_thm)?;
    let right_body = Prop::Exists(
        "j".to_string(),
        Box::new(Prop::Eq(k.clone(), Term::succ(Term::var("j")))),
    );
    let right_branch = exists_elim(env, &right, "j", &{
        let carried = and_intro(env, &witness_eq, &p_m)?;
        and_elim_right(env, &carried)?
    })?;
    let right_branch = imp_intro(env, &right_body, &right_branch)?;

    let split = all_elim(env, &case_split(env)?, &k)?;
    let p_m = or_elim(env, &split, &left_branch, &right_branch)?;
    let p_m = exists_elim(env, &assumed_below, "k", &p_m)?;
    let arrow = imp_intro(env, &below(&m, &Term::succ(n.clone())), &p_m)?;
    let at_q_succ = all_intro(env, "m", &arrow)?;
    let _ = q_succ;
    let discharged = imp_intro(env, &q, &at_q_succ)?;
    all_intro(env, name, &discharged)
}

/// `all n. p n` from a strong step `all n. (all m. m < n -> p[m]) -> p[n]`.
pub fn strong_from_weak(env: &Env, name: &str, p: &Prop, strong: &Thm) -> Result<Thm, Error> {
    let q = accumulated(name, p, &Term::var(name))?;
    let base = base(env, name, p)?;
    let step = step(env, name, p, strong)?;
    let all_q = induction_on(env, name, &q, &base, &step)?;
    let n = Term::var(name);
    let q_at_n = all_elim(env, &all_q, &n)?;
    let strong_at_n = all_elim(env, strong, &n)?;
    let p_n = imp_elim(env, &strong_at_n, &q_at_n)?;
    all_intro(env, name, &p_n)
}
