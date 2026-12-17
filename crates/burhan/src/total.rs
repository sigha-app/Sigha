//! The one lemma totality needs: a natural is zero or a successor.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::*;
use crate::peano;
use crate::recorder::nat_env;

fn zero() -> Term {
    Term::Lit(0)
}

/// `k = 0 or exists j. k = S(j)`, the statement.
fn zero_or_succ_prop(k: &Term) -> Prop {
    Prop::Or(
        Box::new(Prop::Eq(k.clone(), zero())),
        Box::new(Prop::Exists(
            "j".to_string(),
            Box::new(Prop::Eq(k.clone(), Term::Succ(Box::new(Term::var("j"))))),
        )),
    )
}

/// `forall k. k = 0 or exists j. k = S(j)`.
///
/// A theorem, not a rule: the base is `refl` on the left of the disjunction, and
/// the step states the right side with `k` itself as the witness, so `refl` again.
/// It is what a proof that has to case a value apart needs, and the kernel has no
/// rule that does that - it has induction on a variable, and this turns the shape
/// of a term into a disjunction the existing rules can split.
pub fn zero_or_succ_all() -> Result<Thm, Error> {
    let k = Term::var("k");
    let p = zero_or_succ_prop(&k);

    let base = {
        let left = refl(nat_env(), &zero())?; // 0 = 0
        or_intro_left(nat_env(), &left, &succ_of(&zero()))?
    };

    let step = {
        let hyp = assume(nat_env(), p.clone())?;
        let sk = Term::Succ(Box::new(k.clone()));
        let at_succ = zero_or_succ_prop(&sk);

        // The step's conclusion does not need the hypothesis, but the rule wants
        // it carried, so the split on it is what carries it: either case proves
        // the same disjunction at `S(k)`, with `k` itself as the witness.
        let goal = || -> Result<Thm, Error> {
            let witness = exists_intro(nat_env(), &Prop::Eq(sk.clone(), Term::Succ(Box::new(Term::var("j")))), "j", &k, &refl(nat_env(), &sk)?)?;
            or_intro_right(nat_env(), &Prop::Eq(sk.clone(), zero()), &witness)
        };
        // `and_intro` then `and_elim_right` is how a proof that does not need an
        // assumption still carries it: the conjunction holds both, and taking the
        // half back leaves the goal with the assumption in its hypotheses.
        let left_case = {
            let assumed = Prop::Eq(k.clone(), zero());
            let h = assume(nat_env(), assumed.clone())?;
            let carried = and_elim_right(nat_env(), &and_intro(nat_env(), &h, &goal()?)?)?;
            imp_intro(nat_env(), &assumed, &carried)?
        };
        let right_case = {
            let assumed = succ_of(&k);
            let h = assume(nat_env(), assumed.clone())?;
            let carried = and_elim_right(nat_env(), &and_intro(nat_env(), &h, &goal()?)?)?;
            imp_intro(nat_env(), &assumed, &carried)?
        };
        let _ = at_succ;
        or_elim(nat_env(), &hyp, &left_case, &right_case)?
    };

    induction(nat_env(), "k", &p, &base, &step)
}

/// `(S(b) <= a) -> False`, the shape a guard leaves behind: the code refused
/// the case above the bound, so what is left is the negation.
fn not_succ_le(b: &Term, a: &Term) -> Prop {
    Prop::Imp(
        Box::new(le(&Term::Succ(Box::new(b.clone())), a)),
        Box::new(Prop::False),
    )
}

/// `not (S(b) <= a) -> a <= b`: a value the code refused to treat as above `b`
/// is at most `b`.
///
/// This is the lemma a narrowing cast needs when its bound is a guard rather
/// than a clamp: `if x > u16::MAX as u32 { return }` leaves `not (S(MAX) <= x)`,
/// and `prove_field_is_exact_from` wants `x <= MAX`.
///
/// The proof is `le_total` and one case split. `a <= b` is the left disjunct.
/// `b <= a` gives `b + j = a`, and `j` is zero or a successor: zero makes `b = a`
/// and the witness for `a <= b` is zero; a successor makes `S(b) + j' = a`,
/// which is the hypothesis's antecedent, so the hypothesis gives `False` and
/// `false_elim` gives the goal.
pub fn le_of_not_succ_le(a: &Term, b: &Term) -> Result<Thm, Error> {
    let goal = le(a, b);
    let assumed = not_succ_le(b, a);
    let h = assume(nat_env(), assumed.clone())?;

    let tot = all_elim(nat_env(), &all_elim(nat_env(), &le_total()?, a)?, b)?;

    // a <= b: the disjunct is the goal, carried as an implication.
    let left = {
        let hg = assume(nat_env(), goal.clone())?;
        imp_intro(nat_env(), &goal, &hg)?
    };

    // b <= a: open the witness and split it.
    let right = {
        let ex = assume(nat_env(), le(b, a))?;
        let j = Term::var("__j");
        let eq = Prop::Eq(b.clone() + j.clone(), a.clone());
        let heq = assume(nat_env(), eq.clone())?;

        let split = all_elim(nat_env(), &zero_or_succ_all()?, &j)?;

        // j = 0: b + 0 = a, so b = a, and zero is the witness for a <= b.
        let zero_case = {
            let hz = assume(nat_env(), Prop::Eq(j.clone(), zero()))?;
            let flipped = trans(nat_env(), &sym(nat_env(), &peano::add_comm_at(b, &j)?)?, &heq)?; // j + b = a
            let at_zero = trans(nat_env(), &add_congr(nat_env(), &sym(nat_env(), &hz)?, &refl(nat_env(), b)?)?, &flipped)?; // 0 + b = a
            let b_is_a = trans(nat_env(), &sym(nat_env(), &zero_add_ax(b)?)?, &at_zero)?; // b = a
            let a_plus_zero = trans(nat_env(), &peano::add_zero_at(a)?, &sym(nat_env(), &b_is_a)?)?; // a + 0 = b
            let witness = exists_intro(nat_env(), &Prop::Eq(a.clone() + Term::var("k"), b.clone()), "k", &zero(), &a_plus_zero)?;
            imp_intro(nat_env(), &Prop::Eq(j.clone(), zero()), &witness)?
        };

        // j = S(j'): S(b) + j' = a, which the hypothesis refutes.
        let succ_case = {
            let hs = assume(nat_env(), succ_of(&j))?;
            let jp = Term::var("__jp");
            let jeq = Prop::Eq(j.clone(), Term::Succ(Box::new(jp.clone())));
            let hj = assume(nat_env(), jeq.clone())?;

            let flipped = trans(nat_env(), &sym(nat_env(), &peano::add_comm_at(b, &j)?)?, &heq)?; // j + b = a
            let at_succ = trans(nat_env(), &add_congr(nat_env(), &sym(nat_env(), &hj)?, &refl(nat_env(), b)?)?, &flipped)?; // S(j') + b = a
            let back = trans(nat_env(), &sym(nat_env(), &peano::add_comm_at(&Term::Succ(Box::new(jp.clone())), b)?)?, &at_succ)?; // b + S(j') = a
            let sb_plus = trans(nat_env(), &succ_add_ax(b, &jp)?, &sym(nat_env(), &peano::add_succ_at(b, &jp)?)?)?; // S(b) + j' = b + S(j')
            let above = trans(nat_env(), &sb_plus, &back)?; // S(b) + j' = a
            let antecedent = exists_intro(nat_env(), 
                &Prop::Eq(Term::Succ(Box::new(b.clone())) + Term::var("k"), a.clone()),
                "k",
                &jp,
                &above,
            )?;
            let no = imp_elim(nat_env(), &h, &antecedent)?; // False
            let reached = false_elim(nat_env(), &no, &goal)?;
            let opened = exists_elim(nat_env(), &hs, "__jp", &reached)?;
            imp_intro(nat_env(), &succ_of(&j), &opened)?
        };

        let from_cases = or_elim(nat_env(), &split, &zero_case, &succ_case)?;
        let opened = exists_elim(nat_env(), &ex, "__j", &from_cases)?;
        imp_intro(nat_env(), &le(b, a), &opened)?
    };

    let reached = or_elim(nat_env(), &tot, &left, &right)?;
    imp_intro(nat_env(), &assumed, &reached)
}

/// `exists j. k = S(j)`.
fn succ_of(k: &Term) -> Prop {
    Prop::Exists(
        "j".to_string(),
        Box::new(Prop::Eq(k.clone(), Term::Succ(Box::new(Term::var("j"))))),
    )
}

/// `a <= b`, as `exists k. a + k = b`.
fn le(a: &Term, b: &Term) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(a.clone() + Term::var("k"), b.clone())),
    )
}

/// `a <= b or b <= a`.
fn total(a: &Term, b: &Term) -> Prop {
    Prop::Or(Box::new(le(a, b)), Box::new(le(b, a)))
}

/// `S(x) + S(y) = S(z)` from `S(x) + y = z`, which is the left disjunct one
/// `succ` up.
fn step_left(x: &Term, y: &Term, _z: &Term, h: &Thm) -> Result<Thm, Error> {
    let sy = Term::Succ(Box::new(y.clone()));
    let chain = [
        succ_add_ax(x, &sy)?,                       // S(x) + S(y) = S(x + S(y))
        succ_congr(nat_env(), &peano::add_succ_at(x, y)?)?,    // S(x + S(y)) = S(S(x + y))
        succ_congr(nat_env(), &sym(nat_env(), &succ_add_ax(x, y)?)?)?,    // S(S(x + y)) = S(S(x) + y)
        succ_congr(nat_env(), h)?,                             // S(S(x) + y) = S(z)
    ];
    chain_of(&chain)
}

/// `S(y) + x = S(z)` from `y + x = z`.
fn step_right(y: &Term, x: &Term, _z: &Term, h: &Thm) -> Result<Thm, Error> {
    let chain = [
        succ_add_ax(y, x)?,      // S(y) + x = S(y + x)
        succ_congr(nat_env(), h)?,          // S(y + x) = S(z)
    ];
    chain_of(&chain)
}

/// `forall a b. a <= b or b <= a`.
///
/// Induction on `a`, whose step is an induction on `b`. The left case is one
/// `succ` up from the inner hypothesis; the right case is too, except when the
/// witness is zero, and that is the one place `zero_or_succ` is needed.
pub fn le_total() -> Result<Thm, Error> {
    let a = Term::var("a");
    let b = Term::var("b");
    let p = Prop::All("b".to_string(), Box::new(total(&a, &b)));

    // a = 0: `0 + b = b`, so `b` itself is the witness.
    let base = {
        let witness = exists_intro(nat_env(), 
            &Prop::Eq(zero() + Term::var("k"), b.clone()),
            "k",
            &b,
            &zero_add_ax(&b)?,
        )?;
        all_intro(nat_env(), "b", &or_intro_left(nat_env(), &witness, &le(&b, &zero()))?)?
    };

    let step = {
        let ih = assume(nat_env(), p.clone())?;
        let sa = Term::Succ(Box::new(a.clone()));
        let q = total(&sa, &b);

        // b = 0: `0 + S(a) = S(a)`, the right disjunct.
        let inner_base = {
            let witness = exists_intro(nat_env(), 
                &Prop::Eq(zero() + Term::var("k"), sa.clone()),
                "k",
                &sa,
                &zero_add_ax(&sa)?,
            )?;
            or_intro_right(nat_env(), &le(&sa, &zero()), &witness)?
        };

        let inner_step = {
            let qh = assume(nat_env(), q.clone())?;
            let sb = Term::Succ(Box::new(b.clone()));

            // `S(a) + k = b`, so `S(a) + S(k) = S(b)`: the left disjunct, always.
            let left_branch = {
                let ex = assume(nat_env(), le(&sa, &b))?;
                let k = Term::var("__k");
                let eq = Prop::Eq(sa.clone() + k.clone(), b.clone());
                let h = assume(nat_env(), eq.clone())?;
                let step_eq = step_left(&a, &k, &b, &h)?; // S(a) + S(k) = S(b)
                let witness = exists_intro(nat_env(), 
                    &Prop::Eq(sa.clone() + Term::var("k"), sb.clone()),
                    "k",
                    &Term::Succ(Box::new(k.clone())),
                    &step_eq,
                )?;
                let reached = or_intro_left(nat_env(), &witness, &le(&sb, &sa))?;
                let opened = exists_elim(nat_env(), &ex, "__k", &reached)?;
                imp_intro(nat_env(), &le(&sa, &b), &opened)?
            };

            // `b + j = S(a)`: the right disjunct unless `j` is zero.
            let right_branch = {
                let ex = assume(nat_env(), le(&b, &sa))?;
                let j = Term::var("__j");
                let eq = Prop::Eq(b.clone() + j.clone(), sa.clone());
                let h = assume(nat_env(), eq.clone())?;

                // j = S(j'): `S(b) + j' = S(b + j') = S(a)`.
                let at_succ = {
                    let jj = Term::var("__jj");
                    let outer = succ_of(&j); // exists j'. j = S(j')
                    let ex = assume(nat_env(), outer.clone())?;
                    let assumed = Prop::Eq(j.clone(), Term::Succ(Box::new(jj.clone())));
                    let jz = assume(nat_env(), assumed.clone())?;
                    // `j = S(j')`, so `b + j = b + S(j')`, and `h` says that is `S(a)`.
                    let same = add_congr(nat_env(), &refl(nat_env(), &b)?, &jz)?; // b + j = b + S(j')
                    let b_sjj_is_sa = trans(nat_env(), &sym(nat_env(), &same)?, &h).expect("b + S(j') = S(a)"); // b + S(j') = S(a)
                    let b_jj_is_sa = trans(nat_env(), &sym(nat_env(), &peano::add_succ_at(&b, &jj)?)?, &b_sjj_is_sa).expect("S(b + j') = S(a)"); // S(b + j') = S(a)
                    let b_jj = succ_inj(&b_jj_is_sa)?; // b + j' = a
                    let step_eq = step_right(&b, &jj, &a, &b_jj)?; // S(b) + j' = S(a)
                    let witness = exists_intro(nat_env(), 
                        &Prop::Eq(sb.clone() + Term::var("k"), sa.clone()),
                        "k",
                        &jj,
                        &step_eq,
                    )?;
                    let reached = or_intro_right(nat_env(), &le(&sa, &sb), &witness)?;
                    let carried = and_elim_right(nat_env(), &and_intro(nat_env(), &jz, &reached)?)?;
                    let opened = exists_elim(nat_env(), &ex, "__jj", &carried)?;
                    imp_intro(nat_env(), &outer, &opened)?
                };

                // j = 0: then `b = S(a)` and the left disjunct is `S(a) + S(0) = S(b)`.
                let at_zero = {
                    let assumed = Prop::Eq(j.clone(), zero());
                    let jz = assume(nat_env(), assumed.clone())?;
                    // `j = 0`, so `b + j = b`, and `h` says that is `S(a)`.
                    let same = add_congr(nat_env(), &refl(nat_env(), &b)?, &jz)?; // b + j = b + 0
                    let sa_is_b0 = trans(nat_env(), &sym(nat_env(), &h)?, &same).expect("sa = b + 0"); // S(a) = b + 0
                    let sa_is_b = trans(nat_env(), &sa_is_b0, &peano::add_zero_at(&b)?).expect("sa = b"); // S(a) = b
                    let b_is_sa = sym(nat_env(), &sa_is_b)?; // b = S(a)
                    let sb_is_ssa = succ_congr(nat_env(), &b_is_sa)?; // S(b) = S(S(a))
                    let s0 = Term::Succ(Box::new(zero()));
                    let chain = [
                        succ_add_ax(&a, &s0)?,                            // S(a) + S(0) = S(a + S(0))
                        succ_congr(nat_env(), &peano::add_succ_at(&a, &zero())?)?,   // = S(S(a + 0))
                        succ_congr(nat_env(), &succ_congr(nat_env(), &peano::add_zero_at(&a)?)?)?, // = S(S(a))
                    ];
                    let step_eq = trans(nat_env(), &chain_of(&chain)?, &sym(nat_env(), &sb_is_ssa)?).expect("S(a) + S(0) = S(b)"); // S(a) + S(0) = S(b)
                    let witness = exists_intro(nat_env(), 
                        &Prop::Eq(sa.clone() + Term::var("k"), sb.clone()),
                        "k",
                        &s0,
                        &step_eq,
                    )?;
                    let reached = or_intro_left(nat_env(), &witness, &le(&sb, &sa))?;
                    let carried = and_elim_right(nat_env(), &and_intro(nat_env(), &jz, &reached)?)?;
                    imp_intro(nat_env(), &assumed, &carried)?
                };

                let split = or_elim(nat_env(), &zero_or_succ_at(&j)?, &at_zero, &at_succ)?;
                let opened = exists_elim(nat_env(), &ex, "__j", &split)?;
                imp_intro(nat_env(), &le(&b, &sa), &opened)?
            };

            // The step's conclusion is the inner statement at S(b), not a
            // quantified form: the induction rule quantifies, and quantifying
            // here would have to put the variable back under a binder while the
            // hypothesis still mentions it.
            let split = or_elim(nat_env(), &qh, &left_branch, &right_branch)?;
            // The outer hypothesis is carried through the conjunction: this
            // step does not need it, and the outer rule requires it.
            and_elim_right(nat_env(), &and_intro(nat_env(), &ih, &split)?)?
        };

        let _ = &ih;
        induction(nat_env(), "b", &q, &inner_base, &inner_step)?
    };

    induction(nat_env(), "a", &p, &base, &step)
}

/// `k = 0 or exists j. k = S(j)` at a given term, from the quantified theorem.
fn zero_or_succ_at(k: &Term) -> Result<Thm, Error> {
    all_elim(nat_env(), &zero_or_succ_all()?, k)
}

fn chain_of(steps: &[Thm]) -> Result<Thm, Error> {
    let mut it = steps.iter();
    let mut acc = it.next().ok_or(Error::Shape("chain needs a step"))?.clone();
    for t in it {
        acc = trans(nat_env(), &acc, t)?;
    }
    Ok(acc)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about totality";

/// The theorems about totality, in the order a reader wants them.
///
/// Both were in the tree and in no report until the report gate found them:
/// `zero_or_succ_all` and `le_total` are theorems, so `report()` has to rebuild
/// them like every other theorem, and nothing was doing it.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("zero_or_succ_all", zero_or_succ_all()?),
        ("le_total", le_total()?),
    ])
}
