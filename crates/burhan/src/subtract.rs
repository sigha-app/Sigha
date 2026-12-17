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

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{all_elim, all_intro, assume, exists_elim, exists_intro, imp_elim, imp_intro, sym, trans, zero_add_ax};
use crate::peano;
use crate::recorder::nat_env;

/// `Sub(a, b, c)` is `a = b + c`.
pub fn sub(a: &Term, b: &Term, c: &Term) -> Prop {
    Prop::Eq(a.clone(), b.clone() + c.clone())
}

/// `forall a b k. b + k = a -> exists c. a = b + c`.
///
/// The witness is the `k` the inequality hands over, and the equation is the same
/// one read the other way round.
pub fn sub_exists() -> Result<Thm, Error> {
    let (a, b, k) = (Term::var("a"), Term::var("b"), Term::var("k"));
    let c = Term::var("c");
    let premise = Prop::Eq(b.clone() + k.clone(), a.clone());
    let h = assume(nat_env(), premise.clone())?;
    let eq = sym(nat_env(), &h)?; // a = b + k
    let body = sub(&a, &b, &c);
    let ex = exists_intro(nat_env(), &body, "c", &k, &eq)?;
    let t = imp_intro(nat_env(), &premise, &ex)?;
    let t = all_intro(nat_env(), "k", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall a b c c'. a = b + c -> a = b + c' -> c = c'`.
///
/// The two equations give `b + c = b + c'`, the common `b` is moved to the right of
/// both sums, and `add_cancel` drops it.
pub fn sub_unique() -> Result<Thm, Error> {
    let (a, b, c, c2) = (
        Term::var("a"),
        Term::var("b"),
        Term::var("c"),
        Term::var("c2"),
    );
    let left = sub(&a, &b, &c);
    let right = sub(&a, &b, &c2);
    let h1 = assume(nat_env(), left.clone())?;
    let h2 = assume(nat_env(), right.clone())?;
    let both = trans(nat_env(), &sym(nat_env(), &h1)?, &h2)?; // b + c = b + c2
    // `add_cancel` wants the common term on the right of both sides
    let commuted = trans(nat_env(), 
        &trans(nat_env(), &sym(nat_env(), &peano::add_comm_at(&b, &c)?)?, &both)?, // c + b = b + c2
        &peano::add_comm_at(&b, &c2)?,                       // c + b = c2 + b
    )?;
    let eq = imp_elim(nat_env(), &peano::add_cancel_at(&c, &c2, &b)?, &commuted)?; // c = c2
    let t = imp_intro(nat_env(), &right, &eq)?;
    let t = imp_intro(nat_env(), &left, &t)?;
    let t = all_intro(nat_env(), "c2", &t)?;
    let t = all_intro(nat_env(), "c", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall a. Sub(a, 0, a)`: taking nothing out leaves the whole.
pub const SUB_ZERO: &str =
    "script 1\ngoal: forall a. a = 0 + a\nsteps:\n  intros\n  identity\n";

pub fn sub_zero() -> Result<Thm, Error> {
    crate::kernel::run_script(&crate::kernel::Env::nat(), SUB_ZERO).map_err(Error::Refused)
}

/// `forall a. Sub(a, a, 0)`: taking the whole out leaves nothing.
pub const SUB_SELF: &str =
    "script 1\ngoal: forall a. a = a + 0\nsteps:\n  intros\n  identity\n";

pub fn sub_self() -> Result<Thm, Error> {
    crate::kernel::run_script(&crate::kernel::Env::nat(), SUB_SELF).map_err(Error::Refused)
}

/// `Min(a, b, c)`: `c` is the smaller of the two, written as the one that is below
/// the other.
pub fn min_rel(a: &Term, b: &Term, c: &Term) -> Prop {
    let k = Term::var("k");
    let le = |x: &Term, y: &Term| {
        Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(x.clone() + k.clone(), y.clone())),
        )
    };
    Prop::Or(
        Box::new(Prop::And(
            Box::new(Prop::Eq(c.clone(), a.clone())),
            Box::new(le(a, b)),
        )),
        Box::new(Prop::And(
            Box::new(Prop::Eq(c.clone(), b.clone())),
            Box::new(le(b, a)),
        )),
    )
}

/// `forall a b. exists c. Min(a, b, c)`: two naturals have a smaller one.
///
/// `total::le_total` says one of them is below the other; in each case that one is
/// the witness, and the disjunct it satisfies is the one its own inequality picks.
pub fn min_exists() -> Result<Thm, Error> {
    use crate::kernel::{and_intro, or_elim, or_intro_left, or_intro_right, refl};
    let (a, b) = (Term::var("a"), Term::var("b"));
    let c = Term::var("c");
    let k = Term::var("k");
    let le = |x: &Term, y: &Term| {
        Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(x.clone() + k.clone(), y.clone())),
        )
    };
    let body = min_rel(&a, &b, &c);
    let left = le(&a, &b);
    let right = le(&b, &a);
    let total = all_elim(nat_env(), &all_elim(nat_env(), &crate::total::le_total()?, &a)?, &b)?;

    // `a <= b`: the witness is `a`, and `a = a and a <= b` is the first disjunct
    let branch = |witness: &Term, other: &Term, holds: &Thm, first: bool| -> Result<Thm, Error> {
        let at_witness = crate::kernel::subst_var(&body, "c", witness)?;
        let half = and_intro(nat_env(), &refl(nat_env(), witness)?, holds)?;
        let disjunct = if first {
            or_intro_left(nat_env(), &half, &Prop::And(Box::new(Prop::Eq(witness.clone(), other.clone())), Box::new(le(other, witness))))?
        } else {
            or_intro_right(nat_env(), &Prop::And(Box::new(Prop::Eq(witness.clone(), other.clone())), Box::new(le(other, witness))), &half)?
        };
        let ex = exists_intro(nat_env(), &body, "c", witness, &disjunct)?;
        let _ = at_witness;
        imp_intro(nat_env(), &holds.concl().clone(), &ex)
    };
    let left_branch = branch(&a, &b, &assume(nat_env(), left.clone())?, true)?;
    let right_branch = branch(&b, &a, &assume(nat_env(), right.clone())?, false)?;
    let t = or_elim(nat_env(), &total, &left_branch, &right_branch)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `Max(a, b, c)`: `c` is the larger of the two.
pub fn max_rel(a: &Term, b: &Term, c: &Term) -> Prop {
    let k = Term::var("k");
    let le = |x: &Term, y: &Term| {
        Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(x.clone() + k.clone(), y.clone())),
        )
    };
    Prop::Or(
        Box::new(Prop::And(
            Box::new(Prop::Eq(c.clone(), b.clone())),
            Box::new(le(a, b)),
        )),
        Box::new(Prop::And(
            Box::new(Prop::Eq(c.clone(), a.clone())),
            Box::new(le(b, a)),
        )),
    )
}

/// `forall a b. exists c. Max(a, b, c)`: two naturals have a larger one.
pub fn max_exists() -> Result<Thm, Error> {
    use crate::kernel::{and_intro, or_elim, or_intro_left, or_intro_right, refl};
    let (a, b) = (Term::var("a"), Term::var("b"));
    let c = Term::var("c");
    let k = Term::var("k");
    let le = |x: &Term, y: &Term| {
        Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(x.clone() + k.clone(), y.clone())),
        )
    };
    let body = max_rel(&a, &b, &c);
    let left = le(&a, &b);
    let right = le(&b, &a);
    let total = all_elim(nat_env(), &all_elim(nat_env(), &crate::total::le_total()?, &a)?, &b)?;
    let branch = |witness: &Term, other: &Prop, holds: &Thm, first: bool| -> Result<Thm, Error> {
        let half = and_intro(nat_env(), &refl(nat_env(), witness)?, holds)?;
        let disjunct = if first {
            or_intro_left(nat_env(), &half, other)?
        } else {
            or_intro_right(nat_env(), other, &half)?
        };
        let ex = exists_intro(nat_env(), &body, "c", witness, &disjunct)?;
        imp_intro(nat_env(), &holds.concl().clone(), &ex)
    };
    // `a <= b` puts the larger at `b`, which is the first disjunct of `Max`
    let at_b = Prop::And(
        Box::new(Prop::Eq(b.clone(), a.clone())),
        Box::new(le(&b, &a)),
    );
    let at_a = Prop::And(
        Box::new(Prop::Eq(a.clone(), b.clone())),
        Box::new(le(&a, &b)),
    );
    let left_branch = branch(&b, &at_b, &assume(nat_env(), left.clone())?, true)?;
    let right_branch = branch(&a, &at_a, &assume(nat_env(), right.clone())?, false)?;
    let t = or_elim(nat_env(), &total, &left_branch, &right_branch)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `Abs(a, b, c)`: `c` is the distance between the two, which is `a - b` one way or
/// `b - a` the other.
pub fn abs_rel(a: &Term, b: &Term, c: &Term) -> Prop {
    Prop::Or(
        Box::new(sub(a, b, c)),
        Box::new(sub(b, a, c)),
    )
}

/// `forall a b. exists c. Abs(a, b, c)`: two naturals have a distance.
///
/// `total::le_total` gives one of the two inequalities, and its witness `k` is the
/// distance: if `a + k = b` then `b = a + k`, which is the second disjunct, and if
/// `b + k = a` then `a = b + k`, which is the first.
pub fn abs_exists() -> Result<Thm, Error> {
    use crate::kernel::{or_elim, or_intro_left, or_intro_right};
    let (a, b) = (Term::var("a"), Term::var("b"));
    let c = Term::var("c");
    let k = Term::var("k");
    let le = |x: &Term, y: &Term| {
        Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(x.clone() + k.clone(), y.clone())),
        )
    };
    let body = abs_rel(&a, &b, &c);
    let left = le(&a, &b);
    let right = le(&b, &a);
    let total = all_elim(nat_env(), &all_elim(nat_env(), &crate::total::le_total()?, &a)?, &b)?;

    // inside a branch: the witness is the `k` the inequality carries
    let branch = |hyp: &Prop, first: bool| -> Result<Thm, Error> {
        let h = assume(nat_env(), hyp.clone())?;
        let fresh = Term::var("__d");
        let inner = match hyp {
            Prop::Exists(_, body) => (**body).clone(),
            _ => return Err(Error::Shape("abs_exists: the case is not an existential")),
        };
        let at_fresh = crate::kernel::subst_var(&inner, "k", &fresh)?;
        let assumed = assume(nat_env(), at_fresh.clone())?; // `x + __d = y`
        let eq = sym(nat_env(), &assumed)?; // `y = x + __d`
        let disjunct = if first {
            or_intro_left(nat_env(), &eq, &sub(&b, &a, &fresh))?
        } else {
            or_intro_right(nat_env(), &sub(&a, &b, &fresh), &eq)?
        };
        let ex = exists_intro(nat_env(), &body, "c", &fresh, &disjunct)?;
        let out = exists_elim(nat_env(), &h, "__d", &ex)?;
        imp_intro(nat_env(), hyp, &out)
    };
    let left_branch = branch(&left, false)?; // a + k = b  ->  b = a + k  (second disjunct)
    let right_branch = branch(&right, true)?; // b + k = a  ->  a = b + k  (first disjunct)
    let t = or_elim(nat_env(), &total, &left_branch, &right_branch)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about subtraction";

/// The two theorems, for the catalogue.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("sub_exists", sub_exists()?),
        ("sub_unique", sub_unique()?),
        ("sub_zero", sub_zero()?),
        ("sub_self", sub_self()?),
        ("min_exists", min_exists()?),
        ("max_exists", max_exists()?),
        ("abs_exists", abs_exists()?),
    ])
}
