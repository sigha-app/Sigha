//! The first layer of the tropical algebra: `min` as a relation, and what it does.
//!
//! `subtract::min_rel(a, b, m)` says `m` is the smaller of `a` and `b`, and it
//! says it as a disjunction over the kernel's own `Eq` and `+`: `m = a` together
//! with `a <= b`, or `m = b` together with `b <= a`. So `min` is not a function
//! here and there is no `min(a, b)` term to write: a lemma about the smaller of
//! two numbers is a statement with a `Min(_, _, _)` premise, and the premise is
//! what hands the proof its two cases.
//!
//! That shape is why nothing here adds a rule. `min_exists` already says every
//! pair has a smaller one, and every theorem below is the disjunction it returns
//! read one way or the other, so the whole module is `or_elim` over premises the
//! caller supplies.
//!
//! `<=` is spelled the way `min_rel` spells it - `exists k. x + k = y`, an
//! existential over the kernel's `Eq` - and not the kernel's own `Prop::Le`,
//! which carries its witness as a field. The two are different propositions, and
//! the one inside `Min` is the existential, so the inequalities this module
//! hands back are the ones a `Min` premise can be built from.
//!
//! What is here, in the order a tropical algebra needs it:
//!
//! - `min_is_the_least`: the smaller of two numbers is below both of them.
//! - `add_distributes_over_min`: adding a number to the choice adds it to the
//!   answer, which is what makes `min` a semiring operation rather than a
//!   relation with nothing under it.
//! - `min_assoc`: the choice is associative, so `min(a, min(b, c))` and
//!   `min(min(a, b), c)` are the same number. This is the one that has to split
//!   on which of the three is smallest, and it does it with the equalities the
//!   three `Min` premises already carry rather than with `total::le_total`.
//!
//! Every proof is written out: `or_elim` for the cases, `le_trans`,
//! `le_antisym` and the two congruences for the arithmetic. Nothing goes through
//! `prove`, so no theorem here is prover-backed.

use crate::kernel::{
    add_congr, all_intro, and_elim_left, and_elim_right, and_intro, assume,
    exists_elim, exists_intro, imp_elim, imp_intro, or_elim, or_intro_left, or_intro_right, refl,
    subst, sym, Error, Expr, Prop, Thm,
};
use crate::peano::{self, chain};
use crate::subtract::{max_rel, min_rel};

// ---------------------------------------------------------------------------
// `<=`, spelled the way `min_rel` spells it.

/// The witness name `min_rel` binds its inequality with.
fn k() -> Expr {
    Expr::var("k")
}

/// `x + k = y`, the body of `x <= y`.
fn le_body(x: &Expr, y: &Expr) -> Prop {
    Prop::Eq(x.clone() + k(), y.clone())
}

/// `x <= y`: some `k` makes `x + k = y`.
fn le(x: &Expr, y: &Expr) -> Prop {
    Prop::Exists("k".to_string(), Box::new(le_body(x, y)))
}

/// The two terms of an inequality, read back from the existential stating it.
fn le_terms(t: &Thm) -> Result<(Expr, Expr), Error> {
    let body = match t.concl() {
        Prop::Exists(_, body) => body,
        _ => return Err(Error::Shape("le_terms: not an inequality")),
    };
    match &**body {
        Prop::Eq(Expr::Add(x, _), y) => Ok(((**x).clone(), y.clone())),
        _ => Err(Error::Shape("le_terms: not an inequality")),
    }
}

/// `x <= y` and `y <= z`  |-  `x <= z`, witnesses added.
pub fn le_trans(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (x, y) = le_terms(t1)?;
    let (y_again, z) = le_terms(t2)?;
    if y != y_again {
        return Err(Error::Mismatch("le_trans: the middle terms differ"));
    }
    let (fk, fj) = (Expr::var("__k"), Expr::var("__j"));
    let h1 = assume(subst(&le_body(&x, &y), "k", &fk)?)?; // x + k = y
    let h2 = assume(subst(&le_body(&y, &z), "k", &fj)?)?; // y + j = z
    let step = chain(&[
        sym(&peano::add_assoc_at(&x, &fk, &fj)?)?, // x + (k + j) = (x + k) + j
        add_congr(&h1, &refl(&fj)?)?,              // (x + k) + j = y + j
        h2,                                        // y + j = z
    ])?;
    let sum = fk.clone() + fj.clone();
    let out = exists_intro(&le_body(&x, &z), "k", &sum, &step)?;
    let out = exists_elim(t2, "__j", &out)?;
    exists_elim(t1, "__k", &out)
}

/// `x' = x` and `x <= y`  |-  `x' <= y`, same witness.
pub fn le_of_eq_left(eq: &Thm, t: &Thm) -> Result<Thm, Error> {
    let (x, y) = le_terms(t)?;
    let x2 = match eq.concl() {
        Prop::Eq(l, r) if *r == x => l.clone(),
        _ => {
            return Err(Error::Mismatch(
                "le_of_eq_left: the equation does not end at the left term",
            ))
        }
    };
    let fresh = Expr::var("__k");
    let h = assume(subst(&le_body(&x, &y), "k", &fresh)?)?; // x + __k = y
    let step = chain(&[
        add_congr(eq, &refl(&fresh)?)?, // x' + __k = x + __k
        h,                              // x + __k = y
    ])?;
    let out = exists_intro(&le_body(&x2, &y), "k", &fresh, &step)?;
    exists_elim(t, "__k", &out)
}

/// `x <= y` and `y = y'`  |-  `x <= y'`, same witness.
pub fn le_of_eq_right(t: &Thm, eq: &Thm) -> Result<Thm, Error> {
    let (x, y) = le_terms(t)?;
    let y2 = match eq.concl() {
        Prop::Eq(l, r) if *l == y => r.clone(),
        _ => {
            return Err(Error::Mismatch(
                "le_of_eq_right: the equation does not start at the right term",
            ))
        }
    };
    let fresh = Expr::var("__k");
    let h = assume(subst(&le_body(&x, &y), "k", &fresh)?)?; // x + __k = y
    let step = chain(&[h, eq.clone()])?;                    // x + __k = y'
    let out = exists_intro(&le_body(&x, &y2), "k", &fresh, &step)?;
    exists_elim(t, "__k", &out)
}

/// `x <= y`  |-  `a + x <= a + y`, same witness.
pub fn add_le_left(t: &Thm, a: &Expr) -> Result<Thm, Error> {
    let (x, y) = le_terms(t)?;
    let fresh = Expr::var("__k");
    let h = assume(subst(&le_body(&x, &y), "k", &fresh)?)?; // x + __k = y
    let step = chain(&[
        peano::add_assoc_at(a, &x, &fresh)?, // (a + x) + __k = a + (x + __k)
        add_congr(&refl(a)?, &h)?,           // a + (x + __k) = a + y
    ])?;
    let (ax, ay) = (a.clone() + x, a.clone() + y);
    let out = exists_intro(&le_body(&ax, &ay), "k", &fresh, &step)?;
    exists_elim(t, "__k", &out)
}

/// `x <= y` and `y <= x`  |-  `x = y`.
///
/// The two witnesses are in hand, so nothing is chosen: `x + k = y` and
/// `y + j = x` give `(x + k) + j = x`, `add_assoc` turns the left side into
/// `x + (k + j)`, and `add_cancel` drops the `x`, leaving `k + j = 0`.
/// `zero_sum` says a sum is zero only when both are, so `k = 0` and the first
/// equation reads `x = y`.
pub fn le_antisym(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (x, y) = le_terms(t1)?;
    let (y_again, x_again) = le_terms(t2)?;
    if x != x_again || y != y_again {
        return Err(Error::Mismatch(
            "le_antisym: the two inequalities are not x <= y and y <= x",
        ));
    }
    let (fk, fj) = (Expr::var("__k"), Expr::var("__j"));
    let h1 = assume(subst(&le_body(&x, &y), "k", &fk)?)?; // x + k = y
    let h2 = assume(subst(&le_body(&y, &x), "k", &fj)?)?; // y + j = x
    let zero = Expr::lit(0);

    let down = chain(&[
        add_congr(&h1, &refl(&fj)?)?, // (x + k) + j = y + j
        h2,                           // y + j = x
    ])?; // (x + k) + j = x
    let sum_is_x = chain(&[sym(&peano::add_assoc_at(&x, &fk, &fj)?)?, down])?; // x + (k + j) = x

    let kj = fk.clone() + fj.clone();
    // `add_cancel` cancels the term on the right, so the sum moves behind `x`
    // before it can be used, and `x` has to read as `0 + x` on the other side.
    let on_the_right = chain(&[
        sym(&peano::add_comm_at(&x, &kj)?)?, // (k + j) + x = x + (k + j)
        sum_is_x,                            // x + (k + j) = x
        sym(&peano::add_zero_at(&x)?)?,      // x = x + 0
        peano::add_comm_at(&x, &zero)?,      // x + 0 = 0 + x
    ])?; // (k + j) + x = 0 + x
    let kj_is_zero = imp_elim(&peano::add_cancel_at(&kj, &zero, &x)?, &on_the_right)?;
    let k_is_zero = imp_elim(&peano::zero_sum_at(&fk, &fj)?, &kj_is_zero)?;

    let with_zero = add_congr(&refl(&x)?, &k_is_zero)?; // x + k = x + 0
    let x_plus_zero = chain(&[sym(&with_zero)?, h1])?;  // x + 0 = x + k = y
    let eq = chain(&[sym(&peano::add_zero_at(&x)?)?, x_plus_zero])?; // x = y
    let out = exists_elim(t2, "__j", &eq)?;
    exists_elim(t1, "__k", &out)
}

// ---------------------------------------------------------------------------
// The three theorems.

/// `forall a b m. Min(a, b, m) -> m <= a and m <= b`.
///
/// Each disjunct of the premise already names which of the two `m` is, so the
/// proof is two branches and neither of them has to decide anything: in the
/// branch that says `m = a`, the inequality `m <= a` is that equation with a
/// zero witness and `m <= b` is the premise's own `a <= b` moved across the
/// equation.
pub fn min_is_the_least() -> Result<Thm, Error> {
    let (a, b, m) = (Expr::var("a"), Expr::var("b"), Expr::var("m"));
    let premise = min_rel(&a, &b, &m);
    let hyp = assume(premise.clone())?;

    // the two disjuncts of `Min(a, b, m)`, as `min_rel` writes them
    let left = Prop::And(
        Box::new(Prop::Eq(m.clone(), a.clone())),
        Box::new(le(&a, &b)),
    );
    let right = Prop::And(
        Box::new(Prop::Eq(m.clone(), b.clone())),
        Box::new(le(&b, &a)),
    );

    let branch = |disjunct: &Prop, m_is: &Expr, _other_below: &Expr, first: bool| -> Result<Thm, Error> {
        let h = assume(disjunct.clone())?;
        let eq = and_elim_left(&h)?; // m = m_is
        let other = and_elim_right(&h)?; // m_is <= other_below
        // `m <= m_is`, witness zero: `m + 0 = m = m_is`
        let here = exists_intro(
            &le_body(&m, m_is),
            "k",
            &Expr::lit(0),
            &chain(&[peano::add_zero_at(&m)?, eq.clone()])?,
        )?;
        // `m <= other_below`: the premise's inequality moved across `m = m_is`
        let there = le_of_eq_left(&eq, &other)?;
        let both = if first {
            and_intro(&here, &there)? // m <= a and m <= b
        } else {
            and_intro(&there, &here)? // m <= a and m <= b
        };
        imp_intro(disjunct, &both)
    };

    let left_branch = branch(&left, &a, &b, true)?;
    let right_branch = branch(&right, &b, &a, false)?;
    let t = or_elim(&hyp, &left_branch, &right_branch)?;
    let t = imp_intro(&premise, &t)?;
    let t = all_intro("m", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b c m. Min(b, c, m) -> Min(a + b, a + c, a + m)`.
///
/// Adding `a` to both sides of a choice adds it to the answer: the disjunct that
/// says `m = b` becomes the disjunct that says `a + m = a + b`, and the
/// inequality `b <= c` becomes `a + b <= a + c` with the same witness, because
/// `(a + b) + k = a + (b + k)`.
pub fn add_distributes_over_min() -> Result<Thm, Error> {
    let (a, b, c, m) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("c"),
        Expr::var("m"),
    );
    let premise = min_rel(&b, &c, &m);
    let hyp = assume(premise.clone())?;

    let (ab, ac, am) = (
        a.clone() + b.clone(),
        a.clone() + c.clone(),
        a.clone() + m.clone(),
    );
    // the two disjuncts of `Min(b, c, m)`, which are the cases
    let m_is_b = Prop::And(
        Box::new(Prop::Eq(m.clone(), b.clone())),
        Box::new(le(&b, &c)),
    );
    let m_is_c = Prop::And(
        Box::new(Prop::Eq(m.clone(), c.clone())),
        Box::new(le(&c, &b)),
    );
    // and the two of `Min(a + b, a + c, a + m)`: the left says the answer is
    // `a + b`, the right says it is `a + c`.
    let answer_is_ab = Prop::And(
        Box::new(Prop::Eq(am.clone(), ab.clone())),
        Box::new(le(&ab, &ac)),
    );
    let answer_is_ac = Prop::And(
        Box::new(Prop::Eq(am.clone(), ac.clone())),
        Box::new(le(&ac, &ab)),
    );

    let left_branch = {
        let h = assume(m_is_b.clone())?;
        let eq = and_elim_left(&h)?; // m = b
        let below = and_elim_right(&h)?; // b <= c
        let here = add_congr(&refl(&a)?, &eq)?; // a + m = a + b
        let there = add_le_left(&below, &a)?; // a + b <= a + c
        let half = and_intro(&here, &there)?;
        let disjunct = or_intro_left(&half, &answer_is_ac)?;
        imp_intro(&m_is_b, &disjunct)?
    };
    let right_branch = {
        let h = assume(m_is_c.clone())?;
        let eq = and_elim_left(&h)?; // m = c
        let below = and_elim_right(&h)?; // c <= b
        let here = add_congr(&refl(&a)?, &eq)?; // a + m = a + c
        let there = add_le_left(&below, &a)?; // a + c <= a + b
        let half = and_intro(&here, &there)?;
        let disjunct = or_intro_right(&answer_is_ab, &half)?;
        imp_intro(&m_is_c, &disjunct)?
    };

    let t = or_elim(&hyp, &left_branch, &right_branch)?;
    let t = imp_intro(&premise, &t)?;
    let t = all_intro("m", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b c n p q. Min(b, c, n) -> Min(a, n, p) -> Min(a, b, q) ->
/// Min(q, c, p)`.
///
/// The choice is associative. Each `Min` premise is a disjunction that names its
/// answer, so the proof is the eight cases those three premises open and nothing
/// else - no `le_total`, because the premises already say which of each pair is
/// the smaller one. In every case the goal is settled by one of two facts: the
/// two answers are the same number, or the answer on the left is the third
/// number, and the inequalities the premises carry are what says which.
pub fn min_assoc() -> Result<Thm, Error> {
    let (a, b, c) = (Expr::var("a"), Expr::var("b"), Expr::var("c"));
    let (n, p, q) = (Expr::var("n"), Expr::var("p"), Expr::var("q"));

    let p1 = min_rel(&b, &c, &n);
    let p2 = min_rel(&a, &n, &p);
    let p3 = min_rel(&a, &b, &q);
    let h1 = assume(p1.clone())?;
    let h2 = assume(p2.clone())?;
    let h3 = assume(p3.clone())?;

    // the disjuncts of the three premises, in the order `min_rel` writes them
    let n_is_b = Prop::And(
        Box::new(Prop::Eq(n.clone(), b.clone())),
        Box::new(le(&b, &c)),
    );
    let n_is_c = Prop::And(
        Box::new(Prop::Eq(n.clone(), c.clone())),
        Box::new(le(&c, &b)),
    );
    let p_is_a = Prop::And(
        Box::new(Prop::Eq(p.clone(), a.clone())),
        Box::new(le(&a, &n)),
    );
    let p_is_n = Prop::And(
        Box::new(Prop::Eq(p.clone(), n.clone())),
        Box::new(le(&n, &a)),
    );
    let q_is_a = Prop::And(
        Box::new(Prop::Eq(q.clone(), a.clone())),
        Box::new(le(&a, &b)),
    );
    let q_is_b = Prop::And(
        Box::new(Prop::Eq(q.clone(), b.clone())),
        Box::new(le(&b, &a)),
    );

    // One case: which of each pair the premise says is smaller, and the goal it
    // leaves. The three assumptions are discharged by the callers.
    let case = |n_is: &Prop, p_is: &Prop, q_is: &Prop| -> Result<Thm, Error> {
        let hn = assume(n_is.clone())?;
        let hp = assume(p_is.clone())?;
        let hq = assume(q_is.clone())?;
        let eq_n = and_elim_left(&hn)?; // n = b or n = c
        let le_n = and_elim_right(&hn)?; // b <= c or c <= b
        let eq_p = and_elim_left(&hp)?; // p = a or p = n
        let le_p = and_elim_right(&hp)?; // a <= n or n <= a
        let eq_q = and_elim_left(&hq)?; // q = a or q = b
        let le_q = and_elim_right(&hq)?; // a <= b or b <= a

        let (first, second) = (n_is == &n_is_b, p_is == &p_is_a);
        let q_is_the_first = q_is == &q_is_a;
        match (first, second, q_is_the_first) {
            // n = b, p = a, q = a: both answers are `a`, and `a <= b <= c`.
            (true, true, true) => {
                let p_eq_q = chain(&[eq_p, sym(&eq_q)?])?; // p = a = q
                let a_le_c = le_trans(&le_q, &le_n)?; // a <= b <= c
                let q_le_c = le_of_eq_left(&eq_q, &a_le_c)?; // q <= c
                min_left(&p, &q, &c, &p_eq_q, &q_le_c)
            }
            // n = b, p = a, q = b: `a <= b` twice, so `a = b` and `p = q`.
            (true, true, false) => {
                let a_le_b = le_of_eq_right(&le_p, &eq_n)?; // a <= n = b
                let a_eq_b = le_antisym(&a_le_b, &le_q)?;
                let p_eq_q = chain(&[eq_p, a_eq_b, sym(&eq_q)?])?; // p = a = b = q
                let q_le_c = le_of_eq_left(&eq_q, &le_n)?; // q = b <= c
                min_left(&p, &q, &c, &p_eq_q, &q_le_c)
            }
            // n = b, p = n, q = a: `b <= a` from the premise and `a <= b` from
            // the third, so the answer is `a` either way.
            (true, false, true) => {
                let b_le_a = le_of_eq_left(&sym(&eq_n)?, &le_p)?; // n = b, n <= a
                let a_eq_b = le_antisym(&le_q, &b_le_a)?;
                let p_eq_q = chain(&[eq_p, eq_n, sym(&a_eq_b)?, sym(&eq_q)?])?; // p = n = b = a = q
                let a_le_c = le_trans(&le_q, &le_n)?;
                let q_le_c = le_of_eq_left(&eq_q, &a_le_c)?;
                min_left(&p, &q, &c, &p_eq_q, &q_le_c)
            }
            // n = b, p = n, q = b: the answer is `b` on both sides.
            (true, false, false) => {
                let p_eq_q = chain(&[eq_p, eq_n, sym(&eq_q)?])?; // p = n = b = q
                let q_le_c = le_of_eq_left(&eq_q, &le_n)?;
                min_left(&p, &q, &c, &p_eq_q, &q_le_c)
            }
            // n = c, p = a, q = a: both answers are `a`, and `a <= n = c`.
            (false, true, true) => {
                let p_eq_q = chain(&[eq_p, sym(&eq_q)?])?;
                let a_le_c = le_of_eq_right(&le_p, &eq_n)?; // a <= n = c
                let q_le_c = le_of_eq_left(&eq_q, &a_le_c)?;
                min_left(&p, &q, &c, &p_eq_q, &q_le_c)
            }
            // n = c, p = a, q = b: `a <= c` and `c <= b <= a`, so the answer is
            // `c`, which is `p`.
            (false, true, false) => {
                let a_le_c = le_of_eq_right(&le_p, &eq_n)?; // a <= n = c
                let c_le_a = le_trans(&le_n, &le_q)?; // c <= b <= a
                let a_eq_c = le_antisym(&a_le_c, &c_le_a)?;
                let p_eq_c = chain(&[eq_p, a_eq_c])?; // p = a = c
                let c_le_q = le_of_eq_right(&le_n, &sym(&eq_q)?)?; // c <= b = q
                min_right(&p, &q, &c, &p_eq_c, &c_le_q)
            }
            // n = c, p = n, q = a: the answer is `c`, which is `p`.
            (false, false, true) => {
                let p_eq_c = chain(&[eq_p, eq_n.clone()])?; // p = n = c
                let c_le_a = le_of_eq_left(&sym(&eq_n)?, &le_p)?; // n = c, n <= a
                let c_le_q = le_of_eq_right(&c_le_a, &sym(&eq_q)?)?; // c <= a = q
                min_right(&p, &q, &c, &p_eq_c, &c_le_q)
            }
            // n = c, p = n, q = b: the answer is `c` on both sides.
            (false, false, false) => {
                let p_eq_c = chain(&[eq_p, eq_n])?; // p = n = c
                let c_le_q = le_of_eq_right(&le_n, &sym(&eq_q)?)?; // c <= b = q
                min_right(&p, &q, &c, &p_eq_c, &c_le_q)
            }
        }
    };

    // `or_elim` on the third premise inside each case of the other two.
    let inner = |n_is: &Prop, p_is: &Prop| -> Result<Thm, Error> {
        let left = imp_intro(&q_is_a, &case(n_is, p_is, &q_is_a)?)?;
        let right = imp_intro(&q_is_b, &case(n_is, p_is, &q_is_b)?)?;
        or_elim(&h3, &left, &right)
    };
    let middle = |n_is: &Prop| -> Result<Thm, Error> {
        let left = imp_intro(&p_is_a, &inner(n_is, &p_is_a)?)?;
        let right = imp_intro(&p_is_n, &inner(n_is, &p_is_n)?)?;
        or_elim(&h2, &left, &right)
    };
    let left = imp_intro(&n_is_b, &middle(&n_is_b)?)?;
    let right = imp_intro(&n_is_c, &middle(&n_is_c)?)?;
    let t = or_elim(&h1, &left, &right)?;

    let t = imp_intro(&p3, &t)?;
    let t = imp_intro(&p2, &t)?;
    let t = imp_intro(&p1, &t)?;
    let t = all_intro("q", &t)?;
    let t = all_intro("p", &t)?;
    let t = all_intro("n", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `p = q` and `q <= c`  |-  `Min(q, c, p)`, through its first disjunct.
pub fn min_left(p: &Expr, q: &Expr, c: &Expr, p_eq_q: &Thm, q_le_c: &Thm) -> Result<Thm, Error> {
    let half = and_intro(p_eq_q, q_le_c)?;
    let other = Prop::And(
        Box::new(Prop::Eq(p.clone(), c.clone())),
        Box::new(le(c, q)),
    );
    or_intro_left(&half, &other)
}

/// `p = c` and `c <= q`  |-  `Min(q, c, p)`, through its second disjunct.
pub fn min_right(p: &Expr, q: &Expr, c: &Expr, p_eq_c: &Thm, c_le_q: &Thm) -> Result<Thm, Error> {
    let half = and_intro(p_eq_c, c_le_q)?;
    let other = Prop::And(
        Box::new(Prop::Eq(p.clone(), q.clone())),
        Box::new(le(q, c)),
    );
    or_intro_right(&other, &half)
}

// ---------------------------------------------------------------------------
// The other half of the choice: `max`, and the laws it has.
//
// `subtract::max_rel` is already there, and `max_exists` with it; what the layer
// did not have is the laws a reader needs to use it. They are the four below, and
// each is the `min` proof above with the disjuncts read the other way round -
// `max_rel` writes them in the order `m = b` then `m = a`, which is what makes the
// swap a swap and not a copy.

/// `Max(a, b, m) -> a <= m and b <= m`: the greater of two is above both.
pub fn max_is_the_greatest() -> Result<Thm, Error> {
    let (a, b, m) = (Expr::var("a"), Expr::var("b"), Expr::var("m"));
    let premise = max_rel(&a, &b, &m);
    let hyp = assume(premise.clone())?;

    // the two disjuncts of `Max(a, b, m)`, in the order `max_rel` writes them
    let m_is_b = Prop::And(
        Box::new(Prop::Eq(m.clone(), b.clone())),
        Box::new(le(&a, &b)),
    );
    let m_is_a = Prop::And(
        Box::new(Prop::Eq(m.clone(), a.clone())),
        Box::new(le(&b, &a)),
    );

    let branch =
        |disjunct: &Prop, m_is: &Expr, _other: &Expr, m_is_first: bool| -> Result<Thm, Error> {
            let h = assume(disjunct.clone())?;
            let eq = and_elim_left(&h)?; // m = m_is
            let other_below = and_elim_right(&h)?; // other <= m_is
                                                   // `m_is <= m`, witness zero: `m_is + 0 = m_is = m`
            let here = exists_intro(
                &le_body(m_is, &m),
                "k",
                &Expr::lit(0),
                &chain(&[peano::add_zero_at(m_is)?, sym(&eq)?])?,
            )?;
            // `other <= m`: the premise's inequality moved across `m = m_is`
            let there = le_of_eq_right(&other_below, &sym(&eq)?)?;
            let both = if m_is_first {
                and_intro(&here, &there)? // m is a: (a <= m) and (b <= m)
            } else {
                and_intro(&there, &here)? // m is b: (a <= m) and (b <= m)
            };
            imp_intro(disjunct, &both)
        };

    let left_branch = branch(&m_is_b, &b, &a, false)?;
    let right_branch = branch(&m_is_a, &a, &b, true)?;
    let t = or_elim(&hyp, &left_branch, &right_branch)?;
    let t = imp_intro(&premise, &t)?;
    let t = all_intro("m", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b c m. Max(b, c, m) -> Max(a + b, a + c, a + m)`.
pub fn add_distributes_over_max() -> Result<Thm, Error> {
    let (a, b, c, m) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("c"),
        Expr::var("m"),
    );
    let premise = max_rel(&b, &c, &m);
    let hyp = assume(premise.clone())?;
    let (ab, ac, am) = (
        a.clone() + b.clone(),
        a.clone() + c.clone(),
        a.clone() + m.clone(),
    );

    let m_is_c = Prop::And(
        Box::new(Prop::Eq(m.clone(), c.clone())),
        Box::new(le(&b, &c)),
    );
    let m_is_b = Prop::And(
        Box::new(Prop::Eq(m.clone(), b.clone())),
        Box::new(le(&c, &b)),
    );
    // the two disjuncts of `Max(a + b, a + c, a + m)`
    let answer_is_ac = Prop::And(
        Box::new(Prop::Eq(am.clone(), ac.clone())),
        Box::new(le(&ab, &ac)),
    );
    let answer_is_ab = Prop::And(
        Box::new(Prop::Eq(am.clone(), ab.clone())),
        Box::new(le(&ac, &ab)),
    );

    let left_branch = {
        let h = assume(m_is_b.clone())?;
        let eq = and_elim_left(&h)?; // m = b
        let below = and_elim_right(&h)?; // c <= b
        let here = add_congr(&refl(&a)?, &eq)?; // a + m = a + b
        let there = add_le_left(&below, &a)?; // a + c <= a + b
        let half = and_intro(&here, &there)?;
        let disjunct = or_intro_right(&answer_is_ac, &half)?;
        imp_intro(&m_is_b, &disjunct)?
    };
    let right_branch = {
        let h = assume(m_is_c.clone())?;
        let eq = and_elim_left(&h)?; // m = c
        let below = and_elim_right(&h)?; // b <= c
        let here = add_congr(&refl(&a)?, &eq)?; // a + m = a + c
        let there = add_le_left(&below, &a)?; // a + b <= a + c
        let half = and_intro(&here, &there)?;
        let disjunct = or_intro_left(&half, &answer_is_ab)?;
        imp_intro(&m_is_c, &disjunct)?
    };

    let t = or_elim(&hyp, &right_branch, &left_branch)?;
    let t = imp_intro(&premise, &t)?;
    let t = all_intro("m", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall x. Max(x, x, x)`: two equal numbers have that number as their larger.
///
/// The left disjunct of `max_rel` is `m = b` and `a <= b`, and at `x, x, x` both
/// halves are `x = x` and `x <= x` with a zero witness.
pub fn max_of_equal_terms() -> Result<Thm, Error> {
    let x = Expr::var("x");
    let self_le = exists_intro(&le_body(&x, &x), "k", &Expr::lit(0), &peano::add_zero_at(&x)?)?;
    let half = and_intro(&refl(&x)?, &self_le)?;
    let right = Prop::And(
        Box::new(Prop::Eq(x.clone(), x.clone())),
        Box::new(le(&x, &x)),
    );
    let t = or_intro_left(&half, &right)?;
    all_intro("x", &t)
}

/// `forall a b m. Max(a, b, m) -> m <= a + b`: the choice never exceeds the sum.
///
/// This is the one law that says what a tropical sum costs: the greater of two is
/// at most their sum, so a tropical sum of `n` terms is at most the ordinary sum
/// and is exactly one of them. Nothing here is a metric statement - it is the
/// arithmetic of `max`, and it is all the tropical reading of an area can be.
pub fn max_is_at_most_the_sum() -> Result<Thm, Error> {
    let (a, b, m) = (Expr::var("a"), Expr::var("b"), Expr::var("m"));
    let premise = max_rel(&a, &b, &m);
    let hyp = assume(premise.clone())?;
    let total = a.clone() + b.clone();

    let m_is_b = Prop::And(
        Box::new(Prop::Eq(m.clone(), b.clone())),
        Box::new(le(&a, &b)),
    );
    let m_is_a = Prop::And(
        Box::new(Prop::Eq(m.clone(), a.clone())),
        Box::new(le(&b, &a)),
    );

    // m = b: `b <= a + b`, witness `a`, because `b + a = a + b`
    let left_branch = {
        let h = assume(m_is_b.clone())?;
        let eq = and_elim_left(&h)?; // m = b
        let at_b = exists_intro(&le_body(&b, &total), "k", &a, &peano::add_comm_at(&b, &a)?)?;
        let moved = le_of_eq_left(&eq, &at_b)?; // m <= a + b
        imp_intro(&m_is_b, &moved)?
    };
    // m = a: `a <= a + b`, witness `b`, which is the equation itself
    let right_branch = {
        let h = assume(m_is_a.clone())?;
        let eq = and_elim_left(&h)?; // m = a
        let at_a = exists_intro(&le_body(&a, &total), "k", &b, &refl(&total)?)?;
        let moved = le_of_eq_left(&eq, &at_a)?;
        imp_intro(&m_is_a, &moved)?
    };

    let t = or_elim(&hyp, &left_branch, &right_branch)?;
    let t = imp_intro(&premise, &t)?;
    let t = all_intro("m", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// The list this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("min_is_the_least", min_is_the_least()?),
        ("add_distributes_over_min", add_distributes_over_min()?),
        ("min_assoc", min_assoc()?),
        ("max_is_the_greatest", max_is_the_greatest()?),
        ("add_distributes_over_max", add_distributes_over_max()?),
        ("max_of_equal_terms", max_of_equal_terms()?),
        ("max_is_at_most_the_sum", max_is_at_most_the_sum()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Peel the binders off a closed theorem and hand back what it states.
    fn under_binders(t: &Thm, count: usize) -> Prop {
        let mut current = t.concl().clone();
        for _ in 0..count {
            current = match current {
                Prop::All(_, next) => *next,
                other => panic!("expected a binder, found {other:?}"),
            };
        }
        current
    }

    #[test]
    fn the_max_laws_cost() {
        let cases: Vec<(&str, Result<Thm, Error>)> = vec![
            ("max_is_the_greatest", max_is_the_greatest()),
            ("add_distributes_over_max", add_distributes_over_max()),
            ("max_of_equal_terms", max_of_equal_terms()),
            ("max_is_at_most_the_sum", max_is_at_most_the_sum()),
        ];
        for (name, t) in cases {
            match t {
                Ok(t) => println!("{name}: steps={} hyps={}", t.steps(), t.hyps().len()),
                Err(e) => println!("{name}: ERR {e:?}"),
            }
        }
    }

    /// `Min(a, b, m) -> m <= a and m <= b`, and nothing assumed.
    #[test]
    fn the_smaller_of_two_is_below_both() {
        let t = min_is_the_least().expect("min_is_the_least builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "the premise is discharged");
        let (a, b, m) = (Expr::var("a"), Expr::var("b"), Expr::var("m"));
        let want = Prop::Imp(
            Box::new(min_rel(&a, &b, &m)),
            Box::new(Prop::And(Box::new(le(&m, &a)), Box::new(le(&m, &b)))),
        );
        assert_eq!(under_binders(&t, 3), want);
    }

    /// `Min(b, c, m) -> Min(a + b, a + c, a + m)`, and nothing assumed.
    #[test]
    fn adding_a_number_carries_across_the_choice() {
        let t = add_distributes_over_min().expect("add_distributes_over_min builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "the premise is discharged");
        let (a, b, c, m) = (
            Expr::var("a"),
            Expr::var("b"),
            Expr::var("c"),
            Expr::var("m"),
        );
        let (ab, ac, am) = (
            a.clone() + b.clone(),
            a.clone() + c.clone(),
            a.clone() + m.clone(),
        );
        let want = Prop::Imp(
            Box::new(min_rel(&b, &c, &m)),
            Box::new(min_rel(&ab, &ac, &am)),
        );
        assert_eq!(under_binders(&t, 4), want);
    }

    /// `Min(b, c, n) -> Min(a, n, p) -> Min(a, b, q) -> Min(q, c, p)`, closed.
    #[test]
    fn the_choice_is_associative() {
        let t = min_assoc().expect("min_assoc builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "the three premises are discharged");
        let (a, b, c) = (Expr::var("a"), Expr::var("b"), Expr::var("c"));
        let (n, p, q) = (Expr::var("n"), Expr::var("p"), Expr::var("q"));
        let want = Prop::Imp(
            Box::new(min_rel(&b, &c, &n)),
            Box::new(Prop::Imp(
                Box::new(min_rel(&a, &n, &p)),
                Box::new(Prop::Imp(
                    Box::new(min_rel(&a, &b, &q)),
                    Box::new(min_rel(&q, &c, &p)),
                )),
            )),
        );
        assert_eq!(under_binders(&t, 6), want);
    }
}
