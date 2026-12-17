//! Division with remainder, from `divmod_intro`: the quotient, the remainder
//! and the room the remainder leaves under the divisor are all written down and
//! checked. Nothing here computes a division; every theorem takes the division
//! as a hypothesis and says what follows from it.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::*;
use crate::order::*;
use crate::peano::*;
use crate::total::zero_or_succ_all;

/// `DivMod(a, k, q, r, w)`: `a = q*k + r` together with `S(r) + w = k`.
///
/// A definition and not a rule of the kernel: division with remainder is the
/// conjunction of its two equations, and `divmod_intro`, `divmod_eq` and
/// `divmod_lt` below are `and_intro` and the two eliminations. The five
/// arguments stay in the same order, so a statement written against the old
/// relation reads the same way - `show` printed it as the conjunction already.
pub fn divmod(a: &Term, k: &Term, q: &Term, r: &Term, w: &Term) -> Prop {
    Prop::And(
        Box::new(Prop::Eq(a.clone(), (q.clone() * k.clone()) + r.clone())),
        Box::new(Prop::Eq(Term::Succ(Box::new(r.clone())) + w.clone(), k.clone())),
    )
}

/// The five arguments of a division, if the proposition is that conjunction.
///
/// The relation is a definition now, so a reader that used to match the kernel's
/// variant has to recognise its shape instead. This is the one place that does,
/// and the two printers use it so a statement about a division still reads as a
/// division and not as a conjunction of two equations.
pub fn unpack(p: &Prop) -> Option<(Term, Term, Term, Term, Term)> {
    let Prop::And(eq, lt) = p else {
        return None;
    };
    let Prop::Eq(a, rhs) = &**eq else {
        return None;
    };
    let Term::add(qk, r) = rhs else {
        return None;
    };
    let Term::mul(q, k) = &**qk else {
        return None;
    };
    let Prop::Eq(lt_lhs, lt_rhs) = &**lt else {
        return None;
    };
    let Term::add(sr, w) = lt_lhs else {
        return None;
    };
    if *lt_rhs != **k {
        return None;
    }
    let Term::Succ(inner) = &**sr else {
        return None;
    };
    if inner != r {
        return None;
    }
    Some((
        a.clone(),
        (**k).clone(),
        (**q).clone(),
        (**r).clone(),
        (**w).clone(),
    ))
}

/// `a = q*k + r` and `S(r) + w = k`  |-  `DivMod(a, k, q, r, w)`.
pub fn divmod_intro(
    a: &Term,
    k: &Term,
    q: &Term,
    r: &Term,
    w: &Term,
    eq: &Thm,
    lt: &Thm,
) -> Result<Thm, Error> {
    let want = Prop::Eq(a.clone(), (q.clone() * k.clone()) + r.clone());
    if *eq.concl() != want {
        return Err(Error::Mismatch(
            "divmod_intro: the equation is not a = q*k + r",
        ));
    }
    let want_lt = Prop::Eq(Term::Succ(Box::new(r.clone())) + w.clone(), k.clone());
    if *lt.concl() != want_lt {
        return Err(Error::Mismatch(
            "divmod_intro: the remainder does not fit under the divisor",
        ));
    }
    and_intro(nat_env(), eq, lt)
}

/// `a = q*k + r`, from a division with remainder.
pub fn divmod_eq(t: &Thm) -> Result<Thm, Error> {
    and_elim_left(nat_env(), t)
}

/// `S(r) + w = k`, the remainder and the room it leaves, from a division.
pub fn divmod_lt(t: &Thm) -> Result<Thm, Error> {
    and_elim_right(nat_env(), t)
}

fn parts(t: &Thm) -> Result<(Term, Term, Term, Term, Term), Error> {
    unpack(t.concl()).ok_or(Error::Shape("expected a division with remainder"))
}

/// `a <= a + b`, witness `b`.
pub fn le_add_right(a: &Term, c: &Term) -> Result<Thm, Error> {
    let sum = a.clone() + c.clone();
    le_intro(nat_env(), a, &sum, c, &refl(nat_env(), &sum)?)
}

/// `a <= b  |-  c + a <= c + b`, same witness.
pub fn add_le_left(t: &Thm, c: &Term) -> Result<Thm, Error> {
    let (a, b, k) = match t.concl() {
        Prop::Le(a, b, k) => (a.clone(), b.clone(), k.clone()),
        _ => return Err(Error::Shape("add_le_left needs an inequality")),
    };
    let step = chain(&[
        add_assoc_at(c, &a, &k)?,                  // (c + a) + k = c + (a + k)
        add_congr(nat_env(), &refl(nat_env(), c)?, &le_elim(nat_env(), t)?)?,        // c + (a + k) = c + b
    ])?;
    le_intro(nat_env(), &(c.clone() + a), &(c.clone() + b), &k, &step)
}

/// `forall a. exists q r w. DivMod(a, k, q, r, w) and <the part the caller adds>`,
/// from a total division at `k` and the one thing this theorem reads off it.
///
/// The caller writes the part that is its own - the bound, the product, the
/// room - and this opens `divmod_total`'s three existentials, pairs that part
/// with the division it was read from, and closes them again around the pair.
/// Nothing about division is assumed: the division in the body is the one the
/// kernel's own `divmod_total` produced, and the caller never sees a hypothesis.
pub(crate) fn close_division<F>(total: &Thm, a: &Term, k: &Term, extra: F) -> Result<Thm, Error>
where
    F: Fn(&Thm) -> Result<Thm, Error>,
{
    let (q, r, w) = (Term::var("q"), Term::var("r"), Term::var("w"));
    let (q0, r0, w0) = (Term::var("q0"), Term::var("r0"), Term::var("w0"));
    let dm = |q: &Term, r: &Term, w: &Term| {
        crate::divmod::divmod(&a.clone(), &k.clone(), &q.clone(), &r.clone(), &w.clone())
    };

    // a division in hand, the caller's part read off it, and the pair handed
    // back up through the three existentials the statement opens with
    let core = {
        let h = assume(nat_env(), dm(&q0, &r0, &w0))?;
        let e = extra(&h)?;
        let pair = and_intro(nat_env(), &h, &e)?;
        let body = Prop::And(Box::new(dm(&q0, &r0, &w0)), Box::new(e.concl().clone()));
        let over_q = exists_intro(nat_env(), &subst(&body, "q0", &q)?, "q", &q0, &pair)?;
        let over_r = exists_intro(nat_env(), &subst(over_q.concl(), "r0", &r)?, "r", &r0, &over_q)?;
        exists_intro(nat_env(), &subst(over_r.concl(), "w0", &w)?, "w", &w0, &over_r)?
    };

    // the total division, opened one existential at a time and closed again
    // around the pair above, innermost first
    let after_q = {
        let h = assume(nat_env(), Prop::Exists(
            "q".to_string(),
            Box::new(dm(&q, &r0, &w0)),
        ))?;
        exists_elim(nat_env(), &h, "q0", &core)?
    };
    let after_r = {
        let h = assume(nat_env(), Prop::Exists(
            "r".to_string(),
            Box::new(Prop::Exists("q".to_string(), Box::new(dm(&q, &r, &w0)))),
        ))?;
        exists_elim(nat_env(), &h, "r0", &after_q)?
    };
    let t = exists_elim(nat_env(), total, "w0", &after_r)?;
    all_intro(nat_env(), "a", &t)
}

/// `close_division` with the names of the six variables it opens chosen by the
/// caller.
///
/// Two divisions opened in the same proof must not share these names: a caller
/// that nests two of them would get one variable standing for both remainders.
///
/// The three existentials are opened the way `exists_elim` requires: the branch
/// has to **assume** the body at the fresh name, so each level assumes the next
/// existential, and the level above carries that assumption up with
/// `and_elim_right` over `and_intro`. The earlier shape built the existentials
/// upward as a *conclusion* and then eliminated against them, which only the
/// innermost level can satisfy, and it refused every caller - the identity
/// callback included - at the outermost `exists_elim`.
///
/// What comes back is the caller's own statement with the three existentials
/// eliminated, so `extra` must not mention the fresh names: that is the price of
/// the fresh-name rule, and it is what makes the caller's part uniform across the
/// division's own case split.
#[allow(dead_code)] // step 2 of the assembly, called by the corners next
pub(crate) fn close_division_named<F>(
    total: &Thm,
    a: &Term,
    _k: &Term,
    bound: (&str, &str, &str),
    inner: (&str, &str, &str),
    extra: F,
) -> Result<Thm, Error>
where
    F: Fn(&Thm) -> Result<Thm, Error>,
{
    let _ = bound;
    let (qi, ri, wi) = inner;
    let (q0, r0, w0) = (Term::var(qi), Term::var(ri), Term::var(wi));
    // The statement binds `w`, then `r`, then `q`, so the bodies nest that way.
    let e3 = total.concl().clone();
    let (_w_name, e2) = open_one(&e3, &w0)?;
    let (_r_name, e1) = open_one(&e2, &r0)?;
    let (_q_name, e0) = open_one(&e1, &q0)?;
    let h3 = assume(nat_env(), e3.clone())?;
    let h2 = assume(nat_env(), e2.clone())?;
    let h1 = assume(nat_env(), e1.clone())?;
    let h0 = assume(nat_env(), e0.clone())?;
    let part = extra(&h0)?;
    // one level at a time, carrying the level's own assumption up to the next
    let carried = |h: &Thm, below: &Thm| -> Result<Thm, Error> {
        and_elim_right(nat_env(), &and_intro(nat_env(), h, below)?)
    };
    let s1 = exists_elim(nat_env(), &h1, qi, &carried(&h1, &part)?)?;
    let s2 = exists_elim(nat_env(), &h2, ri, &carried(&h2, &s1)?)?;
    let s3 = exists_elim(nat_env(), &h3, wi, &carried(&h3, &s2)?)?;
    let t = imp_elim(nat_env(), &imp_intro(nat_env(), &e3, &s3)?, total)?;
    match a {
        Term::Var(name) => all_intro(nat_env(), name, &t),
        _ => { sigha_base::law!(catchall); Ok(t) },
    }
}

/// `exists x. body` read as `(x, body[x := witness])`: the binder's name and the
/// body at the name the caller opens it at.
fn open_one(p: &Prop, witness: &Term) -> Result<(String, Prop), Error> {
    match p {
        Prop::Exists(name, body) => Ok((name.clone(), subst(body, name, witness)?)),
        _ => Err(Error::Shape("open_one: not an existential")),
    }
}

/// `exists q r w. DivMod(a, 2, q, r, w)`: the total division at the literal two.
///
/// `divmod_total` states its divisor as `S(m)`, so the two is `m = 1` and the
/// divisor's own transport `S(1) = 2`; without that step the division in hand
/// would be at `S(1)`, which is not the numeral a division by two is stated at.
fn total_two(a: &Term) -> Result<Thm, Error> {
    let one = Term::lit(1);
    let two = Term::lit(2);
    let at_one = Term::Succ(Box::new(one.clone()));
    let (q, r) = (Term::var("q"), Term::var("r"));
    let (q0, r0, w0) = (Term::var("q0"), Term::var("r0"), Term::var("w0"));
    // the existentials `divmod_total` opens are at `S(1)`; only the statement
    // this returns is at the literal two
    let dm = |q: &Term, r: &Term, w: &Term| {
        crate::divmod::divmod(&a.clone(), &at_one.clone(), &q.clone(), &r.clone(), &w.clone())
    };
    let core = {
        let h = assume(nat_env(), crate::divmod::divmod(&a.clone(), &at_one.clone(), &q0.clone(), &r0.clone(), &w0.clone()))?;
        let at_two = divmod_congr_divisor(&succ_lit(nat_env(), 1)?, &h)?;
        wrap(a, &two, &q0, &r0, &w0, &at_two)?
    };
    let after_q = {
        let h = assume(nat_env(), Prop::Exists(
            "q".to_string(),
            Box::new(dm(&q, &r0, &w0)),
        ))?;
        exists_elim(nat_env(), &h, "q0", &core)?
    };
    let after_r = {
        let h = assume(nat_env(), Prop::Exists(
            "r".to_string(),
            Box::new(Prop::Exists("q".to_string(), Box::new(dm(&q, &r, &w0)))),
        ))?;
        exists_elim(nat_env(), &h, "r0", &after_q)?
    };
    let total = all_elim(nat_env(), &all_elim(nat_env(), &divmod_total()?, &one)?, a)?;
    exists_elim(nat_env(), &total, "w0", &after_r)
}

/// `forall m. forall a. exists q r w. DivMod(a, S(m), q, r, w) and S(r) <= S(m)`:
/// the remainder is under its divisor, for a divisor the caller does not have to
/// supply and a division it does not have to produce.
///
/// The hypothesis the older form took is exactly what `divmod_total` proves, so
/// this opens that existential and closes it again around the bound. The
/// division itself is still the kernel's: nothing about division is assumed.
pub fn remainder_le_divisor() -> Result<Thm, Error> {
    let (m, a) = (Term::var("m"), Term::var("a"));
    let k = Term::Succ(Box::new(m.clone()));
    let total = all_elim(nat_env(), &all_elim(nat_env(), &divmod_total()?, &m)?, &a)?;
    let t = close_division(&total, &a, &k, |h| {
        let (_, k, _, r, w) = parts(h)?;
        let sr = Term::Succ(Box::new(r));
        le_intro(nat_env(), &sr, &k, &w, &divmod_lt(h)?) // S(r) + w = k
    })?;
    all_intro(nat_env(), "m", &t)
}

/// `forall m. forall a. exists q r w. DivMod(a, S(m), q, r, w) and q*S(m) <= a`:
/// the product of the quotient and the divisor stays under the dividend, from
/// the division the kernel itself produces.
pub fn quotient_le_dividend() -> Result<Thm, Error> {
    let (m, a) = (Term::var("m"), Term::var("a"));
    let k = Term::Succ(Box::new(m.clone()));
    let total = all_elim(nat_env(), &all_elim(nat_env(), &divmod_total()?, &m)?, &a)?;
    let t = close_division(&total, &a, &k, |h| {
        let (_, k, q, r, _) = parts(h)?;
        let qk = q * k;
        let step = le_add_right(&qk, &r)?; // q*k <= q*k + r
        le_congr_right(&step, &sym(nat_env(), &divmod_eq(h)?)?) // q*k + r = a
    })?;
    all_intro(nat_env(), "m", &t)
}

/// `DivMod(a, k, q, r, w)` and `a' = a`  |-  `DivMod(a', k, q, r, w)`.
///
/// The transport this row had none of: every other shape has one (`trans`,
/// `le_congr_*`, `z_trans`, `pow_congr`), and this is the dividend's. Nothing
/// is assumed beyond the two equations the division already carries: its own
/// `a = q*k + r` read at `a'`, and the room `S(r) + w = k` it recorded.
pub fn divmod_congr_left(eq: &Thm, t: &Thm) -> Result<Thm, Error> {
    let (a, k, q, r, w) = parts(t)?;
    let a2 = match eq.concl() {
        Prop::Eq(l, r) if *r == a => l.clone(),
        _ => {
            return Err(Error::Shape(
                "divmod_congr_left needs a' = a, the dividend it rewrites",
            ))
        }
    };
    let step = chain(&[eq.clone(), divmod_eq(t)?])?; // a' = a = q*k + r
    divmod_intro(&a2, &k, &q, &r, &w, &step, &divmod_lt(t)?)
}

/// `DivMod(a, k, q, r, w)` and `k = k'`  |-  `DivMod(a, k', q, r, w)`.
///
/// The divisor's transport, and it is not the dividend's: the divisor appears in
/// both equations the division carries, so the product `q*k` and the room under
/// it are rewritten, not the dividend.
pub fn divmod_congr_divisor(eq: &Thm, t: &Thm) -> Result<Thm, Error> {
    let (a, k, q, r, w) = parts(t)?;
    let k2 = match eq.concl() {
        Prop::Eq(l, r) if *l == k => r.clone(),
        _ => {
            return Err(Error::Shape(
                "divmod_congr_divisor needs k = k', the divisor it rewrites",
            ))
        }
    };
    let product = mul_congr(nat_env(), &refl(nat_env(), &q)?, eq)?; // q*k = q*k'
    let step = chain(&[
        divmod_eq(t)?,                     // a = q*k + r
        add_congr(nat_env(), &product, &refl(nat_env(), &r)?)?,  // q*k + r = q*k' + r
    ])?;
    let lt = chain(&[divmod_lt(t)?, eq.clone()])?; // S(r) + w = k'
    divmod_intro(&a, &k2, &q, &r, &w, &step, &lt)
}

/// `forall a. exists q r w. DivMod(a, 2, q, r, w) and S(r) <= 2`: a remainder
/// under two is under two, for a dividend the caller does not have to supply.
///
/// The divisor is the literal two, so the total division is read at `m = 1` and
/// carried across `S(1) = 2` by the divisor's own transport.
pub fn remainder_under_two() -> Result<Thm, Error> {
    let a = Term::var("a");
    let two = Term::lit(2);
    let total = total_two(&a)?;
    close_division(&total, &a, &two, |h| {
        let (_, _, _, r, w) = parts(h)?;
        let sr = Term::Succ(Box::new(r));
        le_intro(nat_env(), &sr, &Term::lit(2), &w, &divmod_lt(h)?) // S(r) + w = 2
    })
}

/// `forall a. exists q r w. DivMod(a, 2, q, r, w) and r <= 1`: a remainder under
/// two is zero or one, for a dividend the caller does not have to supply.
pub fn remainder_le_one() -> Result<Thm, Error> {
    let a = Term::var("a");
    let two = Term::lit(2);
    let total = total_two(&a)?;
    close_division(&total, &a, &two, |h| {
        let (_, _, _, r, w) = parts(h)?;
        let one = Term::lit(1);
        // `S(r) + w = 2` and `2 = S(1)` give `S(r + w) = S(1)`, and `succ_inj`
        // separates the successors to `r + w = 1`.
        let step = chain(&[
            sym(nat_env(), &succ_add_ax(&r, &w)?)?, // S(r + w) = S(r) + w
            divmod_lt(h)?,               // S(r) + w = 2
            sym(nat_env(), &succ_lit(nat_env(), 1)?)?,         // 2 = S(1)
        ])?;
        le_intro(nat_env(), &r, &one, &w, &succ_inj(&step)?) // r + w = 1
    })
}

/// `forall a. exists q r w. DivMod(a, 2, q, r, w) and a + r <= a + 1`: a ceiling
/// division by two costs the dividend at most one more unit, for a dividend the
/// caller does not have to supply.
pub fn ceil_costs_one() -> Result<Thm, Error> {
    let a = Term::var("a");
    let two = Term::lit(2);
    let total = total_two(&a)?;
    close_division(&total, &a, &two, |h| {
        let (a, _, _, r, w) = parts(h)?;
        let one = Term::lit(1);
        // the same `r <= 1` as above, then the dividend is added to both sides
        let step = chain(&[
            sym(nat_env(), &succ_add_ax(&r, &w)?)?, // S(r + w) = S(r) + w
            divmod_lt(h)?,               // S(r) + w = 2
            sym(nat_env(), &succ_lit(nat_env(), 1)?)?,         // 2 = S(1)
        ])?;
        let r_le_one = le_intro(nat_env(), &r, &one, &w, &succ_inj(&step)?)?; // r <= 1
        add_le_left(&r_le_one, &a) // a + r <= a + 1
    })
}

/// `exists k. qa + k = qb`: the quotient `qa` is at most `qb`, from the two
/// representations of the same dividend and the second division's strict
/// remainder bound.
///
/// `le_total` splits the two quotients. `qa <= qb` is the goal itself. The other
/// way, `qb + t = qa`, is where the work is: if `t` is zero the quotients are
/// equal, and if it is a successor then `qa*k` is at least `qb*k + k`, so
/// cancelling `qb*k` out of the two representations leaves `k <= rb` - against
/// `S(rb) + wb = k`, which says `rb` is strictly under its divisor. A natural
/// cannot be at least `k` and strictly under it.
///
/// The goal is the existential and not `Le(qa, qb, w)`, because the witness is
/// whatever `le_total` produced: `exists_elim` refuses a goal that names the
/// fresh variable, and the caller does not know the number in advance.
fn quotient_le_exists(h_first: &Thm, h_second: &Thm, both: &Thm) -> Result<Thm, Error> {
    let (_, k, qa, ra, _) = parts(h_first)?;
    let (_, _, qb, rb, wb) = parts(h_second)?;
    let strict = divmod_lt(h_second)?;
    let goal = Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(qa.clone() + Term::var("k"), qb.clone())),
    );
    let tot = all_elim(nat_env(), &all_elim(nat_env(), &crate::total::le_total()?, &qa)?, &qb)?;

    // qa <= qb: the disjunct is the goal, carried as an implication.
    let left = {
        let h = assume(nat_env(), goal.clone())?;
        imp_intro(nat_env(), &goal, &h)?
    };

    // qb <= qa: open the witness and split it.
    let right = {
        let disjunct = Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(qb.clone() + Term::var("k"), qa.clone())),
        );
        let ex = assume(nat_env(), disjunct.clone())?;
        let t = Term::var("__t");
        let hsum = assume(nat_env(), Prop::Eq(qb.clone() + t.clone(), qa.clone()))?;
        let split = all_elim(nat_env(), &crate::total::zero_or_succ_all()?, &t)?;

        // t = 0: qa = qb + 0 = qb, and zero is the witness for qa <= qb.
        let at_zero = {
            let hz = assume(nat_env(), Prop::Eq(t.clone(), Term::lit(0)))?;
            let zero = Term::lit(0);
            let qa_is_qb = chain(&[
                sym(nat_env(), &hsum)?,                 // qa = qb + t
                add_congr(nat_env(), &refl(nat_env(), &qb)?, &hz)?, // qb + t = qb + 0
                add_zero_at(&qb)?,           // qb + 0 = qb
            ])?;
            let proof = chain(&[add_zero_at(&qa)?, qa_is_qb])?; // qa + 0 = qb
            let witness = exists_intro(nat_env(), 
                &Prop::Eq(qa.clone() + Term::var("k"), qb.clone()),
                "k",
                &zero,
                &proof,
            )?;
            imp_intro(nat_env(), &Prop::Eq(t.clone(), zero), &witness)?
        };

        // t = S(j): the dividend representations force rb to be at least k.
        let at_succ = {
            let some = Prop::Exists(
                "j".to_string(),
                Box::new(Prop::Eq(t.clone(), Term::Succ(Box::new(Term::var("j"))))),
            );
            let hs = assume(nat_env(), some.clone())?;
            let reached = {
                let j = Term::var("__j");
                let hj = assume(nat_env(), Prop::Eq(t.clone(), Term::Succ(Box::new(j.clone()))))?;
                let sj = Term::Succ(Box::new(j.clone()));
                let qbk = qb.clone() * k.clone();

                // qa = qb + S(j), scaled by the divisor
                let qa_eq = chain(&[sym(nat_env(), &hsum)?, add_congr(nat_env(), &refl(nat_env(), &qb)?, &hj)?])?; // qa = qb + S(j)
                let scaled = chain(&[
                    mul_congr(nat_env(), &qa_eq, &refl(nat_env(), &k)?)?,      // qa*k = (qb + S(j))*k
                    mul_distrib_right(&k, &qb, &sj)?,    //       = qb*k + S(j)*k
                ])?;
                // the two representations, with qa*k expanded
                let sub = chain(&[
                    add_congr(nat_env(), &sym(nat_env(), &scaled)?, &refl(nat_env(), &ra)?)?, // (qb*k + S(j)*k) + ra = qa*k + ra
                    both.clone(),                          //                       = qb*k + rb
                ])?;
                let grouped = chain(&[
                    sym(nat_env(), &add_assoc_at(&qbk, &(sj.clone() * k.clone()), &ra)?)?,
                    sub,
                ])?; // qb*k + (S(j)*k + ra) = qb*k + rb
                let left_side = (sj.clone() * k.clone()) + ra.clone();
                let commuted = chain(&[
                    add_comm_at(&left_side, &qbk)?,        // left + qb*k = qb*k + left
                    grouped,                               //            = qb*k + rb
                    sym(nat_env(), &add_comm_at(&rb, &qbk)?)?,        //            = rb + qb*k
                ])?;
                let remainder_eq = imp_elim(nat_env(), &add_cancel_at(&left_side, &rb, &qbk)?, &commuted)?;
                // S(j)*k + ra = rb

                // k <= S(j)*k: one is at most a successor, and the product follows
                let one = Term::lit(1);
                let one_le_sj = le_intro(nat_env(), 
                    &one,
                    &sj,
                    &j,
                    &chain(&[
                        add_congr(nat_env(), &sym(nat_env(), &succ_lit(nat_env(), 0)?)?, &refl(nat_env(), &j)?)?, // 1 + j = S(0) + j
                        one_plus(&j)?,                                // S(0) + j = S(j)
                    ])?,
                )?;
                let scaled_le = mul_le_left(&one_le_sj, &k)?; // k*1 <= k*S(j)
                let from_one = le_congr_left(&sym(nat_env(), &mul_one(&k)?)?, &scaled_le)?; // k <= k*S(j)
                let k_le_sjk = le_congr_right(&from_one, &mul_comm_at(&k, &sj)?)?; // k <= S(j)*k
                let k_le_sum = le_add_right(&k, &ra)?; // k <= k + ra
                let sum_le = add_le_right(&k_le_sjk, &ra)?; // k + ra <= S(j)*k + ra
                let sum_le_rb = le_trans(&sum_le, &le_of_eq(&remainder_eq)?)?;
                let k_le_rb = le_trans(&k_le_sum, &sum_le_rb)?; // k <= rb

                // and rb is strictly under k
                let sr = Term::Succ(Box::new(rb.clone()));
                let sr_le_k = le_intro(nat_env(), &sr, &k, &wb, &strict)?; // S(rb) <= k
                let sr_le_rb = le_trans(&sr_le_k, &k_le_rb)?; // S(rb) <= rb

                // S(rb) <= rb refutes itself: rb + S(m) = rb for the witness m
                let m = match sr_le_rb.concl() {
                    Prop::Le(_, _, m) => m.clone(),
                    _ => return Err(Error::Shape("the bound is not an inequality")),
                };
                let self_eq = chain(&[
                    add_succ_at(&rb, &m)?,          // rb + S(m) = S(rb + m)
                    sym(nat_env(), &succ_add_ax(&rb, &m)?)?,   //            = S(rb) + m
                    le_elim(nat_env(), &sr_le_rb)?,            //            = rb
                ])?;
                let no = imp_elim(nat_env(), 
                    &all_elim(nat_env(), &all_elim(nat_env(), &no_self_successor()?, &rb)?, &m)?,
                    &self_eq,
                )?;
                false_elim(nat_env(), &no, &goal)?
            };
            let opened = exists_elim(nat_env(), &hs, "__j", &reached)?;
            imp_intro(nat_env(), &some, &opened)?
        };

        let from_cases = or_elim(nat_env(), &split, &at_zero, &at_succ)?;
        let opened = exists_elim(nat_env(), &ex, "__t", &from_cases)?;
        imp_intro(nat_env(), &disjunct, &opened)?
    };

    or_elim(nat_env(), &tot, &left, &right)
}

/// `DivMod(a, k, q1, r1, w1)` and `DivMod(a, k, q2, r2, w2)`  |-  `q1 = q2`.
///
/// The two representations give one equation, the quotients are ordered both
/// ways by `quotient_le_exists`, and two numbers each at most the other are the
/// same number.
pub(crate) fn quotient_eq(h1: &Thm, h2: &Thm) -> Result<Thm, Error> {
    let (_, _, q1, _, _) = parts(h1)?;
    let (_, _, q2, _, _) = parts(h2)?;
    let both = chain(&[sym(nat_env(), &divmod_eq(h1)?)?, divmod_eq(h2)?])?; // q1*k + r1 = q2*k + r2
    let ex12 = quotient_le_exists(h1, h2, &both)?;
    let ex21 = quotient_le_exists(h2, h1, &sym(nat_env(), &both)?)?;

    // both witnesses opened, innermost first, so each elimination discharges the
    // assumption it made and the goal names neither
    let outer = {
        let k1 = Term::var("__k1");
        let hk1 = assume(nat_env(), Prop::Eq(q1.clone() + k1.clone(), q2.clone()))?;
        let le12 = le_intro(nat_env(), &q1, &q2, &k1, &hk1)?;
        let inner = {
            let k2 = Term::var("__k2");
            let hk2 = assume(nat_env(), Prop::Eq(q2.clone() + k2.clone(), q1.clone()))?;
            let le21 = le_intro(nat_env(), &q2, &q1, &k2, &hk2)?;
            le_antisym_of(&le12, &le21)?
        };
        exists_elim(nat_env(), &ex21, "__k2", &inner)?
    };
    exists_elim(nat_env(), &ex12, "__k1", &outer)
}

/// `DivMod(a, k, q1, r1, w1)`, `DivMod(a, k, q2, r2, w2)` and `q1 = q2`
/// |-  `r1 = r2`.
///
/// With the quotients equal the two representations are `q2*k + r1` and
/// `q2*k + r2` for the same dividend, so the common product cancels and what is
/// left is the two remainders.
pub(crate) fn remainder_eq(h1: &Thm, h2: &Thm, q: &Thm) -> Result<Thm, Error> {
    let (_, k, _, r1, _) = parts(h1)?;
    let (_, _, q2, r2, _) = parts(h2)?;
    let qk = q2.clone() * k.clone();
    let scaled = mul_congr(nat_env(), q, &refl(nat_env(), &k)?)?; // q1*k = q2*k
    let both = chain(&[sym(nat_env(), &divmod_eq(h1)?)?, divmod_eq(h2)?])?; // q1*k + r1 = q2*k + r2
    let with = chain(&[
        add_congr(nat_env(), &sym(nat_env(), &scaled)?, &refl(nat_env(), &r1)?)?, // q2*k + r1 = q1*k + r1
        both,                                    //            = q2*k + r2
    ])?;
    // `add_cancel` drops the term on the right, so the product moves there first
    let commuted = chain(&[
        sym(nat_env(), &add_comm_at(&qk, &r1)?)?,      // r1 + q2*k = q2*k + r1
        with,                               //            = q2*k + r2
        add_comm_at(&qk, &r2)?,             //            = r2 + q2*k
    ])?;
    imp_elim(nat_env(), &add_cancel_at(&r1, &r2, &qk)?, &commuted)
}

/// `forall a k q1 r1 w1 q2 r2 w2.`
/// `DivMod(a, k, q1, r1, w1) -> DivMod(a, k, q2, r2, w2) -> q1 = q2 and r1 = r2`:
/// a division has one quotient and one remainder.
///
/// This is what the relation did not say. `DivMod` records a division; nothing
/// in it said the division was the only one, so a caller holding two of them
/// held two unrelated facts. They are the same fact: the two representations of
/// the dividend differ by `(q1 - q2)*k` plus `(r1 - r2)`, and the remainders are
/// both strictly under `k`, which leaves the quotients equal and then the
/// remainders equal.
///
/// No subtraction anywhere: the argument is a case split on which quotient is
/// larger, and the difference is the witness of that inequality. A quotient
/// larger by a successor puts `k` under the other division's remainder, which
/// `S(r) + w = k` refuses; a difference of zero is the equality itself.
pub fn divmod_unique() -> Result<Thm, Error> {
    let (a, k) = (Term::var("a"), Term::var("k"));
    let (q1, r1, w1) = (Term::var("q1"), Term::var("r1"), Term::var("w1"));
    let (q2, r2, w2) = (Term::var("q2"), Term::var("r2"), Term::var("w2"));
    let d1 = crate::divmod::divmod(&a.clone(), &k.clone(), &q1.clone(), &r1.clone(), &w1.clone());
    let d2 = crate::divmod::divmod(&a.clone(), &k.clone(), &q2.clone(), &r2.clone(), &w2.clone());
    let h1 = assume(nat_env(), d1.clone())?;
    let h2 = assume(nat_env(), d2.clone())?;
    let quotients = quotient_eq(&h1, &h2)?;
    let remainders = remainder_eq(&h1, &h2, &quotients)?;
    let pair = and_intro(nat_env(), &quotients, &remainders)?;
    let t = imp_intro(nat_env(), &d2, &pair)?;
    let t = imp_intro(nat_env(), &d1, &t)?;
    let t = all_intro(nat_env(), "w2", &t)?;
    let t = all_intro(nat_env(), "r2", &t)?;
    let t = all_intro(nat_env(), "q2", &t)?;
    let t = all_intro(nat_env(), "w1", &t)?;
    let t = all_intro(nat_env(), "r1", &t)?;
    let t = all_intro(nat_env(), "q1", &t)?;
    let t = all_intro(nat_env(), "k", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall m a. exists w r q. DivMod(a, S(m), q, r, w) and S(r) <= S(m) and
/// (forall q2 r2 w2. DivMod(a, S(m), q2, r2, w2) -> (q2 = q and r2 = r))`.
///
/// Division with remainder, whole: the quotient and the remainder exist, the
/// remainder is under the divisor, and no other pair carries the same dividend.
/// The three parts are the three theorems above it, joined at one statement, so a
/// caller that holds a division holds all of what a division is.
pub fn euclidean_division() -> Result<Thm, Error> {
    let (m, a) = (Term::var("m"), Term::var("a"));
    let k = Term::Succ(Box::new(m.clone()));
    let total = all_elim(nat_env(), &all_elim(nat_env(), &divmod_total()?, &m)?, &a)?;
    let t = close_division(&total, &a, &k, |h| {
        let Some((_, k, q, r, w)) = unpack(h.concl()) else {
            return Err(Error::Shape("euclidean_division needs a division with remainder"));
        };
        let sr = Term::Succ(Box::new(r.clone()));
        let bound = le_intro(nat_env(), &sr, &k, &w, &divmod_lt(h)?)?;
        // the same division, written at a second triple
        let (q2, r2, w2) = (Term::var("q2"), Term::var("r2"), Term::var("w2"));
        let d2 = divmod(&a, &k, &q2, &r2, &w2);
        let law = all_elim(nat_env(), 
            &all_elim(nat_env(), 
                &all_elim(nat_env(), 
                    &all_elim(nat_env(), 
                        &all_elim(nat_env(), &all_elim(nat_env(), &all_elim(nat_env(), &all_elim(nat_env(), &divmod_unique()?, &a)?, &k)?, &q)?, &r)?,
                        &w,
                    )?,
                    &q2,
                )?,
                &r2,
            )?,
            &w2,
        )?;
        let h2 = assume(nat_env(), d2.clone())?;
        let pair = imp_elim(nat_env(), &imp_elim(nat_env(), &law, h)?, &h2)?;
        let flipped = and_intro(nat_env(), &sym(nat_env(), &and_elim_left(nat_env(), &pair)?)?, &sym(nat_env(), &and_elim_right(nat_env(), &pair)?)?)?;
        let unique = imp_intro(nat_env(), &d2, &flipped)?;
        let unique = all_intro(nat_env(), "w2", &unique)?;
        let unique = all_intro(nat_env(), "r2", &unique)?;
        let unique = all_intro(nat_env(), "q2", &unique)?;
        and_intro(nat_env(), &bound, &unique)
    })?;
    all_intro(nat_env(), "m", &t)
}

/// `pictures * (w*h + 2*(qw + rw)*(qh + rh)) <= budget`  |-
/// `pictures * (w*h) <= budget`, where `DivMod(w, 2, qw, rw, _)` and
/// `DivMod(h, 2, qh, rh, _)` are the two divisions the caller holds.
///
/// This is the shape of a decoder's guard. `qw + rw` is `ceil(w/2)` exactly,
/// with no case split: `w = 2*qw + rw` and `rw` is zero or one, so
/// `(w + rw) / 2 = qw + rw`. The guard measures a whole yuv420p picture as
/// `w*h + 2*ceil(w/2)*ceil(h/2)`, so a budget that holds every picture holds
/// every picture's luma plane too, which is the part an allocation is sized
/// from.
/// The picture the lemma is stated over: its width and height, the quotients and
/// remainders the two macroblock counts leave, and how many pictures the budget
/// covers. The guard is not in here: it is the theorem those numbers are
/// measured against, and it is proved rather than stated.
#[derive(Clone, Copy)]
pub struct Picture<'a> {
    pub w: &'a Term,
    pub h: &'a Term,
    pub qw: &'a Term,
    pub rw: &'a Term,
    pub qh: &'a Term,
    pub rh: &'a Term,
    pub pictures: &'a Term,
}

pub fn luma_fits_budget(picture: &Picture<'_>, guard: &Thm) -> Result<Thm, Error> {
    let Picture { w, h, qw, rw, qh, rh, pictures } = *picture;
    let luma = w.clone() * h.clone();
    let chroma = Term::lit(2) * ((qw.clone() + rw.clone()) * (qh.clone() + rh.clone()));
    let inside = le_add_right(&luma, &chroma)?; // luma <= luma + chroma
    let scaled = mul_le_left(&inside, pictures)?; // pictures*luma <= pictures*whole
    le_trans(&scaled, guard)
}

/// `x * 1 = x`.
pub const MUL_ONE_SCRIPT: &str =
    "script 1\ngoal: forall x. (x * 1) = x\nsteps:\n  intros\n  identity\n";

pub fn mul_one(x: &Term) -> Result<Thm, Error> {
    let env = crate::kernel::Env::nat();
    let mut t = crate::kernel::run_script(&env, MUL_ONE_SCRIPT).map_err(Error::Refused)?;
    t = crate::kernel::all_elim(&env, &t, x)?;
    Ok(t)
}

/// `a <= b  |-  a * c <= b * c`, the same witness on the other side.
pub fn mul_le_right(t: &Thm, c: &Term) -> Result<Thm, Error> {
    let (a, b, _) = match t.concl() {
        Prop::Le(a, b, k) => (a.clone(), b.clone(), k.clone()),
        _ => return Err(Error::Shape("mul_le_right needs an inequality")),
    };
    let step = le_congr_left(&mul_comm_at(&a, c)?, &mul_le_left(t, c)?)?; // a*c <= c*b
    le_congr_right(&step, &mul_comm_at(c, &b)?) // c*b = b*c
}

/// `1 <= pictures` and `pictures * per <= budget`  |-  `per <= budget`.
///
/// One picture's allocation is inside the budget the whole stream is allowed,
/// so every plane `Frame::new` allocates is itself under the budget.
pub fn picture_fits_budget(
    per: &Term,
    one_le_pictures: &Thm,
    guard: &Thm,
) -> Result<Thm, Error> {
    let pictures = match crate::order::le_parts(one_le_pictures.concl()) {
        Some((_, b)) => b.clone(),
        None => return Err(Error::Shape("picture_fits_budget needs 1 <= pictures")),
    };
    let scaled = mul_le_left(one_le_pictures, per)?; // per*1 <= per*pictures
    let inside = le_congr_left(&sym(nat_env(), &mul_one(per)?)?, &scaled)?; // per <= per*pictures
    let same = le_congr_right(&inside, &mul_comm_at(per, &pictures)?)?; // per <= pictures*per
    le_trans(&same, guard)
}

/// `forall a. DivMod(a, S(0), a, 0, 0)`: dividing by one keeps the number.
///
/// `a = a*1 + 0`, and `S(0) + 0 = S(0)`, so the quotient is `a`, the remainder
/// is zero and nothing is left under the divisor. Both equations are the
/// kernel's own; nothing here is assumed.
pub fn divmod_identity() -> Result<Thm, Error> {
    let a = Term::var("a");
    let one = Term::Succ(Box::new(Term::lit(0)));
    let zero = Term::lit(0);
    let a_times_one = a.clone() * one.clone();
    // `mul_one` states `a * 1` with the numeral `1`, and the divisor here is
    // `S(0)`; `succ_lit` is what moves one to the other.
    let eq = chain(&[
        sym(nat_env(), &mul_one(&a)?)?,                                          // a = a*1
        mul_congr(nat_env(), &refl(nat_env(), &a)?, &sym(nat_env(), &succ_lit(nat_env(), 0)?)?)?,                 // a*1 = a*S(0)
        sym(nat_env(), &add_zero_at(&a_times_one)?)?,                            // a*S(0) = a*S(0) + 0
    ])?;
    let lt = all_elim(nat_env(), &add_zero()?, &Term::Succ(Box::new(zero.clone())))?; // S(0) + 0 = S(0)
    let t = divmod_intro(&a, &one, &a, &zero, &zero, &eq, &lt)?;
    all_intro(nat_env(), "a", &t)
}

/// `exists q r w. DivMod(a, k, q, r, w)`, the statement a total division makes.
fn total_at(a: &Term, k: &Term) -> Prop {
    let dm = crate::divmod::divmod(&a.clone(), &k.clone(), &Term::var("q"), &Term::var("r"), &Term::var("w"));
    Prop::Exists(
        "w".to_string(),
        Box::new(Prop::Exists(
            "r".to_string(),
            Box::new(Prop::Exists("q".to_string(), Box::new(dm))),
        )),
    )
}

/// Wrap a division into the three existentials that state it, with the
/// witnesses the caller actually proved.
fn wrap(a: &Term, k: &Term, q: &Term, r: &Term, w: &Term, dm: &Thm) -> Result<Thm, Error> {
    let over_q = crate::divmod::divmod(&a.clone(), &k.clone(), &Term::var("q"), &r.clone(), &w.clone());
    let t = exists_intro(nat_env(), &over_q, "q", q, dm)?;
    // abstracts `r`, so `r` is a variable here; the witness for `w` stays concrete
    let over_r = Prop::Exists(
        "q".to_string(),
        Box::new(crate::divmod::divmod(&a.clone(), &k.clone(), &Term::var("q"), &Term::var("r"), &w.clone())),
    );
    let t = exists_intro(nat_env(), &over_r, "r", r, &t)?;
    // the outer existential abstracts `w`, so it is built with `w` as a
    // variable: built from the witness it would leave the witness in the body.
    let over_w = Prop::Exists(
        "r".to_string(),
        Box::new(Prop::Exists(
            "q".to_string(),
            Box::new(crate::divmod::divmod(&a.clone(), &k.clone(), &Term::var("q"), &Term::var("r"), &Term::var("w"))),
        )),
    );
    exists_intro(nat_env(), &over_w, "w", w, &t)
}

/// `S(0) + m = S(m)`: one, plus the room a division by `S(m)` starts with.
fn one_plus(m: &Term) -> Result<Thm, Error> {
    chain(&[
        succ_add_ax(&Term::lit(0), m)?,   // S(0) + m = S(0 + m)
        succ_congr(nat_env(), &zero_add_ax(m)?)?,    // S(0 + m) = S(m)
    ])
}

/// `forall m. forall a. exists q d v.
///     (((a + d = S(q) * S(m)) or (q * S(m) + d = a)) and 2*d + v = S(m))`:
/// the quotient rounded to the nearer integer.
///
/// The ordinary division puts the remainder under the divisor; the nearest one
/// puts the *distance* under half the divisor, which is what a Euclidean step
/// needs: the quotient is `q` or `S(q)`, and `d` is how far the dividend is from
/// the chosen multiple of `S(m)`. The disjunction identifies that multiple.
///
/// The case split is on `2r` against the divisor. Under it the ordinary quotient
/// and its remainder answer; over it the quotient is one up and the distance is
/// the successor of the room witness, `S(w)`.
pub fn nearest_division() -> Result<Thm, Error> {
    // `2*k = k + k`.
    let twice_as_sum = |k: &Term| -> Result<Thm, Error> {
        let one = Term::lit(1);
        chain(&[
            mul_congr(nat_env(), &sym(nat_env(), &succ_lit(nat_env(), 1)?)?, &refl(nat_env(), k)?)?,
            succ_mul_ax(&one, k)?,
            add_congr(nat_env(), &refl(nat_env(), k)?, &chain(&[mul_comm_at(&one, k)?, mul_one(k)?])?)?,
        ])
    };

    // A division in hand, the nearest quotient for it.
    let nearest_of_divmod = |h: &Thm, two: &Term| -> Result<Thm, Error> {
        let (a, k, q, r, w) = parts(h)?;
        let (d, v) = (Term::var("d"), Term::var("v"));
        let split = all_elim(nat_env(), 
            &all_elim(nat_env(), &crate::total::le_total()?, &(two.clone() * r.clone()))?,
            &k,
        )?;
        let Prop::Or(below, above) = split.concl() else {
            return Err(Error::Shape("nearest division needs total order"));
        };
        // Under: `2r + t = k`. The ordinary quotient answers, the distance is `r`.
        let under = {
            let disj = below.as_ref().clone();
            let hd = assume(nat_env(), disj.clone())?;
            let t = Term::var("t1");
            let hyp = assume(nat_env(), Prop::Eq(two.clone() * r.clone() + t.clone(), k.clone()))?;
            let right = sym(nat_env(), &divmod_eq(h)?)?; // q*k + r = a
            let left_side = Prop::Eq(
                a.clone() + r.clone(),
                Term::Succ(Box::new(q.clone())) * k.clone(),
            );
            let either = or_intro_right(nat_env(), &left_side, &right)?;
            let pair = and_intro(nat_env(), &either, &hyp)?;
            let over_v = exists_intro(nat_env(), 
                &nearest_body(&a, &k, &q, &r, &v, two),
                "v",
                &t,
                &pair,
            )?;
            let over_d = exists_intro(nat_env(), 
                &Prop::Exists("v".to_string(), Box::new(nearest_body(&a, &k, &q, &d, &v, two))),
                "d",
                &r,
                &over_v,
            )?;
            let core = exists_elim(nat_env(), &hd, "t1", &over_d)?;
            imp_intro(nat_env(), &disj, &core)?
        };
        // Over: `k + t = 2r`. The quotient is one up and the distance is `S(w)`.
        let over = {
            let disj = above.as_ref().clone();
            let hd = assume(nat_env(), disj.clone())?;
            let t = Term::var("t2");
            let hyp = assume(nat_env(), Prop::Eq(k.clone() + t.clone(), two.clone() * r.clone()))?;
            let qk = q.clone() * k.clone();
            let sw = Term::Succ(Box::new(w.clone()));
            let room = chain(&[
                crate::peano::add_succ_at(&r, &w)?,
                sym(nat_env(), &succ_add_ax(&r, &w)?)?,
                divmod_lt(h)?,
            ])?; // r + S(w) = k
            let disjunct = chain(&[
                add_congr(nat_env(), &divmod_eq(h)?, &refl(nat_env(), &sw)?)?,
                add_assoc_at(&qk, &r, &sw)?,
                add_congr(nat_env(), &refl(nat_env(), &qk)?, &room)?,
                add_comm_at(&qk, &k)?,
                sym(nat_env(), &succ_mul_ax(&q, &k)?)?,
            ])?;
            let swt = sw.clone() + t.clone();
            // Cancel the shared r in r + r = r + (S(w) + t).
            let cancel = [
                sym(nat_env(), &twice_as_sum(&r)?)?,
                sym(nat_env(), &hyp)?,
                add_congr(nat_env(), &sym(nat_env(), &room)?, &refl(nat_env(), &t)?)?,
                add_assoc_at(&r, &sw, &t)?,
                add_comm_at(&r, &swt)?,
            ];
            let r_eq = imp_elim(nat_env(), &crate::peano::add_cancel_at(&r, &swt, &r)?, &chain(&cancel)?)?;
            let bound = chain(&[
                add_congr(nat_env(), &twice_as_sum(&sw)?, &refl(nat_env(), &t)?)?,
                add_assoc_at(&sw, &sw, &t)?,
                add_congr(nat_env(), &refl(nat_env(), &sw)?, &sym(nat_env(), &r_eq)?)?,
                add_comm_at(&sw, &r)?,
                room,
            ])?;
            let either = or_intro_left(nat_env(), &disjunct, &Prop::Eq(qk + sw.clone(), a.clone()))?;
            let pair = and_intro(nat_env(), &either, &bound)?;
            let over_v = exists_intro(nat_env(), 
                &nearest_body(&a, &k, &q, &sw, &v, two),
                "v",
                &t,
                &pair,
            )?;
            let over_d = exists_intro(nat_env(), 
                &Prop::Exists("v".to_string(), Box::new(nearest_body(&a, &k, &q, &d, &v, two))),
                "d",
                &sw,
                &over_v,
            )?;
            let core = exists_elim(nat_env(), &hd, "t2", &over_d)?;
            imp_intro(nat_env(), &disj, &core)?
        };
        or_elim(nat_env(), &split, &under, &over)
    };

    let (m, a) = (Term::var("m"), Term::var("a"));
    let k = Term::Succ(Box::new(m.clone()));
    let two = Term::lit(2);
    let (q0, r0, w0) = (Term::var("q0"), Term::var("r0"), Term::var("w0"));
    let total = all_elim(nat_env(), &all_elim(nat_env(), &divmod_total()?, &m)?, &a)?;
    let dm = |q: &Term, r: &Term, w: &Term| {
        crate::divmod::divmod(&a.clone(), &k.clone(), &q.clone(), &r.clone(), &w.clone())
    };
    let q = Term::var("q");
    let r = Term::var("r");
    let witness = assume(nat_env(), dm(&q0, &r0, &w0))?;
    let core = nearest_of_divmod(&witness, &two)?;
    let closed = exists_intro(nat_env(), &subst(core.concl(), "q0", &q)?, "q", &q0, &core)?;
    let over_q = Prop::Exists("q".into(), Box::new(dm(&q, &r0, &w0)));
    let after_q = exists_elim(nat_env(), &assume(nat_env(), over_q)?, "q0", &closed)?;
    let over_r = Prop::Exists(
        "r".into(),
        Box::new(Prop::Exists("q".into(), Box::new(dm(&q, &r, &w0)))),
    );
    let after_r = exists_elim(nat_env(), &assume(nat_env(), over_r)?, "r0", &after_q)?;
    let t = exists_elim(nat_env(), &total, "w0", &after_r)?;
    let t = all_intro(nat_env(), "a", &t)?;
    all_intro(nat_env(), "m", &t)
}

/// The body of [`nearest_division`], as a proposition: the quotient is `q`, the
/// distance is `d`, and `2d + v` is the divisor.
fn nearest_body(a: &Term, k: &Term, q: &Term, d: &Term, v: &Term, two: &Term) -> Prop {
    Prop::And(
        Box::new(Prop::Or(
            Box::new(Prop::Eq(
                a.clone() + d.clone(),
                Term::Succ(Box::new(q.clone())) * k.clone(),
            )),
            Box::new(Prop::Eq(q.clone() * k.clone() + d.clone(), a.clone())),
        )),
        Box::new(Prop::Eq(two.clone() * d.clone() + v.clone(), k.clone())),
    )
}

/// `forall m. forall a. exists q r w. DivMod(a, S(m), q, r, w)`.
///
/// `m` is bound after the induction, so it comes out outermost; the order is
/// the kernel's, not a choice made here.
///
/// Induction on the dividend, with the divisor `S(m)` fixed and never zero.
/// The step opens the hypothesis as `a = q0*S(m) + r0` with `S(r0) + w0 = S(m)`
/// and cases `w0` apart: if the room is zero the remainder is the last one
/// under the divisor and the quotient goes up by one; if the room is a
/// successor the remainder takes one step and the room loses one. Both cases
/// are the kernel's own equations, so nothing about division is assumed.
pub fn divmod_total() -> Result<Thm, Error> {
    let a = Term::var("a");
    let m = Term::var("m");
    let k = Term::Succ(Box::new(m.clone()));
    let zero = Term::lit(0);
    let p = total_at(&a, &k);

    // a = 0: quotient 0, remainder 0, and the whole divisor is room.
    let base = {
        let eq = chain(&[
            sym(nat_env(), &zero_mul_ax(&k)?)?,                         // 0 = 0*k
            sym(nat_env(), &add_zero_at(&(zero.clone() * k.clone()))?)?, // 0*k = 0*k + 0
        ])?;
        let dm = divmod_intro(&zero, &k, &zero, &zero, &m, &eq, &one_plus(&m)?)?;
        wrap(&zero, &k, &zero, &zero, &m, &dm)?
    };

    let step = {
        let ih = assume(nat_env(), p.clone())?;
        let sa = Term::Succ(Box::new(a.clone()));
        let goal = total_at(&sa, &k);
        let (q0, r0, w0) = (Term::var("q0"), Term::var("r0"), Term::var("w0"));
        let sr0 = Term::Succ(Box::new(r0.clone()));
        let qk = q0.clone() * k.clone();

        // the hypothesis, opened one existential at a time
        let over_w = Prop::Exists(
            "r".to_string(),
            Box::new(Prop::Exists(
                "q".to_string(),
                Box::new(crate::divmod::divmod(&a.clone(), &k.clone(), &Term::var("q"), &Term::var("r"), &w0.clone())),
            )),
        );
        let over_r = Prop::Exists(
            "q".to_string(),
            Box::new(crate::divmod::divmod(&a.clone(), &k.clone(), &Term::var("q"), &r0.clone(), &w0.clone())),
        );

        let inner = {
            let hq = assume(nat_env(), crate::divmod::divmod(&a.clone(), &k.clone(), &q0.clone(), &r0.clone(), &w0.clone()))?;
            // S(a) = q0*k + S(r0), one successor further than the hypothesis
            let forward = chain(&[
                succ_congr(nat_env(), &divmod_eq(&hq)?)?,   // S(a) = S(q0*k + r0)
                sym(nat_env(), &add_succ_at(&qk, &r0)?)?,   // S(q0*k + r0) = q0*k + S(r0)
            ])?;

            let split = all_elim(nat_env(), &zero_or_succ_all()?, &w0)?;
            let no_room = Prop::Eq(w0.clone(), zero.clone());
            let some_room = Prop::Exists(
                "j".to_string(),
                Box::new(Prop::Eq(w0.clone(), Term::Succ(Box::new(Term::var("j"))))),
            );

            // the room is zero: the remainder is the last one, so the quotient
            // goes up by one and the remainder starts again at zero.
            let zero_case = {
                let hz = assume(nat_env(), no_room.clone())?;
                let sr0_is_k = chain(&[
                    sym(nat_env(), &add_zero_at(&sr0)?)?,                  // S(r0) = S(r0) + 0
                    sym(nat_env(), &add_congr(nat_env(), &refl(nat_env(), &sr0)?, &hz)?)?,       // S(r0) + 0 = S(r0) + w0
                    divmod_lt(&hq)?,                            // S(r0) + w0 = k
                ])?;
                let sq0 = Term::Succ(Box::new(q0.clone()));
                let eq = chain(&[
                    succ_congr(nat_env(), &divmod_eq(&hq)?)?,                    // S(a) = S(q0*k + r0)
                    sym(nat_env(), &add_succ_at(&qk, &r0)?)?,                    // = q0*k + S(r0)
                    add_congr(nat_env(), &refl(nat_env(), &qk)?, &sr0_is_k)?,               // = q0*k + k
                    add_comm_at(&qk, &k)?,                            // = k + q0*k
                    sym(nat_env(), &succ_mul_ax(&q0, &k)?)?,                     // = S(q0)*k
                    sym(nat_env(), &add_zero_at(&(sq0.clone() * k.clone()))?)?,   // = S(q0)*k + 0
                ])?;
                let dm = divmod_intro(&sa, &k, &sq0, &zero, &m, &eq, &one_plus(&m)?)?;
                imp_intro(nat_env(), &no_room, &wrap(&sa, &k, &sq0, &zero, &m, &dm)?)?
            };

            // the room is a successor: the remainder takes one step and the
            // room loses one, so the quotient stays.
            let succ_case = {
                let hj_exists = assume(nat_env(), some_room.clone())?;
                let j = Term::var("j");
                let branch = {
                    let hj = assume(nat_env(), Prop::Eq(w0.clone(), Term::Succ(Box::new(j.clone()))))?;
                    let sr0_sj = chain(&[
                        sym(nat_env(), &add_congr(nat_env(), &refl(nat_env(), &sr0)?, &hj)?)?, // S(r0) + S(j) = S(r0) + w0
                        divmod_lt(&hq)?,                      // S(r0) + w0 = k
                    ])?;
                    let lt = chain(&[
                        succ_add_ax(&sr0, &j)?,        // S(S(r0)) + j = S(S(r0) + j)
                        sym(nat_env(), &add_succ_at(&sr0, &j)?)?, // S(S(r0) + j) = S(r0) + S(j)
                        sr0_sj,                        // = k
                    ])?;
                    let dm = divmod_intro(&sa, &k, &q0, &sr0, &j, &forward, &lt)?;
                    wrap(&sa, &k, &q0, &sr0, &j, &dm)?
                };
                let done = exists_elim(nat_env(), &hj_exists, "j", &branch)?;
                imp_intro(nat_env(), &some_room, &done)?
            };

            or_elim(nat_env(), &split, &zero_case, &succ_case)?
        };

        // each existential is opened by assuming the proposition it states and
        // eliminating at a fresh name, innermost first, so that the assumption
        // the next elimination has to discharge is the one it made.
        let after_q = {
            let hq = assume(nat_env(), over_r.clone())?;
            exists_elim(nat_env(), &hq, "q0", &inner)?
        };
        let after_r = {
            let hr = assume(nat_env(), over_w.clone())?;
            exists_elim(nat_env(), &hr, "r0", &after_q)?
        };
        let t = exists_elim(nat_env(), &ih, "w0", &after_r)?;
        debug_assert_eq!(*t.concl(), goal, "the step proves the goal it was asked for");
        t
    };

    let t = induction(nat_env(), "a", &p, &base, &step)?;
    all_intro(nat_env(), "m", &t)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about division";

/// The theorems about division, in the order a reader wants them.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    // `divmod_identity` is first: it is the one division every caller can name.
    let x = Term::var("x");
    let y = Term::var("y");
    let k = Term::var("k");
    let h = assume(nat_env(), Prop::Le(x.clone(), y.clone(), k))?;
    let (dw, dh, rw, rh) = (
        Term::var("w"),
        Term::var("h"),
        Term::var("rw"),
        Term::var("rh"),
    );
    let pictures = Term::var("pictures");
    let budget = Term::var("budget");
    let (qw, qh) = (Term::var("qw"), Term::var("qh"));
    let whole = (dw.clone() * dh.clone())
        + (Term::lit(2) * ((qw.clone() + rw.clone()) * (qh.clone() + rh.clone())));
    let guard = assume(nat_env(), Prop::Le(pictures.clone() * whole, budget.clone(), Term::var("rest")))?;
    let per = Term::lit(384) * (Term::var("A") * Term::var("B"));
    let one_le = assume(nat_env(), Prop::Le(Term::lit(1), pictures.clone(), Term::var("kp")))?;
    let budget_guard = assume(nat_env(), Prop::Le(
        pictures.clone() * per.clone(),
        budget,
        Term::var("kp2"),
    ))?;
    let (w16, a16) = (Term::var("w"), Term::var("A"));
    let (u16, d16) = (Term::var("u"), Term::var("d"));
    let h16 = assume(nat_env(), crate::kernel::ceil_prop(
        &w16,
        &Term::lit(16),
        &a16,
        &Term::lit(15),
        &u16,
        &d16,
    ))?;
    let (ca, cc) = (Term::var("a"), Term::var("c"));
    let (u2, d2) = (Term::var("u2"), Term::var("d2"));
    let h2 = assume(nat_env(), crate::kernel::ceil_prop(
        &ca,
        &Term::lit(2),
        &cc,
        &Term::lit(1),
        &u2,
        &d2,
    ))?;
    // The two transports take a division and an equation, so the entry builds both:
    // the division is `divmod_identity` at `a`, and each equation is the one the
    // theorem rewrites along.
    let da = Term::var("a");
    let da2 = Term::var("a2");
    let dk2 = Term::var("k2");
    let dm = all_elim(nat_env(), &divmod_identity()?, &da)?;
    let dm_left = assume(nat_env(), Prop::Eq(da2.clone(), da.clone()))?;
    let dm_divisor = assume(nat_env(), Prop::Eq(Term::Succ(Box::new(Term::lit(0))), dk2.clone()))?;
    Ok(vec![
        ("divmod_identity", divmod_identity()?),
        ("divmod_congr_left", divmod_congr_left(&dm_left, &dm)?),
        ("divmod_congr_divisor", divmod_congr_divisor(&dm_divisor, &dm)?),
        ("divmod_total", divmod_total()?),
        ("nearest_division", nearest_division()?),
        ("divmod_unique", divmod_unique()?),
        ("euclidean_division", euclidean_division()?),
        ("le_add_right", le_add_right(&x, &Term::var("c"))?),
        ("aligned16_stride", ceil_up(&h16)?),
        ("aligned16_least", ceil_down(&h16)?),
        ("ceil_two_costs_one", ceil_down(&h2)?),
        ("ceil_two_covers", ceil_up(&h2)?),
        ("mul_one", mul_one(&x)?),
        ("mul_le_right", mul_le_right(&h, &Term::var("c"))?),
        (
            "picture_fits_budget",
            picture_fits_budget(&per, &one_le, &budget_guard)?,
        ),
        (
            "luma_fits_budget",
            luma_fits_budget(&Picture { w: &dw, h: &dh, qw: &qw, rw: &rw, qh: &qh, rh: &rh, pictures: &pictures }, &guard)?,
        ),
        ("add_le_left", add_le_left(&h, &Term::var("c"))?),
        ("remainder_le_divisor", remainder_le_divisor()?),
        ("divmod_bounds", crate::bounds::divmod_bounds()?),
        ("quotient_le_dividend", quotient_le_dividend()?),
        ("remainder_under_two", remainder_under_two()?),
        ("remainder_le_one", remainder_le_one()?),
        ("ceil_costs_one", ceil_costs_one()?),
        (
            "ceil_by_eight_exists",
            crate::tiff::ceil_by_eight_exists()?,
        ),
    ])
}

// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, test, theorem};
use crate::recorder::nat_env;

// ---------------------------------------------------------------------------
// The cells of the `divmod` row: this is the module that defines division with remainder.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `divmod` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "divmod",
    column: "commutative",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "`DivMod(a, k, q, r, w)` is a 5-ary relation whose two naturals have different roles, dividend and divisor; swapping them is a different division, not the same law",
}

cell! {
    row: "divmod",
    column: "associative",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "there is no nested division to associate: the relation fixes one divisor",
}

cell! {
    row: "divmod",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "divmod",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "divmod",
    column: "identity",
    state: "proved",
    evidence: [theorem("divmod_identity", "divmod.rs", 784, "8a961b7832fdd3d8"), test("crates/burhan/tests/proofs.rs::dividing_by_one_keeps_the_number"), test("crates/burhan/tests/bounds.rs::dpb_the_long_term_index_is_carried_whole_by_the_i32_it_is_stored_in")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "divmod",
    column: "cancellation",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "cancellation presupposes a function from (a, k) to a quotient; `DivMod` is a relation, so there is no `a/k` to cancel on",
}

cell! {
    row: "divmod",
    column: "monotone",
    state: "proved",
    evidence: [theorem("remainder_le_divisor", "divmod.rs", 289, "8745c7f47e798a34"), theorem("quotient_le_dividend", "divmod.rs", 304, "88f08217cb1916b3"), theorem("divmod_bounds", "bounds.rs", 204, "a6c200d2cf4aa733"), test("crates/burhan/tests/bounds.rs::division_bounds_both_outputs_from_the_division_alone")],
    risk: "-",
    shape: "-",
    note: "the remainder stays below the divisor; the quotient and its product with the divisor stay at most the dividend",
}

cell! {
    row: "divmod",
    column: "total",
    state: "proved",
    evidence: [theorem("divmod_total", "divmod.rs", 1014, "08da5a558cacef16"), test("crates/burhan/tests/proofs.rs::division_is_total")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "divmod",
    column: "distinct",
    state: "proved",
    evidence: [theorem("remainder_under_two", "divmod.rs", 366, "7b58de2c31131a7a")],
    risk: "-",
    shape: "-",
    note: "the divisor is the literal 2; there is no lemma for a general divisor",
}

cell! {
    row: "divmod",
    column: "injective",
    state: "proved",
    evidence: [theorem("divmod_unique", "divmod.rs", 636, "f3e6b42001645803"), theorem("euclidean_division", "divmod.rs", 666, "d89fa866aafcb4dd")],
    risk: "-",
    shape: "-",
    note: "the relation is functional without being a function: two pairs that carry the same dividend at the same divisor have the same quotient and the same remainder",
}

cell! {
    row: "divmod",
    column: "transport",
    state: "proved",
    evidence: [theorem("divmod_congr_left", "divmod.rs", 323, "f8e667ea199ea080"), theorem("divmod_congr_divisor", "divmod.rs", 342, "65a37006459a9548"), test("crates/burhan/tests/proofs.rs::a_dividend_that_changed_by_an_equation_keeps_its_division")],
    risk: "-",
    shape: "-",
    note: "the dividend's transport and the divisor's, both derived from `divmod_intro` and the two equations a division carries; `Ceil` still has none, and it cannot have one from a `Ceil` theorem alone because the theorem does not carry the `S(e) = k` premise `ceil_intro` checks",
}

#[cfg(test)]
mod nearest_tests {
    use super::*;

    #[test]
    fn the_quotient_can_be_rounded_to_the_nearer_integer() {
        let t = nearest_division().expect("the nearest division builds");
        assert!(t.hyps().is_empty(), "the nearest division carries no hypothesis");
        let (m, a, q, d, v) = (
            Term::var("m"), Term::var("a"), Term::var("q"), Term::var("d"), Term::var("v"),
        );
        let k = Term::Succ(Box::new(m.clone()));
        let mut expected = nearest_body(&a, &k, &q, &d, &v, &Term::lit(2));
        for name in ["v", "d", "q"] {
            expected = Prop::Exists(name.into(), Box::new(expected));
        }
        for name in ["a", "m"] {
            expected = Prop::All(name.into(), Box::new(expected));
        }
        assert_eq!(t.concl(), &expected);
        println!("nearest_division steps={} hyps={}", t.steps(), t.hyps().len());
        println!("nearest_division {}", crate::peano::show(t.concl()));
    }
}
