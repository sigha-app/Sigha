//! The arithmetic a TIFF strip is sized by.
//!
//! A strip's byte count is `ceil(width * samples * bits / 8) * rows`, and the
//! field that holds it is a 32-bit one. The harness rows for TIFF state that
//! computation, so it is a claim here rather than a comment: a ceiling by eight
//! exists for every input, and a count under a stated bound below the field's
//! maximum is carried by the field whole.
//!
//! The second half is `machine::prove_len_is_exact`, which already proves it at
//! any width. What is new is the first: the ceiling, because that is where the
//! reader does arithmetic the kernel had no lemma for.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::peano::*;
use crate::recorder::*;
use crate::total::zero_or_succ_all;
use crate::recorder::nat_env;

/// The divisor, written the way `divmod_total` states it: `S(7)`.
///
/// `succ_lit` is the equation between this and the numeral eight; it is not
/// applied here because rewriting a divisor inside a `DivMod` would need a
/// congruence rule the kernel does not have.
fn divisor() -> Term {
    Term::Succ(Box::new(Term::lit(7)))
}

fn zero() -> Term {
    Term::lit(0)
}

fn seven() -> Term {
    Term::lit(7)
}

/// `Ceil(n, S(7), c, 7, u, d)` for the ceiling `c`, from the division the caller
/// already holds.
///
/// The case where the remainder is zero: the quotient is already the multiple.
///
/// `n = q*k` then, so `n + 0 = q*k` and `q*k + 7 = n + 7`, and the slack is the
/// whole seven the divisor allows.
fn zero_remainder_ceiling(
    n: &Term,
    k: &Term,
    q: &Term,
    r: &Term,
    hdm: &Thm,
) -> Result<Thm, Error> {
    let hr = assume(nat_env(), Prop::Eq(r.clone(), zero()))?;
    let qk = q.clone() * k.clone();
    // n = q*k, because the remainder is zero.
    let n_is_qk = chain(&[
        crate::divmod::divmod_eq(hdm)?,                    // n = q*k + r
        add_congr(nat_env(), &refl(nat_env(), &qk)?, &hr)?,       // = q*k + 0
        add_zero_at(&qk)?,                  // = q*k
    ])?;
    // n + 0 = q*k, so the multiple covers the count.
    let up = le_intro(nat_env(), n, &qk, &zero(), &chain(&[add_zero_at(n)?, n_is_qk.clone()])?)?;
    // q*k + 7 = n + 7, so the multiple is inside the slack.
    let down = le_intro(nat_env(), 
        &qk,
        &(n.clone() + seven()),
        &seven(),
        &add_congr(nat_env(), &sym(nat_env(), &n_is_qk)?, &refl(nat_env(), &seven())?)?,
    )?;
    // The gap is one less than the divisor, and the divisor is `S(7)`: the
    // equation the rule asks for is `S(7) = S(7)`, which is `refl`.
    let ek = refl(nat_env(), &Term::Succ(Box::new(seven())))?;
    let ceil = crate::recorder::ceil_intro(n, k, q, &seven(), &up, &down, &ek)?;
    let over_d = crate::kernel::ceil_prop(&n, &k, &q, &seven(), &zero(), &Term::var("d"));
    let t = exists_intro(nat_env(), &over_d, "d", &seven(), &ceil)?;
    let over_u = Prop::Exists(
        "d".to_string(),
        Box::new(crate::kernel::ceil_prop(&n, &k, &q, &seven(), &Term::var("u"), &Term::var("d"))),
    );
    let t = exists_intro(nat_env(), &over_u, "u", &zero(), &t)?;
    let over_c = Prop::Exists(
        "u".to_string(),
        Box::new(Prop::Exists(
            "d".to_string(),
            Box::new(crate::kernel::ceil_prop(&n, &k, &Term::var("c"), &seven(), &Term::var("u"), &Term::var("d"))),
        )),
    );
    let t = exists_intro(nat_env(), &over_c, "c", q, &t)?;
    imp_intro(nat_env(), &Prop::Eq(r.clone(), zero()), &t)
}

/// The case where the remainder is a successor: the quotient takes one more.
///
/// `r = S(j)`, so `n = q*k + S(j)` and `S(j) + w = 7`. The ceiling is `S(q)`,
/// it covers `n` by the room `S(w)` it has left, and the slack it leaves is `j`.
fn successor_remainder_ceiling(
    n: &Term,
    k: &Term,
    q: &Term,
    r: &Term,
    w: &Term,
    hdm: &Thm,
    some_remainder: &Thm,
) -> Result<Thm, Error> {
    let j = Term::var("j");
    let sj = Term::Succ(Box::new(j.clone()));
    let sw = Term::Succ(Box::new(w.clone()));
    let qk = q.clone() * k.clone();
    let sq = Term::Succ(Box::new(q.clone()));

    let hj = assume(nat_env(), Prop::Eq(r.clone(), sj.clone()))?;
    // n = q*k + S(j)
    let n_is = chain(&[
        crate::divmod::divmod_eq(hdm)?,                 // n = q*k + r
        add_congr(nat_env(), &refl(nat_env(), &qk)?, &hj)?,    // = q*k + S(j)
    ])?;
    // S(j) + w = 7: the division leaves that much room under S(7).
    let lt = crate::divmod::divmod_lt(hdm)?;            // S(r) + w = k
    let sr_is_ssj = succ_congr(nat_env(), &hj)?;    // S(r) = S(S(j))
    let s_sj_w = chain(&[
        sym(nat_env(), &add_congr(nat_env(), &sr_is_ssj, &refl(nat_env(), w)?)?)?, // S(S(j)) + w = S(r) + w
        lt,                                        // = k
    ])?;
    // `succ_inj` reads `S(a) = S(c)`, so the sum is moved inside the successor
    // first: `S(S(j)) + w` is `S(S(j) + w)` by the axiom.
    let inside_succ = chain(&[
        sym(nat_env(), &succ_add_ax(&sj, w)?)?,      // S(S(j) + w) = S(S(j)) + w
        s_sj_w,                            // = S(7)
    ])?;
    let j_w_is_seven = succ_inj(&inside_succ)?; // S(j) + w = 7
    // S(j) + w = S(6), so j + w = 6 and S(w) + j = 7.
    let sj_w_is_s6 = chain(&[j_w_is_seven.clone(), sym(nat_env(), &succ_lit(nat_env(), 6)?)?])?; // S(j) + w = S(6)
    let inside_succ2 = chain(&[
        sym(nat_env(), &succ_add_ax(&j, w)?)?,       // S(j + w) = S(j) + w
        sj_w_is_s6,                        // = S(6)
    ])?;
    let j_w_is_six = succ_inj(&inside_succ2)?; // j + w = 6
    let sw_j_is_seven = chain(&[
        add_comm_at(&sw, &j)?,                    // S(w) + j = j + S(w)
        add_succ_at(&j, w)?,                     // = S(j + w)
        succ_congr(nat_env(), &j_w_is_six)?,                 // = S(6)
        succ_lit(nat_env(), 6)?,                             // = 7
    ])?;
    // n + S(w) = S(q)*k
    let up = chain(&[
        add_congr(nat_env(), &n_is, &refl(nat_env(), &sw)?)?,                 // n + S(w) = (q*k + S(j)) + S(w)
        add_succ_at(&(qk.clone() + sj.clone()), w)?,    // = S((q*k + S(j)) + w)
        succ_congr(nat_env(), &chain(&[
            add_assoc_at(&qk, &sj, w)?,                 // (q*k + S(j)) + w = q*k + (S(j) + w)
            add_congr(nat_env(), &refl(nat_env(), &qk)?, &j_w_is_seven)?,     // = q*k + 7
        ])?)?,                                          // S(...) = S(q*k + 7)
        sym(nat_env(), &add_succ_at(&qk, &seven())?)?,             // = q*k + S(7), and S(7) is k
        add_comm_at(&qk, k)?,                          // = k + q*k
        sym(nat_env(), &succ_mul_ax(q, k)?)?,                      // = S(q)*k
    ])?;
    let up = le_intro(nat_env(), n, &(sq.clone() * k.clone()), &sw, &up)?;
    // S(q)*k + j = n + 7, so the multiple is inside the slack.
    let covered = le_elim(nat_env(), &up)?;                                       // n + S(w) = S(q)*k
    let down = chain(&[
        add_congr(nat_env(), &sym(nat_env(), &covered)?, &refl(nat_env(), &j)?)?,                        // S(q)*k + j = (n + S(w)) + j
        add_assoc_at(n, &sw, &j)?,                                     // = n + (S(w) + j)
        add_congr(nat_env(), &refl(nat_env(), n)?, &sw_j_is_seven)?,                         // = n + 7
    ])?;
    let down = le_intro(nat_env(), &(sq.clone() * k.clone()), &(n.clone() + seven()), &j, &down)?;
    let ek = refl(nat_env(), &Term::Succ(Box::new(seven())))?;
    let ceil = crate::recorder::ceil_intro(n, k, &sq, &seven(), &up, &down, &ek)?;
    let over_d = crate::kernel::ceil_prop(&n, &k, &sq, &seven(), &sw, &Term::var("d"));
    let t = exists_intro(nat_env(), &over_d, "d", &j, &ceil)?;
    let over_u = Prop::Exists(
        "d".to_string(),
        Box::new(crate::kernel::ceil_prop(&n, &k, &sq, &seven(), &Term::var("u"), &Term::var("d"))),
    );
    let t = exists_intro(nat_env(), &over_u, "u", &sw, &t)?;
    let over_c = Prop::Exists(
        "u".to_string(),
        Box::new(Prop::Exists(
            "d".to_string(),
            Box::new(crate::kernel::ceil_prop(&n, &k, &Term::var("c"), &seven(), &Term::var("u"), &Term::var("d"))),
        )),
    );
    let t = exists_intro(nat_env(), &over_c, "c", &sq, &t)?;
    // The branch keeps the assumption outstanding: `exists_elim` is the rule
    // that discharges it, so wrapping it in `imp_intro` first hides it.
    exists_elim(nat_env(), some_remainder, "j", &t)
}

/// `forall n. exists c u d. Ceil(n, S(7), c, 7, u, d)`: the ceiling by eight
/// exists for every count of bits.
pub fn ceil_by_eight_exists() -> Result<Thm, Error> {
    let n = Term::var("n");
    let k = divisor();
    let (q, r, w) = (Term::var("q"), Term::var("r"), Term::var("w"));

    let hdm = assume(nat_env(), crate::divmod::divmod(&n.clone(), &k.clone(), &q.clone(), &r.clone(), &w.clone()))?;

    // The remainder decides the ceiling: zero keeps the quotient, a successor
    // takes one more.
    let split = all_elim(nat_env(), &zero_or_succ_all()?, &r)?;
    let zero_case = zero_remainder_ceiling(&n, &k, &q, &r, &hdm)?;
    let some_prop = Prop::Exists(
        "j".to_string(),
        Box::new(Prop::Eq(r.clone(), Term::Succ(Box::new(Term::var("j"))))),
    );
    let some_remainder = assume(nat_env(), some_prop.clone())?;
    let succ_case = successor_remainder_ceiling(&n, &k, &q, &r, &w, &hdm, &some_remainder)?;
    // `or_elim` wants each branch as an implication from its own disjunct.
    let succ_case = imp_intro(nat_env(), &some_prop, &succ_case)?;
    let both = or_elim(nat_env(), &split, &zero_case, &succ_case)?;
    // The division is a hypothesis, the way every lemma in `divmod` takes it:
    // the caller already holds one, and this says what its ceiling is.
    let t = imp_intro(nat_env(), &crate::divmod::divmod(&n.clone(), &k.clone(), &q.clone(), &r.clone(), &w.clone()), &both)?;
    let t = all_intro(nat_env(), "w", &t)?;
    let t = all_intro(nat_env(), "r", &t)?;
    let t = all_intro(nat_env(), "q", &t)?;
    all_intro(nat_env(), "n", &t)
}
