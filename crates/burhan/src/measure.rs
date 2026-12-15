//! Every number the norm-multiplicativity work quotes, with the proof that
//! produces it.
//!
//! A step count is a fact about a carrier and a shape, so a number is only worth
//! anything next to the statement it was measured on. Each function here states
//! its statement in its own doc comment and returns the step count of the proof,
//! so `cargo run -p burhan --example measure_normmul` reproduces the whole table.
//!
//! Nothing here is a theorem: these are the harnesses. The theorems they measure
//! live in `eisenstein.rs` and `eisenstein_nt.rs`.

use crate::eisenstein::{
    brahma, brahma_k_left, brahma_k_sum, brahma_left_norm, brahma_right_norm, brahma_scaled,
    brahma_square, brahma_scaled_mirror, brahma_square_mirror, brahma_k_left_mirror,
    brahma_k_sum_mirror, brahma_k_sum_right_mirror, expand_all, leaf_count, norm_mul_at,
    norm_mul_at_mirror, norm_mul_at_unconditional, norm_mul_imag, norm_mul_real, norm_nat_swap,
    norm_nat_total, same_terms_flat,
};
use crate::kernel::{
    add_congr, assume, imp_intro, mul_congr, or_elim, or_intro_left, or_intro_right, refl, sym,
    trans, Error, Expr, Prop, Thm,
};
use crate::kernel::{Error, Expr, Prop, Thm};
use crate::recorder::{add_congr, assume, imp_elim, imp_intro, mul_congr, or_elim, or_intro_left, or_intro_right, refl, sym, trans};
use crate::peano;

/// `e` with every `Lit(2) * t` written as `t + t`, and the proof.
///
/// The prover does not fold numerals, so `Lit(2) * (u * v)` and
/// `(u * v) + (u * v)` are different leaves and a comparison across them fails
/// with a term count that is off by one.
fn unfold_two(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Mul(a, b) => {
            if let Expr::Lit(2) = **a {
                let t = b.as_ref().clone();
                return Ok((t.clone() + t.clone(), peano::two_mul_at(&t)?));
            }
            let (a2, pa) = unfold_two(a)?;
            let (b2, pb) = unfold_two(b)?;
            Ok((a2.clone() * b2.clone(), mul_congr(&pa, &pb)?))
        }
        Expr::Add(a, b) => {
            let (a2, pa) = unfold_two(a)?;
            let (b2, pb) = unfold_two(b)?;
            Ok((a2 + b2, add_congr(&pa, &pb)?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(e)?)) },
    }
}

/// `lhs = rhs` by unfolding the doubled products, opening every bracket and
/// comparing the monomials.
fn by_expansion(lhs: &Expr, rhs: &Expr) -> Result<(Expr, Thm), Error> {
    let (l1, pl) = unfold_two(lhs)?;
    let (r1, pr) = unfold_two(rhs)?;
    let (l2, pe) = expand_all(&l1)?;
    let (r2, pf) = expand_all(&r1)?;
    let core = same_terms_flat(&l2, &r2)?;
    let t = peano::chain(&[pl, pe, core, sym(&pf)?, sym(&pr)?])?;
    Ok((rhs.clone(), t))
}

fn positive(p: &Expr, q: &Expr, r: &Expr, s: &Expr) -> Expr {
    (p.clone() * p.clone())
        + (q.clone() * q.clone())
        + ((r.clone() * r.clone()) + (s.clone() * s.clone()))
        + ((p.clone() * s.clone()) + (q.clone() * r.clone()))
}

fn negative(p: &Expr, q: &Expr, r: &Expr, s: &Expr) -> Expr {
    (Expr::lit(2) * (p.clone() * q.clone()))
        + ((p.clone() * r.clone()) + (q.clone() * s.clone()))
        + (Expr::lit(2) * (r.clone() * s.clone()))
}

/// `4 * N(x, y) = (2x - y)^2 + 3y^2`, cleared of the division:
/// `(a+b)^2 + 4b^2 = a^2 + 3b^2 + 2ab + 2b^2`, two variables.
///
/// The forward direction is `(x, y) -> (2x - y, y)`, which divides by nothing,
/// so this needs no parity condition. Measured 2,851.
pub fn transform() -> Result<usize, Error> {
    transform_statement(&Expr::var("a"), &Expr::var("b")).map(|t| t.steps())
}

/// `(a+b)^2 + 4b^2 = a^2 + 3b^2 + 2ab + 2b^2` for the two variables given.
fn transform_statement(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let bb = b.clone() * b.clone();
    let ab = a.clone() * b.clone();
    let lhs = (a.clone() + b.clone()) * (a.clone() + b.clone())
        + ((bb.clone() + bb.clone()) + (bb.clone() + bb.clone()));
    let rhs = (a.clone() * a.clone())
        + ((bb.clone() + bb.clone()) + bb.clone())
        + (ab.clone() + ab.clone())
        + (bb.clone() + bb.clone());
    Ok(by_expansion(&lhs, &rhs)?.1)
}

/// `occurrences` of the transform, for the comparison note.
pub fn transform_occurrences() -> Result<usize, Error> {
    transform_statement(&Expr::var("a"), &Expr::var("b")).map(|t| t.occurrences())
}

/// `N(-z) = N(z)`, `N(wz) = N(z)`, `N(w^2 z) = N(z)` at four naturals, i.e. two
/// integers. Measured 2,091 / 13,364 / 60,544.
///
/// The second is cheaper than the third: `w^2 z` is two rotations, so applying
/// the `w` lemma twice (2 x 13,364 = 26,728) beats opening the doubled map.
pub fn norm_symmetries() -> Result<(usize, usize, usize), Error> {
    let v = |n: &str| Expr::var(n);
    let (p, q, r, s) = (v("p"), v("q"), v("r"), v("s"));
    let ps = p.clone() + s.clone();
    let qr = q.clone() + r.clone();
    let neg = by_expansion(
        &(positive(&p, &q, &r, &s) + negative(&q, &p, &s, &r)),
        &(positive(&q, &p, &s, &r) + negative(&p, &q, &r, &s)),
    )?.1;
    let om = by_expansion(
        &(positive(&p, &q, &r, &s) + negative(&s, &r, &ps, &qr)),
        &(positive(&s, &r, &ps, &qr) + negative(&p, &q, &r, &s)),
    )?.1;
    let (a1, a2, b1, b2) = (
        qr.clone(),
        ps.clone(),
        s.clone() + qr.clone(),
        r.clone() + ps.clone(),
    );
    let om2 = by_expansion(
        &(positive(&p, &q, &r, &s) + negative(&a1, &a2, &b1, &b2)),
        &(positive(&a1, &a2, &b1, &b2) + negative(&p, &q, &r, &s)),
    )?.1;
    Ok((neg.steps(), om.steps(), om2.steps()))
}

/// The witness split's collapsing case: from `t + k = ac` and `ac = t`, derive
/// `k = 0`. Measured 170, which contradicts `k > 0` in one more step.
///
/// The two cases share this derivation. `2x' - y' = 0` gives `AC - 3BD = 0`, so
/// `k = 0` and `norm_mul_at`'s hypothesis collapses to `ac = ac`; `k > 0` gives
/// the contradiction. Its parts: `trans` 3, the two commutations 40 + 40,
/// `add_cancel_at` 75.
pub fn witness_collapse() -> Result<usize, Error> {
    let v = |n: &str| Expr::var(n);
    let (t, k, ac, zero) = (v("t"), v("k"), v("ac"), Expr::lit(0));
    let h1 = assume(Prop::Eq(t.clone() + k.clone(), ac.clone()))?;
    let h2 = assume(Prop::Eq(ac, t.clone()))?;
    let s = trans(&h1, &h2)?;
    let z = peano::add_zero_at(&t)?;
    let both = trans(&s, &sym(&z)?)?;
    let l = peano::add_comm_at(&t, &k)?;
    let r = peano::add_comm_at(&t, &zero)?;
    let s1 = trans(&sym(&l)?, &both)?;
    let s2 = trans(&s1, &r)?;
    let c = peano::add_cancel_at(&k, &zero, &t)?;
    Ok(imp_elim(&c, &s2)?.steps())
}

/// `or_elim` costs 1 step. Nothing is saved by avoiding it: every route needs it
/// because `norm_nat_total` returns a disjunction. Measured 1.
pub fn or_elim_cost() -> Result<usize, Error> {
    let v = |n: &str| Expr::var(n);
    let p = Prop::Eq(v("p"), v("p"));
    let q = Prop::Eq(v("q"), v("q"));
    let or = Prop::Or(Box::new(p.clone()), Box::new(q.clone()));
    let o = assume(or)?;
    let l = imp_intro(&p, &or_intro_left(&assume(p.clone())?, &q)?)?;
    let r = imp_intro(&q, &or_intro_right(&p, &assume(q.clone())?)?)?;
    let t = or_elim(&o, &l, &r)?;
    Ok(t.steps() - o.steps() - l.steps() - r.steps())
}

/// The whole table. Each row is `name, steps, occurrences, carrier`.
///
/// `steps` is `Thm::steps`, the canonical counter: it walks the derivation and
/// counts each record once. `occurrences` counts a lemma once per use, so a
/// lemma used three times reads three times there and once in `steps`. Report
/// `steps`; `occurrences` is printed only so the two are never confused again.
pub fn report() -> Result<Vec<(&'static str, usize, usize, &'static str)>, Error> {
    let v = |n: &str| Expr::var(n);
    let (a, b, c, d) = (v("a"), v("b"), v("c"), v("d"));
    let mut rows: Vec<(&'static str, usize, usize, &'static str)> = Vec::new();
    rows.push(("transform 4N=(2x-y)^2+3y^2", transform()?, transform_occurrences()?, "2 vars"));
    let (neg, om, om2) = norm_symmetries()?;
    rows.push(("N(-z)=N(z)", neg, 0, "2 integers"));
    rows.push(("N(wz)=N(z)", om, 0, "2 integers"));
    rows.push(("N(w^2z)=N(z) direct", om2, 0, "2 integers"));
    rows.push(("three symmetries by composition", neg + om + om, 0, "2 integers"));
    rows.push(("norm_mul_at (hyp 3bd+k=ac)", norm_mul_at(&a, &b, &c, &d, &v("k"))?.steps(), norm_mul_at(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma", brahma(&a, &b, &c, &d)?.steps(), brahma(&a, &b, &c, &d)?.occurrences(), "4 naturals"));
    rows.push(("brahma_left_norm", brahma_left_norm(&a, &b, &c, &d)?.steps(), brahma_left_norm(&a, &b, &c, &d)?.occurrences(), "4 naturals"));
    rows.push(("brahma_right_norm", brahma_right_norm(&a, &b, &c, &d)?.steps(), brahma_right_norm(&a, &b, &c, &d)?.occurrences(), "4 naturals"));
    rows.push(("brahma_square", brahma_square(&a, &b, &c, &d, &v("k"))?.steps(), brahma_square(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma_scaled", brahma_scaled(&a, &b, &c, &d, &v("k"))?.steps(), brahma_scaled(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma_k_left", brahma_k_left(&a, &b, &c, &d, &v("k"))?.steps(), brahma_k_left(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma_k_sum", brahma_k_sum(&a, &b, &c, &d, &v("k"))?.steps(), brahma_k_sum(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma_square_mirror", brahma_square_mirror(&a, &b, &c, &d, &v("k"))?.steps(), brahma_square_mirror(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma_scaled_mirror", brahma_scaled_mirror(&a, &b, &c, &d, &v("k"))?.steps(), brahma_scaled_mirror(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma_k_left_mirror", brahma_k_left_mirror(&a, &b, &c, &d, &v("k"))?.steps(), brahma_k_left_mirror(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma_k_sum_right_mirror", brahma_k_sum_right_mirror(&a, &b, &c, &d, &v("k"))?.steps(), brahma_k_sum_right_mirror(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("brahma_k_sum_mirror", brahma_k_sum_mirror(&a, &b, &c, &d, &v("k"))?.steps(), brahma_k_sum_mirror(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("norm_mul_at_mirror (hyp ac+k=3bd)", norm_mul_at_mirror(&a, &b, &c, &d, &v("k"))?.steps(), norm_mul_at_mirror(&a, &b, &c, &d, &v("k"))?.occurrences(), "4 naturals"));
    rows.push(("norm_mul_at_unconditional", norm_mul_at_unconditional(&a, &b, &c, &d)?.steps(), norm_mul_at_unconditional(&a, &b, &c, &d)?.occurrences(), "4 naturals"));
    rows.push(("norm_nat_total", norm_nat_total()?.steps(), norm_nat_total()?.occurrences(), "2 naturals"));
    rows.push(("norm_nat_swap", norm_nat_swap()?.steps(), norm_nat_swap()?.occurrences(), "2 naturals"));
    rows.push(("norm_mul_real", norm_mul_real()?.steps(), norm_mul_real()?.occurrences(), "2 naturals"));
    rows.push(("norm_mul_imag", norm_mul_imag()?.steps(), norm_mul_imag()?.occurrences(), "2 naturals"));
    rows.push(("witness collapse k=0", witness_collapse()?, 0, "2 naturals"));
    rows.push(("or_elim", or_elim_cost()?, 0, "any"));
    // same_terms_flat regressions
    let cases: [(&'static str, Expr, Expr); 3] = [
        ("same_terms_flat a+0 vs a", a.clone() + Expr::lit(0), a.clone()),
        ("same_terms_flat two vars", a.clone() * b.clone(), b.clone() * a.clone()),
        (
            "same_terms_flat 3 factors",
            a.clone() * b.clone() * c.clone(),
            c.clone() * b.clone() * a.clone(),
        ),
    ];
    for (name, l, r) in cases {
        rows.push((name, same_terms_flat(&l, &r)?.steps(), 0, "products"));
    }
    Ok(rows)
}

/// The leaf count of both sides of the transform, to show the term counts match.
pub fn transform_leaf_counts() -> Result<(usize, usize), Error> {
    let v = |n: &str| Expr::var(n);
    let (a, b) = (v("a"), v("b"));
    let bb = b.clone() * b.clone();
    let ab = a.clone() * b.clone();
    let lhs = (a.clone() + b.clone()) * (a.clone() + b.clone())
        + ((bb.clone() + bb.clone()) + (bb.clone() + bb.clone()));
    let rhs = (a.clone() * a.clone())
        + ((bb.clone() + bb.clone()) + bb.clone())
        + (ab.clone() + ab.clone())
        + (bb.clone() + bb.clone());
    let (l1, _) = unfold_two(&lhs)?;
    let (r1, _) = unfold_two(&rhs)?;
    let (l2, _) = expand_all(&l1)?;
    let (r2, _) = expand_all(&r1)?;
    Ok((leaf_count(&l2), leaf_count(&r2)))
}
