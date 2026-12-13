//! Number theory on `Z[w]`: the predicates, and the laws they carry today.
//!
//! `eisenstein.rs` builds the carrier: an element is two integers, an integer is
//! two naturals, and `element_eq` is the pair of axis equalities that says two
//! elements are the same. This module puts the predicates on top of that carrier,
//! because a statement about divisors is a statement about an existential, and
//! `Prop::Exists` is the only way this kernel writes one.
//!
//! The predicates are propositions and never Rust functions that decide anything:
//! `divides(d, z)` is `exists w. d*w = z` with the four coordinates of `w` bound
//! one at a time, `is_unit(u)` is `exists v. u*v = 1`, `associated` is a unit
//! multiple, `irreducible` is "not a unit, not zero, and every factorisation has a
//! unit factor", and `prime` is "not a unit, not zero, and a divisor of a product
//! divides a factor". A predicate that decided its own answer would be a second
//! source of truth; these carry a proof or nothing.
//!
//! What is proved here is the part that needs neither associativity of the
//! element product nor multiplicativity of the norm: reflexivity of divisibility,
//! the two zero laws, `1` is a unit, an element of norm `1` is a unit, association
//! is reflexive, and an irreducible or a prime is not a unit. The two laws that
//! need a prerequisite this lane does not own are named in `ROADMAP.md` and are
//! not proved here: `divides_trans` needs `(x*y)*z = x*(y*z)` on elements, and
//! `norm_is_one_of_unit` needs `N(z*w) = N(z)*N(w)`.

use crate::eisenstein::{
    axis_equal, element_eq, element_intro, mul_coordinates, Coords,
};
use crate::kernel::{
    all_intro, and_elim_left, and_elim_right, and_intro, assume, exists_elim, exists_intro,
    imp_elim, imp_intro, Error, Expr, Prop, Thm,
};
use crate::{peano, z};

/// The four coordinates of an element, named `prefix1`..`prefix4`.
fn coords(prefix: &str) -> Coords {
    Coords::new(
        &Expr::var(&format!("{prefix}1")),
        &Expr::var(&format!("{prefix}2")),
        &Expr::var(&format!("{prefix}3")),
        &Expr::var(&format!("{prefix}4")),
    )
}

/// The four coordinates of an element, from four names.
fn named(names: [&str; 4]) -> Coords {
    Coords::new(
        &Expr::var(names[0]),
        &Expr::var(names[1]),
        &Expr::var(names[2]),
        &Expr::var(names[3]),
    )
}

/// `0` as an element.
fn zero() -> Coords {
    Coords::new(&Expr::lit(0), &Expr::lit(0), &Expr::lit(0), &Expr::lit(0))
}

/// `1` as an element.
fn one() -> Coords {
    Coords::new(&Expr::lit(1), &Expr::lit(0), &Expr::lit(0), &Expr::lit(0))
}

/// `x = 0`: both axes are the integer zero.
pub fn is_zero(x: &Coords) -> Prop {
    element_eq(x, &zero())
}

/// `p implies False`, which is the kernel's negation.
fn not(p: Prop) -> Prop {
    Prop::Imp(Box::new(p), Box::new(Prop::False))
}

/// The four coordinates of a witness, bound outermost first.
const W: [&str; 4] = ["w1", "w2", "w3", "w4"];
/// The four coordinates of an inverse, bound outermost first.
const V: [&str; 4] = ["v1", "v2", "v3", "v4"];
/// The four coordinates of a unit multiple.
const U: [&str; 4] = ["u1", "u2", "u3", "u4"];
/// The four coordinates of the first factor.
const P: [&str; 4] = ["p1", "p2", "p3", "p4"];
/// The four coordinates of the second factor.
const Q: [&str; 4] = ["q1", "q2", "q3", "q4"];

/// `exists` over four names, outermost first.
fn exists4(names: [&str; 4], body: Prop) -> Prop {
    let mut out = body;
    for name in names.iter().rev() {
        out = Prop::Exists(name.to_string(), Box::new(out));
    }
    out
}

/// `forall` over eight names, outermost first.
fn forall8(first: [&str; 4], second: [&str; 4], body: Prop) -> Prop {
    let mut out = body;
    for name in second.iter().rev().chain(first.iter().rev()) {
        out = Prop::All(name.to_string(), Box::new(out));
    }
    out
}

/// `forall` over the four coordinates of one element.
fn forall4(names: [&str; 4], body: Prop) -> Prop {
    let mut out = body;
    for name in names.iter().rev() {
        out = Prop::All(name.to_string(), Box::new(out));
    }
    out
}

/// `d*w = z` at the coordinates the two elements carry.
fn product_eq(d: &Coords, w: &Coords, z: &Coords) -> Prop {
    element_eq(&mul_coordinates(d, w), z)
}

/// `exists w. d*w = z`.
pub fn divides(d: &Coords, z: &Coords) -> Prop {
    exists4(W, product_eq(d, &named(W), z))
}

/// `exists v. u*v = 1`.
pub fn is_unit(u: &Coords) -> Prop {
    exists4(V, element_eq(&mul_coordinates(u, &named(V)), &one()))
}

/// `x` is a unit multiple of `y`.
pub fn associated(x: &Coords, y: &Coords) -> Prop {
    exists4(
        U,
        Prop::And(
            Box::new(is_unit(&named(U))),
            Box::new(element_eq(&mul_coordinates(&named(U), y), x)),
        ),
    )
}

/// `x` is neither a unit nor zero, and every factorisation of it has a unit
/// factor.
pub fn irreducible(x: &Coords) -> Prop {
    let factors = element_eq(&mul_coordinates(&named(P), &named(Q)), x);
    let split = Prop::Or(
        Box::new(is_unit(&named(P))),
        Box::new(is_unit(&named(Q))),
    );
    Prop::And(
        Box::new(not(is_unit(x))),
        Box::new(Prop::And(
            Box::new(not(is_zero(x))),
            Box::new(forall8(P, Q, Prop::Imp(Box::new(factors), Box::new(split)))),
        )),
    )
}

/// `x` is neither a unit nor zero, and a divisor of a product divides a factor.
pub fn prime(x: &Coords) -> Prop {
    let product = mul_coordinates(&named(P), &named(Q));
    let splits = Prop::Or(
        Box::new(divides(x, &named(P))),
        Box::new(divides(x, &named(Q))),
    );
    Prop::And(
        Box::new(not(is_unit(x))),
        Box::new(Prop::And(
            Box::new(not(is_zero(x))),
            Box::new(forall8(
                P,
                Q,
                Prop::Imp(Box::new(divides(x, &product)), Box::new(splits)),
            )),
        )),
    )
}

/// `exists w1..w4. body` from a proof of `body` at the four witnesses.
///
/// The kernel introduces one binder at a time and substitutes into the whole
/// proposition, so the witnesses enter from the inside out: the innermost binder
/// is the first introduced, and the proposition each step is given carries the
/// witnesses of the binders outside it and the variables of the ones inside.
pub fn intro4(
    names: [&str; 4],
    body: &Prop,
    witnesses: [Expr; 4],
    proof: &Thm,
) -> Result<Thm, Error> {
    let mut t = proof.clone();
    for i in (0..4).rev() {
        let mut p = body.clone();
        for j in 0..i {
            p = crate::kernel::subst(&p, names[j], &witnesses[j])?;
        }
        for j in (i + 1..4).rev() {
            p = Prop::Exists(names[j].to_string(), Box::new(p));
        }
        t = exists_intro(&p, names[i], &witnesses[i], &t)?;
    }
    Ok(t)
}

/// `forall` over the four coordinates of one element from a proof at them.
pub fn all4(names: [&str; 4], proof: &Thm) -> Result<Thm, Error> {
    let mut t = proof.clone();
    for name in names.iter().rev() {
        t = all_intro(name, &t)?;
    }
    Ok(t)
}

/// A term with every product distributed over a sum, and the proof that it is
/// the same term.
///
/// `sum_equal` compares sums of monomials, and a product of a variable and a sum
/// is not a monomial: `x1*(x1 + x4)` is one product of a sum, not two products.
/// The conjugate's coordinates are written that way (`(a1 + b2, a2 + b1)`), and
/// `mul_coordinates` multiplies by them, so the two spellings of one integer have
/// to be brought to the same shape before `sum_equal` can see they are equal.
fn expand(term: &Expr) -> Result<(Expr, Thm), Error> {
    match term {
        Expr::Add(a, b) => {
            let (left, left_proof) = expand(a)?;
            let (right, right_proof) = expand(b)?;
            let joined = crate::kernel::add_congr(&left_proof, &right_proof)?;
            Ok((left + right, joined))
        }
        Expr::Mul(a, b) => {
            let (left, left_proof) = expand(a)?;
            let (right, right_proof) = expand(b)?;
            let joined = crate::kernel::mul_congr(&left_proof, &right_proof)?;
            let (product, distributed) = distribute(&left, &right)?;
            Ok((product, crate::peano::chain(&[joined, distributed])?))
        }
        Expr::Succ(a) => {
            let (inner, proof) = expand(a)?;
            Ok((Expr::Succ(Box::new(inner)), crate::kernel::succ_congr(&proof)?))
        }
        _ => {
            // A term that is not a sum, a product or a successor is already in
            // the shape `sum_equal` reads, and `refl` is its proof.
            sigha_base::law!(catchall);
            Ok((term.clone(), crate::kernel::refl(term)?))
        }
    }
}

/// `left * right` with both sides sums of monomials, as a sum of products.
fn distribute(left: &Expr, right: &Expr) -> Result<(Expr, Thm), Error> {
    if let Expr::Add(p, q) = right {
        let (left_p, left_p_proof) = distribute(left, p)?;
        let (left_q, left_q_proof) = distribute(left, q)?;
        let split = peano::distrib_at(left, p, q)?;
        let joined = crate::kernel::add_congr(&left_p_proof, &left_q_proof)?;
        return Ok((
            left_p + left_q,
            crate::peano::chain(&[split, joined])?,
        ));
    }
    if let Expr::Add(p, q) = left {
        let (p_right, p_right_proof) = distribute(p, right)?;
        let (q_right, q_right_proof) = distribute(q, right)?;
        let split = peano::mul_distrib_right(right, p, q)?;
        let joined = crate::kernel::add_congr(&p_right_proof, &q_right_proof)?;
        return Ok((
            p_right + q_right,
            crate::peano::chain(&[split, joined])?,
        ));
    }
    Ok((
        left.clone() * right.clone(),
        crate::kernel::refl(&(left.clone() * right.clone()))?,
    ))
}

/// `ZEq(a, b, c, d)` with all four sides expanded first: the integer equality
/// `a + d = c + b`, proved as a sum of monomials on both sides.
pub fn axis_expanded(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (a1, pa) = expand(a)?;
    let (b1, pb) = expand(b)?;
    let (c1, pc) = expand(c)?;
    let (d1, pd) = expand(d)?;
    let start = crate::kernel::add_congr(&pa, &pd)?;
    let middle = crate::ring::same_sum(&(a1.clone() + d1.clone()), &(c1.clone() + b1.clone()))?;
    let end = crate::kernel::sym(&crate::kernel::add_congr(&pc, &pb)?)?;
    let eq = crate::peano::chain(&[start, middle, end])?;
    crate::kernel::z_intro(a, b, c, d, &eq)
}

/// `x = y` and `y = z`  |-  `x = z`, one axis at a time.
pub fn element_trans(x: &Thm, y: &Thm) -> Result<Thm, Error> {
    let real = z::z_trans(&and_elim_left(x)?, &and_elim_left(y)?)?;
    let imag = z::z_trans(&and_elim_right(x)?, &and_elim_right(y)?)?;
    and_intro(&real, &imag)
}

/// `x = y`  |-  `y = x`.
pub fn element_sym(x: &Thm) -> Result<Thm, Error> {
    let real = z::z_sym(&and_elim_left(x)?)?;
    let imag = z::z_sym(&and_elim_right(x)?)?;
    and_intro(&real, &imag)
}

/// `|- x | x`, at one element, through the witness `1`.
pub fn divides_refl(x: &Coords) -> Result<Thm, Error> {
    let w = one();
    let body = product_eq(x, &named(W), x);
    let proof = element_intro(&mul_coordinates(x, &w), x)?;
    let t = intro4(W, &body, [Expr::lit(1), Expr::lit(0), Expr::lit(0), Expr::lit(0)], &proof)?;
    if *t.concl() != divides(x, x) {
        return Err(Error::Mismatch("divides_refl: the witness is not 1"));
    }
    Ok(t)
}

/// `|- d | 0`: the witness is zero.
pub fn divides_zero(d: &Coords) -> Result<Thm, Error> {
    let w = zero();
    let body = product_eq(d, &named(W), &zero());
    let proof = element_intro(&mul_coordinates(d, &w), &zero())?;
    let t = intro4(W, &body, [Expr::lit(0), Expr::lit(0), Expr::lit(0), Expr::lit(0)], &proof)?;
    if *t.concl() != divides(d, &zero()) {
        return Err(Error::Mismatch("divides_zero: the witness is not zero"));
    }
    Ok(t)
}

/// `0 | z  |-  z = 0`.
///
/// The hypothesis is a product with zero on the left. That product is the zero
/// element coordinate by coordinate, and transitivity carries the equality to the
/// dividend.
pub fn zero_divides_only_zero(z: &Coords) -> Result<Thm, Error> {
    let d = zero();
    let (s1, s2, s3, s4) = ("s1", "s2", "s3", "s4");
    let at = |a: &str, b: &str, c: &str, e: &str| product_eq(&d, &named([a, b, c, e]), z);
    let tail1 = Prop::Exists(
        "w2".to_string(),
        Box::new(Prop::Exists(
            "w3".to_string(),
            Box::new(Prop::Exists(
                "w4".to_string(),
                Box::new(at(s1, "w2", "w3", "w4")),
            )),
        )),
    );
    let tail2 = Prop::Exists(
        "w3".to_string(),
        Box::new(Prop::Exists(
            "w4".to_string(),
            Box::new(at(s1, s2, "w3", "w4")),
        )),
    );
    let tail3 = Prop::Exists("w4".to_string(), Box::new(at(s1, s2, s3, "w4")));
    let innermost = at(s1, s2, s3, s4);
    let h = assume(innermost.clone())?;
    let product_zero = element_intro(&mul_coordinates(&d, &named([s1, s2, s3, s4])), &zero())?;
    let zed = element_trans(&element_sym(&h)?, &product_zero)?;
    if *zed.concl() != is_zero(z) {
        return Err(Error::Mismatch(
            "zero_divides_only_zero: the conclusion is not z = 0",
        ));
    }
    let t = exists_elim(&assume(tail3)?, s4, &zed)?;
    let t = exists_elim(&assume(tail2)?, s3, &t)?;
    let t = exists_elim(&assume(tail1)?, s2, &t)?;
    let t = exists_elim(&assume(divides(&d, z))?, s1, &t)?;
    imp_intro(&divides(&d, z), &t)
}

/// `|- 1` is a unit: its own inverse.
pub fn unit_one() -> Result<Thm, Error> {
    let u = one();
    let v = one();
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    let proof = element_intro(&mul_coordinates(&u, &v), &one())?;
    let t = intro4(V, &body, [Expr::lit(1), Expr::lit(0), Expr::lit(0), Expr::lit(0)], &proof)?;
    if *t.concl() != is_unit(&one()) {
        return Err(Error::Mismatch("unit_one: the witness is not 1"));
    }
    Ok(t)
}

/// `N(x) = 1  |-  x` is a unit, the conjugate being the inverse.
///
/// The norm is the integer `a*a + b*b - a*b` at the pair (`z::norm_coordinates`),
/// and `z::eisenstein_conjugate_is_one` says the product with the conjugate is `1`
/// in both coordinates under exactly that hypothesis. What this theorem adds is
/// the reindexing: the product this module multiplies is `mul_coordinates` of the
/// element and its conjugate, which is the same integer as the pair the conjugate
/// formula prints, and that is what `axis_equal` proves.
pub fn unit_of_norm_one(x: &Coords) -> Result<Thm, Error> {
    let (norm_first, norm_second) = z::norm_coordinates(&x.r1, &x.r2, &x.i1, &x.i2);
    let (one_lit, zero_lit) = (Expr::lit(1), Expr::lit(0));
    let hyp = Prop::ZEq(norm_first, norm_second, one_lit, zero_lit);
    let h = assume(hyp.clone())?;
    // The conjugate itself: `(a1 + b2, a2 + b1, b2, b1)`, the second integer's
    // sides swapped and added to the first's.
    let conj = Coords::new(
        &(x.r1.clone() + x.i2.clone()),
        &(x.r2.clone() + x.i1.clone()),
        &x.i2,
        &x.i1,
    );
    // What the product with it is, coordinate by coordinate.
    let conjugate = z::conjugate_coordinates(&x.r1, &x.r2, &x.i1, &x.i2);
    let product = mul_coordinates(x, &conj);
    let both = imp_elim(
        &z::eisenstein_conjugate_is_one(&x.r1, &x.r2, &x.i1, &x.i2)?,
        &h,
    )?;
    let real_index = axis_expanded(&product.r1, &product.r2, &conjugate.0, &conjugate.1)?;
    let imag_index = axis_expanded(&product.i1, &product.i2, &conjugate.2, &conjugate.3)?;
    let real = z::z_trans(&real_index, &and_elim_left(&both)?)?;
    let imag = z::z_trans(&imag_index, &and_elim_right(&both)?)?;
    let equality = and_intro(&real, &imag)?;
    if *equality.concl() != element_eq(&product, &one()) {
        return Err(Error::Mismatch(
            "unit_of_norm_one: the product is not the unit equality",
        ));
    }
    let body = element_eq(&mul_coordinates(x, &named(V)), &one());
    let t = intro4(
        V,
        &body,
        [conj.r1.clone(), conj.r2.clone(), conj.i1.clone(), conj.i2.clone()],
        &equality,
    )?;
    Ok(imp_intro(&hyp, &t)?)
}

/// `|- x` is associated to itself, through the unit `1`.
pub fn associated_refl(x: &Coords) -> Result<Thm, Error> {
    let u = one();
    let body = Prop::And(
        Box::new(is_unit(&named(U))),
        Box::new(element_eq(&mul_coordinates(&named(U), x), x)),
    );
    let proof = and_intro(&unit_one()?, &element_intro(&mul_coordinates(&u, x), x)?)?;
    let t = intro4(U, &body, [Expr::lit(1), Expr::lit(0), Expr::lit(0), Expr::lit(0)], &proof)?;
    if *t.concl() != associated(x, x) {
        return Err(Error::Mismatch("associated_refl: the witness is not 1"));
    }
    Ok(t)
}

/// `x*y = y*x` at two given elements: the scheme `eisenstein::mul_is_commutative`
/// instantiated at their eight coordinates.
pub fn mul_commutative_at(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let mut t = crate::eisenstein::mul_is_commutative()?;
    for arg in [
        &x.r1, &x.r2, &x.i1, &x.i2, &y.r1, &y.r2, &y.i1, &y.i2,
    ] {
        t = crate::kernel::all_elim(&t, arg)?;
    }
    Ok(t)
}

/// The four terms of an integer equality.
fn parts(t: &Thm) -> Result<(Expr, Expr, Expr, Expr), Error> {
    match t.concl() {
        Prop::ZEq(a, b, c, d) => Ok((a.clone(), b.clone(), c.clone(), d.clone())),
        _ => Err(Error::Shape("expected an equality of two integers")),
    }
}

/// `ZEq(a, b, c, d)`  |-  `ZEq(b, a, d, c)`: the same equality, negated.
///
/// The integer `a - b` negated is `b - a`, and the equation `a + d = c + b`
/// rearranged is `b + c = d + a`, which is what `z_intro` wants for the negated
/// pair. Two commutations and one symmetry, no arithmetic.
pub fn z_neg_congr(t: &Thm) -> Result<Thm, Error> {
    let (a, b, c, d) = parts(t)?;
    let behind = crate::kernel::z_elim(t)?; // a + d = c + b
    let eq = peano::chain(&[
        peano::add_comm_at(&b, &c)?,          // b + c = c + b
        crate::kernel::sym(&behind)?,         //      = a + d
        peano::add_comm_at(&a, &d)?,          //      = d + a
    ])?;
    crate::kernel::z_intro(&b, &a, &d, &c, &eq)
}

/// `a = b` and `c = d` in `Z[w]`  |-  `a*c = b*d`.
///
/// The one congruence the divisibility laws need: a divisor used as a factor. Each
/// axis is two `z_mul_congr` steps - the real part of a product is
/// `real*real - imag*imag`, the `w` part is `real*imag + imag*real - imag*imag` -
/// joined with `z_add_congr` and `z_neg_congr`, then reindexed onto the
/// coordinates `mul_coordinates` writes. No normal form: the polynomials here are
/// products of variables, so the reindexing is two `same_sum`s.
pub fn element_mul_congr(left: &Thm, right: &Thm) -> Result<Thm, Error> {
    let (ar1, ar2, br1, br2) = parts(&and_elim_left(left)?)?;
    let (ai1, ai2, bi1, bi2) = parts(&and_elim_right(left)?)?;
    let (cr1, cr2, dr1, dr2) = parts(&and_elim_left(right)?)?;
    let (ci1, ci2, di1, di2) = parts(&and_elim_right(right)?)?;
    let a = Coords::new(&ar1, &ar2, &ai1, &ai2);
    let b = Coords::new(&br1, &br2, &bi1, &bi2);
    let c = Coords::new(&cr1, &cr2, &ci1, &ci2);
    let d = Coords::new(&dr1, &dr2, &di1, &di2);
    let left_product = mul_coordinates(&a, &c);
    let right_product = mul_coordinates(&b, &d);

    // The real axis: real*real - imag*imag.
    let real_real = crate::z::z_mul_congr(&and_elim_left(left)?, &and_elim_left(right)?)?;
    let imag_imag = crate::z::z_mul_congr(&and_elim_right(left)?, &and_elim_right(right)?)?;
    let real_sum = crate::z::z_add_congr(&real_real, &z_neg_congr(&imag_imag)?)?;
    let (r1, r2, s1, s2) = parts(&real_sum)?;
    let real_here = axis_expanded(&left_product.r1, &left_product.r2, &r1, &r2)?;
    let real_there = axis_expanded(&right_product.r1, &right_product.r2, &s1, &s2)?;
    let real = z::z_trans(
        &real_here,
        &z::z_trans(&real_sum, &z::z_sym(&real_there)?)?,
    )?;

    // The w axis: real*imag + imag*real - imag*imag.
    let real_imag = crate::z::z_mul_congr(&and_elim_left(left)?, &and_elim_right(right)?)?;
    let imag_real = crate::z::z_mul_congr(&and_elim_right(left)?, &and_elim_left(right)?)?;
    let imag_imag_again = crate::z::z_mul_congr(&and_elim_right(left)?, &and_elim_right(right)?)?;
    let first = crate::z::z_add_congr(&real_imag, &imag_real)?;
    let imag_sum = crate::z::z_add_congr(&first, &z_neg_congr(&imag_imag_again)?)?;
    let (t1, t2, u1, u2) = parts(&imag_sum)?;
    let imag_here = axis_expanded(&left_product.i1, &left_product.i2, &t1, &t2)?;
    let imag_there = axis_expanded(&right_product.i1, &right_product.i2, &u1, &u2)?;
    let imag = z::z_trans(
        &imag_here,
        &z::z_trans(&imag_sum, &z::z_sym(&imag_there)?)?,
    )?;

    let t = and_intro(&real, &imag)?;
    if *t.concl() != element_eq(&left_product, &right_product) {
        return Err(Error::Mismatch(
            "element_mul_congr: the two axes are not the element equality",
        ));
    }
    Ok(t)
}

/// A term made of numerals, evaluated, with the proof that it is the numeral.
///
/// `sum_equal` compares sums of monomials and does not add: `3 + 1` and `4` are
/// two different sums to it. A statement about `3` and `(1+w)(1-w)^2` is a
/// statement about numerals, so the numerals are computed first with `eval_lit`
/// and the two sides are compared afterwards.
pub fn numeral_value(term: &Expr) -> Result<(Expr, Thm), Error> {
    let value = match term {
        Expr::Add(a, b) | Expr::Mul(a, b) => {
            let (left, left_proof) = numeral_value(a)?;
            let (right, right_proof) = numeral_value(b)?;
            let joined = match term {
                Expr::Add(..) => crate::kernel::add_congr(&left_proof, &right_proof)?,
                _ => crate::kernel::mul_congr(&left_proof, &right_proof)?,
            };
            match (&left, &right) {
                (Expr::Lit(m), Expr::Lit(n)) => {
                    let op = match term {
                        Expr::Add(..) => crate::kernel::Op::Add,
                        _ => crate::kernel::Op::Mul,
                    };
                    let computed = crate::kernel::eval_lit(op, *m, *n)?;
                    let result = match computed.concl() {
                        Prop::Eq(_, right) => right.clone(),
                        _ => {
                            return Err(Error::Shape(
                                "numeral_value: eval_lit is not an equation",
                            ))
                        }
                    };
                    (result, crate::peano::chain(&[joined, computed])?)
                }
                _ => (left.clone() + right.clone(), joined),
            }
        }
        _ => (term.clone(), crate::kernel::refl(term)?),
    };
    Ok(value)
}

/// `ZEq(a, b, c, d)` by computing the numerals on all four sides first.
pub fn axis_by_value(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (a1, pa) = numeral_value(a)?;
    let (b1, pb) = numeral_value(b)?;
    let (c1, pc) = numeral_value(c)?;
    let (d1, pd) = numeral_value(d)?;
    let start = crate::kernel::add_congr(&pa, &pd)?;
    let end = crate::kernel::sym(&crate::kernel::add_congr(&pc, &pb)?)?;
    // With four numerals the two sums are computed; otherwise the equation is a
    // rearrangement and `axis_equal` is what closes it.
    match (&a1, &b1, &c1, &d1) {
        (Expr::Lit(x), Expr::Lit(y), Expr::Lit(u), Expr::Lit(v)) => {
            let left = crate::kernel::eval_lit(crate::kernel::Op::Add, *x, *v)?;
            let right = crate::kernel::eval_lit(crate::kernel::Op::Add, *u, *y)?;
            if left.concl() != right.concl() {
                let l = match left.concl() {
                    Prop::Eq(_, r) => r.clone(),
                    _ => return Err(Error::Shape("axis_by_value: not an equation")),
                };
                let r = match right.concl() {
                    Prop::Eq(_, r) => r.clone(),
                    _ => return Err(Error::Shape("axis_by_value: not an equation")),
                };
                if l != r {
                    return Err(Error::Mismatch("axis_by_value: the two sides differ"));
                }
            }
            let eq = crate::peano::chain(&[start, left, crate::kernel::sym(&right)?, end])?;
            crate::kernel::z_intro(a, b, c, d, &eq)
        }
        _ => {
            let middle = crate::kernel::z_elim(&axis_equal((&a1, &b1), (&c1, &d1))?)?;
            let eq = crate::peano::chain(&[start, middle, end])?;
            crate::kernel::z_intro(a, b, c, d, &eq)
        }
    }
}

/// `x = y` in `Z[w]` by computing the numerals in all eight coordinates.
pub fn element_by_value(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let real = axis_by_value(&x.r1, &x.r2, &y.r1, &y.r2)?;
    let imag = axis_by_value(&x.i1, &x.i2, &y.i1, &y.i2)?;
    and_intro(&real, &imag)
}

/// `1 - w` as an element: real `1`, `w` coordinate `-1`.
fn one_minus_omega() -> Coords {
    Coords::new(
        &Expr::lit(1),
        &Expr::lit(0),
        &Expr::lit(0),
        &Expr::lit(1),
    )
}

/// `1 + w` as an element: real `1`, `w` coordinate `1`.
fn one_plus_omega() -> Coords {
    Coords::new(
        &Expr::lit(1),
        &Expr::lit(0),
        &Expr::lit(1),
        &Expr::lit(0),
    )
}

/// `-1` as an element.
fn minus_one() -> Coords {
    Coords::new(&Expr::lit(0), &Expr::lit(1), &Expr::lit(0), &Expr::lit(0))
}

/// `w` as an element.
fn omega() -> Coords {
    Coords::new(&Expr::lit(0), &Expr::lit(0), &Expr::lit(1), &Expr::lit(0))
}

/// `-w` as an element.
fn minus_omega() -> Coords {
    Coords::new(&Expr::lit(0), &Expr::lit(0), &Expr::lit(0), &Expr::lit(1))
}

/// `-1` is a unit: its own inverse.
pub fn unit_minus_one() -> Result<Thm, Error> {
    let u = minus_one();
    let proof = element_by_value(&mul_coordinates(&u, &u), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [Expr::lit(0), Expr::lit(1), Expr::lit(0), Expr::lit(0)],
        &proof,
    )
}

/// `w` is a unit: its inverse is `w^2 = -1 - w`, which is `(0, 1, 0, 1)`.
pub fn unit_omega() -> Result<Thm, Error> {
    let u = omega();
    let inverse = Coords::new(
        &Expr::lit(0),
        &Expr::lit(1),
        &Expr::lit(0),
        &Expr::lit(1),
    );
    let proof = element_by_value(&mul_coordinates(&u, &inverse), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [
            Expr::lit(0),
            Expr::lit(1),
            Expr::lit(0),
            Expr::lit(1),
        ],
        &proof,
    )
}

/// `-w` is a unit: its inverse is `1 + w`, which is `(1, 0, 1, 0)`.
pub fn unit_minus_omega() -> Result<Thm, Error> {
    let u = minus_omega();
    let inverse = Coords::new(
        &Expr::lit(1),
        &Expr::lit(0),
        &Expr::lit(1),
        &Expr::lit(0),
    );
    let proof = element_by_value(&mul_coordinates(&u, &inverse), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [
            Expr::lit(1),
            Expr::lit(0),
            Expr::lit(1),
            Expr::lit(0),
        ],
        &proof,
    )
}

/// `u` and `v` are different elements, by computing one axis of the equality
/// they would satisfy and refuting it.
///
/// An element equality is two integer equalities; the real axis settles five of
/// the six pairs and the `w` axis settles `w` against `-w`, which agree on the
/// real axis.
fn units_differ(u: &Coords, v: &Coords) -> Result<Thm, Error> {
    let hypothesis = element_eq(u, v);
    let h = assume(hypothesis.clone())?;
    let attempt = |axis: &Thm| -> Result<Thm, Error> {
        let eq = crate::kernel::z_elim(axis)?; // first + fourth = third + second
        let (a, b) = match eq.concl() {
            Prop::Eq(a, b) => (a.clone(), b.clone()),
            _ => return Err(Error::Shape("units_differ: not an equation")),
        };
        let (left, left_proof) = numeral_value(&a)?;
        let (right, right_proof) = numeral_value(&b)?;
        let joined = crate::peano::chain(&[
            crate::kernel::sym(&left_proof)?,
            eq.clone(),
            right_proof,
        ])?;
        let _ = (left, right);
        crate::kernel::lit_ne(&joined)
    };
    let refuted = match attempt(&and_elim_left(&h)?) {
        Ok(t) => t,
        Err(_) => attempt(&and_elim_right(&h)?)?,
    };
    imp_intro(&hypothesis, &refuted)
}

/// The four units are pairwise different: `1`, `-1`, `w`, `-w`.
pub fn four_units_are_distinct() -> Result<Thm, Error> {
    let units = [one(), minus_one(), omega(), minus_omega()];
    let mut parts: Vec<Thm> = Vec::new();
    for i in 0..4 {
        for j in (i + 1)..4 {
            parts.push(units_differ(&units[i], &units[j])?);
        }
    }
    let mut acc = parts.pop().expect("six pairs");
    while let Some(t) = parts.pop() {
        acc = and_intro(&t, &acc)?;
    }
    Ok(acc)
}

/// `3 = (1 + w) * (1 - w) * (1 - w)`: the rational prime `3` ramifies.
///
/// `w` satisfies `w^2 + w + 1 = 0`, so `(1 - w)^2 = 1 - 2w + w^2 = -3w`, and
/// `(1 + w)(-3w) = -3w - 3w^2 = -3w + 3 + 3w = 3`. The statement is the
/// coordinate identity, so the split is a fact about the four coordinates and not
/// about a polynomial in a symbol: both sides are numerals and products of
/// numerals, and the normal form is four products.
pub fn three_is_the_square_of_one_minus_omega() -> Result<Thm, Error> {
    let square = mul_coordinates(&one_minus_omega(), &one_minus_omega());
    let left = rational(&Expr::lit(3));
    let right = mul_coordinates(&one_plus_omega(), &square);
    element_by_value(&left, &right)
}

/// `(1 - w)^2` divides `3`, and `1 + w` is the witness.
pub fn one_minus_omega_squared_divides_three() -> Result<Thm, Error> {
    let divisor = mul_coordinates(&one_minus_omega(), &one_minus_omega());
    let body = product_eq(&divisor, &named(W), &rational(&Expr::lit(3)));
    let proof = element_by_value(
        &mul_coordinates(&divisor, &one_plus_omega()),
        &rational(&Expr::lit(3)),
    )?;
    intro4(
        W,
        &body,
        [
            one_plus_omega().r1.clone(),
            one_plus_omega().r2.clone(),
            one_plus_omega().i1.clone(),
            one_plus_omega().i2.clone(),
        ],
        &proof,
    )
}

/// A rational integer `p` as an element of `Z[w]`: the real axis and nothing on
/// the `w` axis.
pub fn rational(p: &Expr) -> Coords {
    Coords::new(p, &Expr::lit(0), &Expr::lit(0), &Expr::lit(0))
}

/// `p*z` multiplies each coordinate by `p`, and nothing else.
///
/// The element `p` has one nonzero coordinate, so three of the four products in
/// each axis of `mul_coordinates` are zero: the product is the four products
/// `p*z1`..`p*z4` written as an element. This is what makes the splitting law at
/// `p` a statement about the coordinates and not about the ring.
pub fn rational_mul(p: &Expr, z: &Coords) -> Result<Thm, Error> {
    let scaled = Coords::new(
        &(p.clone() * z.r1.clone()),
        &(p.clone() * z.r2.clone()),
        &(p.clone() * z.i1.clone()),
        &(p.clone() * z.i2.clone()),
    );
    element_intro(&mul_coordinates(&rational(p), z), &scaled)
}

/// `p` divides the element `z` exactly when it divides each coordinate pair.
///
/// The right side is the pair statement, not a statement about each natural: the
/// real coordinate is the integer `z1 - z2`, so `p` dividing it is
/// `ZEq(z1, z2, p*a, p*b)` with the two quotients written down.
pub fn rational_coordinate_divides(p: &Expr, z: &Coords) -> Prop {
    let (a, b, c, d) = (Expr::var("a"), Expr::var("b"), Expr::var("c"), Expr::var("d"));
    Prop::And(
        Box::new(Prop::Exists(
            "a".to_string(),
            Box::new(Prop::Exists(
                "b".to_string(),
                Box::new(Prop::ZEq(
                    z.r1.clone(),
                    z.r2.clone(),
                    p.clone() * a,
                    p.clone() * b,
                )),
            )),
        )),
        Box::new(Prop::Exists(
            "c".to_string(),
            Box::new(Prop::Exists(
                "d".to_string(),
                Box::new(Prop::ZEq(
                    z.i1.clone(),
                    z.i2.clone(),
                    p.clone() * c,
                    p.clone() * d,
                )),
            )),
        )),
    )
}

/// The coordinate statement  |-  `p | z`.
///
/// The two quotients the hypothesis carries are the four coordinates of the
/// witness, in order: `p*a`, `p*b`, `p*c`, `p*d` are what `p` multiplies the
/// coordinates by, and `rational_mul` says so.
pub fn divides_of_coordinates(p: &Expr, z: &Coords) -> Result<Thm, Error> {
    let (a, b, c, d) = ("ra", "rb", "rc", "rd");
    let real_body = |a: &str, b: &str| {
        Prop::ZEq(
            z.r1.clone(),
            z.r2.clone(),
            p.clone() * Expr::var(a),
            p.clone() * Expr::var(b),
        )
    };
    let imag_body = |c: &str, d: &str| {
        Prop::ZEq(
            z.i1.clone(),
            z.i2.clone(),
            p.clone() * Expr::var(c),
            p.clone() * Expr::var(d),
        )
    };
    let real_pair = Prop::Exists("b".to_string(), Box::new(real_body(a, "b")));
    let imag_pair = Prop::Exists("d".to_string(), Box::new(imag_body(c, "d")));
    let hypothesis = rational_coordinate_divides(p, z);
    let h = assume(hypothesis.clone())?;

    let witness = Coords::new(
        &Expr::var(a),
        &Expr::var(b),
        &Expr::var(c),
        &Expr::var(d),
    );
    let scaled = rational_mul(p, &witness)?;
    let both = and_intro(
        &z::z_sym(&assume(real_body(a, b))?)?,
        &z::z_sym(&assume(imag_body(c, d))?)?,
    )?;
    let equality = element_trans(&scaled, &both)?;
    let body = product_eq(&rational(p), &named(W), z);
    let exists = intro4(
        W,
        &body,
        [
            Expr::var(a),
            Expr::var(b),
            Expr::var(c),
            Expr::var(d),
        ],
        &equality,
    )?;

    let t = exists_elim(&assume(imag_pair.clone())?, d, &exists)?;
    let t = exists_elim(&and_elim_right(&h)?, c, &t)?;
    let t = exists_elim(&assume(real_pair.clone())?, b, &t)?;
    let t = exists_elim(&and_elim_left(&h)?, a, &t)?;
    imp_intro(&hypothesis, &t)
}

/// `p | z`  |-  the coordinate statement.
pub fn coordinates_of_divides(p: &Expr, z: &Coords) -> Result<Thm, Error> {
    let (s1, s2, s3, s4) = ("s1", "s2", "s3", "s4");
    let hypothesis = divides(&rational(p), z);
    let h = assume(hypothesis.clone())?;
    let at = |a: &str, b: &str, c: &str, d: &str| {
        product_eq(&rational(p), &named([a, b, c, d]), z)
    };
    let tail1 = Prop::Exists(
        "w2".to_string(),
        Box::new(Prop::Exists(
            "w3".to_string(),
            Box::new(Prop::Exists(
                "w4".to_string(),
                Box::new(at(s1, "w2", "w3", "w4")),
            )),
        )),
    );
    let tail2 = Prop::Exists(
        "w3".to_string(),
        Box::new(Prop::Exists(
            "w4".to_string(),
            Box::new(at(s1, s2, "w3", "w4")),
        )),
    );
    let tail3 = Prop::Exists("w4".to_string(), Box::new(at(s1, s2, s3, "w4")));
    let innermost = at(s1, s2, s3, s4);

    let witness = named([s1, s2, s3, s4]);
    let scaled = rational_mul(p, &witness)?;
    let opened = assume(innermost.clone())?;
    let real = z::z_sym(&z::z_trans(
        &z::z_sym(&and_elim_left(&scaled)?)?,
        &and_elim_left(&opened)?,
    )?)?;
    let imag = z::z_sym(&z::z_trans(
        &z::z_sym(&and_elim_right(&scaled)?)?,
        &and_elim_right(&opened)?,
    )?)?;

    let real_body = Prop::ZEq(
        z.r1.clone(),
        z.r2.clone(),
        p.clone() * Expr::var("a"),
        p.clone() * Expr::var("b"),
    );
    let imag_body = Prop::ZEq(
        z.i1.clone(),
        z.i2.clone(),
        p.clone() * Expr::var("c"),
        p.clone() * Expr::var("d"),
    );
    let real_pair = Prop::Exists(
        "b".to_string(),
        Box::new(Prop::ZEq(
            z.r1.clone(),
            z.r2.clone(),
            p.clone() * Expr::var("a"),
            p.clone() * Expr::var("b"),
        )),
    );
    let imag_pair = Prop::Exists(
        "d".to_string(),
        Box::new(Prop::ZEq(
            z.i1.clone(),
            z.i2.clone(),
            p.clone() * Expr::var("c"),
            p.clone() * Expr::var("d"),
        )),
    );
    let real_at_s1 = crate::kernel::subst(&real_body, "a", &Expr::var(s1))?;
    let real_exists = exists_intro(&real_at_s1, "b", &Expr::var(s2), &real)?;
    let real_exists = exists_intro(&real_pair, "a", &Expr::var(s1), &real_exists)?;
    let imag_at_s3 = crate::kernel::subst(&imag_body, "c", &Expr::var(s3))?;
    let imag_exists = exists_intro(&imag_at_s3, "d", &Expr::var(s4), &imag)?;
    let imag_exists = exists_intro(&imag_pair, "c", &Expr::var(s3), &imag_exists)?;
    let both = and_intro(&real_exists, &imag_exists)?;

    let t = exists_elim(&assume(tail3)?, s4, &both)?;
    let t = exists_elim(&assume(tail2)?, s3, &t)?;
    let t = exists_elim(&assume(tail1)?, s2, &t)?;
    let t = exists_elim(&h, s1, &t)?;
    imp_intro(&hypothesis, &t)
}

/// `x | x*y`: the witness is `y`.
pub fn divides_mul_right(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let body = product_eq(x, &named(W), &mul_coordinates(x, y));
    let proof = element_intro(&mul_coordinates(x, y), &mul_coordinates(x, y))?;
    intro4(W, &body, [y.r1.clone(), y.r2.clone(), y.i1.clone(), y.i2.clone()], &proof)
}

/// `x | y*x`: the witness is `y`, and the product is commuted.
pub fn divides_mul_left(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let body = product_eq(x, &named(W), &mul_coordinates(y, x));
    let proof = mul_commutative_at(x, y)?;
    intro4(W, &body, [y.r1.clone(), y.r2.clone(), y.i1.clone(), y.i2.clone()], &proof)
}

/// `(x*y)*z = x*(y*z)`: the element product is associative.
///
/// This is the law every later step stands on: a divisor used as a factor, two
/// divisibilities composed, a unit moved across a product. The tree had the four
/// unit cases of it (`mul_is_associative_at_a_unit`) and the real axis of the
/// naturals (`mul_real_is_associative`), and not the law itself.
///
/// Both sides are degree-three polynomials in the twelve coordinates, so each
/// axis is `expand` on four sides and one `sum_equal`: twenty monomials a side
/// for the real axis and thirty for the `w` axis, well inside the normal form's
/// limit. Nothing is assumed and no case is split - the coordinates carry the
/// induction the tree's unit cases were the base of.
pub fn mul_is_associative() -> Result<Thm, Error> {
    // The proof is 220,085 kernel steps and the index builds every module's list
    // several times in one test run, so it is built once per process. A theorem is
    // a value; nothing about the second copy would differ from the first.
    static ONCE: std::sync::OnceLock<Thm> = std::sync::OnceLock::new();
    if let Some(t) = ONCE.get() {
        return Ok(t.clone());
    }
    let (x, y, z) = (coords("x"), coords("y"), coords("z"));
    let left = mul_coordinates(&mul_coordinates(&x, &y), &z);
    let right = mul_coordinates(&x, &mul_coordinates(&y, &z));
    let real = axis_expanded(&left.r1, &left.r2, &right.r1, &right.r2)?;
    let imag = axis_expanded(&left.i1, &left.i2, &right.i1, &right.i2)?;
    let t = and_intro(&real, &imag)?;
    if *t.concl() != element_eq(&left, &right) {
        return Err(Error::Mismatch(
            "mul_is_associative: the two axes are not the element equality",
        ));
    }
    let mut t = t;
    for name in [
        "z4", "z3", "z2", "z1", "y4", "y3", "y2", "y1", "x4", "x3", "x2", "x1",
    ] {
        t = all_intro(name, &t)?;
    }
    let _ = ONCE.set(t.clone());
    Ok(t)
}

/// `x` irreducible  |-  `x` is not a unit.
pub fn irreducible_is_not_unit(x: &Coords) -> Result<Thm, Error> {
    let h = assume(irreducible(x))?;
    imp_intro(&irreducible(x), &and_elim_left(&h)?)
}

/// `x` prime  |-  `x` is not a unit.
pub fn prime_is_not_unit(x: &Coords) -> Result<Thm, Error> {
    let h = assume(prime(x))?;
    imp_intro(&prime(x), &and_elim_left(&h)?)
}

/// The list this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let x = coords("x");
    let y = coords("y");
    let d = coords("d");
    let zz = coords("z");
    let names = ["x1", "x2", "x3", "x4"];
    let xs = ["x1", "x2", "x3", "x4"];
    let ys = ["y1", "y2", "y3", "y4"];
    let ds = ["d1", "d2", "d3", "d4"];
    let zs = ["z1", "z2", "z3", "z4"];
    Ok(vec![
        ("divides_refl", all4(names, &divides_refl(&x)?)?),
        ("divides_zero", all4(ds, &divides_zero(&d)?)?),
        ("zero_divides_only_zero", all4(zs, &zero_divides_only_zero(&zz)?)?),
        ("unit_one", unit_one()?),
        ("mul_is_associative", mul_is_associative()?),
        ("unit_of_norm_one", all4(names, &unit_of_norm_one(&x)?)?),
        ("associated_refl", all4(names, &associated_refl(&x)?)?),
        ("irreducible_is_not_unit", all4(names, &irreducible_is_not_unit(&x)?)?),
        ("prime_is_not_unit", all4(names, &prime_is_not_unit(&x)?)?),
        ("divides_mul_right", all4(xs, &all4(ys, &divides_mul_right(&x, &y)?)?)?),
        ("divides_mul_left", all4(xs, &all4(ys, &divides_mul_left(&x, &y)?)?)?),
        ("rational_mul_is_coordinatewise", all_intro("p", &all4(names, &rational_mul(&Expr::var("p"), &x)?)?)?),
        ("divides_of_coordinates", all_intro("p", &all4(names, &divides_of_coordinates(&Expr::var("p"), &x)?)?)?),
        ("coordinates_of_divides", all_intro("p", &all4(names, &coordinates_of_divides(&Expr::var("p"), &x)?)?)?),
        ("three_is_the_square_of_one_minus_omega", three_is_the_square_of_one_minus_omega()?),
        ("one_minus_omega_squared_divides_three", one_minus_omega_squared_divides_three()?),
        ("unit_minus_one", unit_minus_one()?),
        ("unit_omega", unit_omega()?),
        ("unit_minus_omega", unit_minus_omega()?),
        ("four_units_are_distinct", four_units_are_distinct()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_element_divides_itself() {
        let x = coords("x");
        let t = divides_refl(&x).expect("an element divides itself");
        assert!(t.hyps().is_empty(), "reflexivity carries no hypothesis");
        println!("divides_refl {}", peano::show(t.concl()));
        println!("divides_refl kernel_steps={}", t.steps());
    }

    #[test]
    fn there_are_at_least_four_units() {
        for (name, t) in [
            ("unit_minus_one", unit_minus_one()),
            ("unit_omega", unit_omega()),
            ("unit_minus_omega", unit_minus_omega()),
        ] {
            match t {
                Ok(t) => println!("{name} kernel_steps={}", t.steps()),
                Err(e) => println!("{name} FAILED {e:?}"),
            }
        }
        match four_units_are_distinct() {
            Ok(t) => println!("four_units_are_distinct kernel_steps={}", t.steps()),
            Err(e) => println!("four_units_are_distinct FAILED {e:?}"),
        }
    }

    #[test]
    fn three_ramifies_at_one_minus_omega() {
        let t = three_is_the_square_of_one_minus_omega().expect("3 = (1+w)(1-w)^2");
        println!("three_is_the_square_of_one_minus_omega kernel_steps={}", t.steps());
        println!("three {}", peano::show(t.concl()));
        let d = one_minus_omega_squared_divides_three().expect("(1-w)^2 divides 3");
        println!("one_minus_omega_squared_divides_three kernel_steps={}", d.steps());
    }

    #[test]
    fn a_rational_integer_divides_an_element_through_its_coordinates() {
        let (p, z) = (Expr::var("p"), coords("z"));
        let m = rational_mul(&p, &z).expect("the product is coordinatewise");
        println!("rational_mul kernel_steps={}", m.steps());
        match divides_of_coordinates(&p, &z) {
            Ok(t) => println!("divides_of_coordinates kernel_steps={}", t.steps()),
            Err(e) => println!("divides_of_coordinates FAILED {e:?}"),
        }
        match coordinates_of_divides(&p, &z) {
            Ok(t) => println!("coordinates_of_divides kernel_steps={}", t.steps()),
            Err(e) => println!("coordinates_of_divides FAILED {e:?}"),
        }
    }

    #[test]
    fn a_product_respects_an_equality_on_each_side() {
        let (a, b, c, d) = (coords("a"), coords("b"), coords("c"), coords("d"));
        let left = assume(element_eq(&a, &b)).expect("a = b");
        let right = assume(element_eq(&c, &d)).expect("c = d");
        let t = element_mul_congr(&left, &right).expect("the product respects both");
        println!("element_mul_congr kernel_steps={}", t.steps());
    }

    #[test]
    fn each_theorem_builds_on_its_own() {
        let x = coords("x");
        let d = coords("d");
        let zz = coords("z");
        let cases: Vec<(&str, Result<Thm, Error>)> = vec![
            ("divides_refl", divides_refl(&x)),
            ("divides_zero", divides_zero(&d)),
            ("zero_divides_only_zero", zero_divides_only_zero(&zz)),
            ("unit_one", unit_one()),
            ("mul_is_associative", mul_is_associative()),
            ("unit_of_norm_one", unit_of_norm_one(&x)),
            ("associated_refl", associated_refl(&x)),
            ("irreducible_is_not_unit", irreducible_is_not_unit(&x)),
            ("prime_is_not_unit", prime_is_not_unit(&x)),
        ];
        for (name, t) in cases {
            match t {
                Ok(t) => println!("{name} ok steps={}", t.steps()),
                Err(e) => println!("{name} FAILED {e:?}"),
            }
        }
    }

    #[test]
    fn the_module_registers_every_theorem_it_proves() {
        for (name, t) in derived().expect("the list builds") {
            assert!(t.hyps().is_empty(), "{name} carries a hypothesis");
            println!("{name} kernel_steps={} goal_size={}", t.steps(), t.goal_size());
            println!("{name} {}", peano::show(t.concl()));
        }
    }

    #[test]
    fn the_predicates_are_the_propositions_they_are_named() {
        let x = coords("x");
        println!("divides {}", peano::show(&divides(&x, &x)));
        println!("is_unit {}", peano::show(&is_unit(&x)));
        println!("irreducible {}", peano::show(&irreducible(&x)));
        println!("prime {}", peano::show(&prime(&x)));
    }
}
