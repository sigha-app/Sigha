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
//! What is proved here is the part that needs neither associativity of the element
//! product nor multiplicativity of the norm: reflexivity of divisibility, the two
//! zero laws, `1` is a unit, an element of norm `1` is a unit, association is
//! reflexive, a product is divisible by either factor, a rational integer divides
//! an element exactly when it divides both coordinates, the four units, and the
//! ramification of `3` at `1 - w`. The two laws that need a prerequisite this lane
//! does not own are named in `ROADMAP.md` and are not proved here:
//! `divides_trans` needs `(x*y)*z = x*(y*z)` on elements, and `norm_is_one_of_unit`
//! needs `N(z*w) = N(z)*N(w)`.
//!
//! How the proofs are written, since `ring` is gone and nothing here searches for
//! one. Every step names the law it applies and the terms it applies it at:
//! `mul_zero`, `mul_succ` at zero for `x*1`, `add_zero`, `zero_add`, `eval_lit` for
//! a numeral, `distrib_at` where a product has a sum as a factor, `mul_comm` where
//! a product is written the other way round, `add_assoc` and `add_comm` where a sum
//! is regrouped, and `z_intro`/`z_elim` to read an integer equality as the
//! equation between two sums. Three helpers do the walking and each says what it
//! will not do: `reduced` drops a zero or a one and computes a numeral, `distributed`
//! opens a product of sums, `same_terms` permutes the summands of a sum. None of
//! them compares two different terms and none is a normal form.

use crate::eisenstein::{align, element_eq, mul_coordinates, right_nest, Coords};
use crate::under;
use crate::kernel::{Error, Expr, Op, Prop, Thm};
use crate::recorder::{
    add_congr, all_intro, and_elim_left, and_elim_right, and_intro, assume, eval_lit, exists_elim,
    exists_intro, imp_intro, lit_ne, mul_congr, refl, subst, succ_congr, succ_lit, sym, trans,
    z_elim, z_intro, zero_add_ax, zero_mul_ax,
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
            p = subst(&p, names[j], &witnesses[j])?;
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
    let behind = z_elim(t)?; // a + d = c + b
    let eq = peano::chain(&[
        peano::add_comm_at(&b, &c)?,          // b + c = c + b
        sym(&behind)?,         //      = a + d
        peano::add_comm_at(&a, &d)?,          //      = d + a
    ])?;
    z_intro(&b, &a, &d, &c, &eq)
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
                Expr::Add(..) => add_congr(&left_proof, &right_proof)?,
                _ => mul_congr(&left_proof, &right_proof)?,
            };
            match (&left, &right) {
                (Expr::Lit(m), Expr::Lit(n)) => {
                    let op = match term {
                        Expr::Add(..) => Op::Add,
                        _ => Op::Mul,
                    };
                    let computed = eval_lit(op, *m, *n)?;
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
        _ => (term.clone(), refl(term)?),
    };
    Ok(value)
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
        let eq = z_elim(axis)?; // first + fourth = third + second
        let (a, b) = match eq.concl() {
            Prop::Eq(a, b) => (a.clone(), b.clone()),
            _ => return Err(Error::Shape("units_differ: not an equation")),
        };
        let (left, left_proof) = numeral_value(&a)?;
        let (right, right_proof) = numeral_value(&b)?;
        let joined = crate::peano::chain(&[
            sym(&left_proof)?,
            eq.clone(),
            right_proof,
        ])?;
        let _ = (left, right);
        lit_ne(&joined)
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



/// A rational integer `p` as an element of `Z[w]`: the real axis and nothing on
/// the `w` axis.
pub fn rational(p: &Expr) -> Coords {
    Coords::new(p, &Expr::lit(0), &Expr::lit(0), &Expr::lit(0))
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

// ---------------------------------------------------------------------------
// The rules the proofs below are written from
// ---------------------------------------------------------------------------

/// The two sides of an equation.
fn equation(t: &Thm) -> Result<(Expr, Expr), Error> {
    match t.concl() {
        Prop::Eq(l, r) => Ok((l.clone(), r.clone())),
        _ => Err(Error::Shape("expected an equation")),
    }
}

/// The right side of an equation.
fn right_of(t: &Thm) -> Result<Expr, Error> {
    Ok(equation(t)?.1)
}

/// The numeral a term is, when it is one.
fn numeral(e: &Expr) -> Result<u128, Error> {
    match e {
        Expr::Lit(n) => Ok(*n),
        _ => Err(Error::Shape("expected a numeral")),
    }
}

/// Whether `target` is a subterm of `e`.
fn contains(e: &Expr, target: &Expr) -> bool {
    if e == target {
        return true;
    }
    match e {
        Expr::Add(a, b) | Expr::Mul(a, b) => contains(a, target) || contains(b, target),
        Expr::Succ(a) => contains(a, target),
        _ => false,
    }
}

/// `e = e[target := right]`, at every occurrence, from `target = right`.
///
/// A rewrite somewhere inside a term is a congruence at the path down to it, and
/// writing that path by hand is where a chain stops meeting itself. This walks the
/// tree and lifts the equation with `add_congr`, `mul_congr` or `succ_congr` at
/// each level, so every step is still one rule at the terms it applies to.
fn rewrite(e: &Expr, eq: &Thm) -> Result<Thm, Error> {
    let (target, _) = equation(eq)?;
    if *e == target {
        return Ok(eq.clone());
    }
    if !contains(e, &target) {
        return refl(e);
    }
    match e {
        Expr::Add(a, b) => add_congr(&rewrite(a, eq)?, &rewrite(b, eq)?),
        Expr::Mul(a, b) => mul_congr(&rewrite(a, eq)?, &rewrite(b, eq)?),
        Expr::Succ(a) => succ_congr(&rewrite(a, eq)?),
        _ => refl(e),
    }
}

/// `x * 1 = x`: `mul_succ` at zero, then the zero sum.
fn mul_one_at(x: &Expr) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    peano::chain(&[
        mul_congr(&refl(x)?, &sym(&succ_lit(0)?)?)?, // x*1 = x*S(0)
        peano::mul_succ_at(x, &zero)?,                              //     = x*0 + x
        add_congr(&peano::mul_zero_at(x)?, &refl(x)?)?,             //     = 0 + x
        zero_add_ax(x)?,                             //     = x
    ])
}

/// `1 * x = x`: `x * 1` with the factors commuted.
fn one_mul_at(x: &Expr) -> Result<Thm, Error> {
    peano::chain(&[peano::mul_comm_at(&Expr::lit(1), x)?, mul_one_at(x)?])
}

/// `1 * x = x` on the axiom path, next to the commutation one the tree uses.
///
/// `head_step` closes `1 * x` by commuting it to `x * 1` and calling
/// `mul_one_at`, which pays the induction behind `x * 0 = 0`. The left
/// recursion gives the same statement directly: `S(0) * x = x + 0 * x` is
/// `succ_mul_ax`, `0 * x = 0` is `zero_mul_ax`, and `x + 0 = x` is
/// `add_zero_at`.
///
/// Measured, not swapped in: the two close the same statement, and the test
/// below is what holds them to it.
fn one_mul_at_axiom(x: &Expr) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    peano::chain(&[
        mul_congr(&sym(&crate::kernel::succ_lit(0)?)?, &refl(x)?)?, // 1*x = S(0)*x
        crate::kernel::succ_mul_ax(&zero, x)?,                     //     = x + 0*x
        add_congr(&refl(x)?, &crate::kernel::zero_mul_ax(x)?)?,    //     = x + 0
        peano::add_zero_at(x)?,                                    //     = x
    ])
}

/// The one law that shrinks a term at its head, when there is one.
///
/// `x*0`, `0*x`, `x*1`, `1*x`, `x+0`, `0+x` and a numeral computation are the
/// seven, and each is a rule of the trusted list or a wrapper on one. A term with
/// none of them at its head is left alone.
fn head_step(e: &Expr) -> Result<Option<Thm>, Error> {
    match e {
        Expr::Mul(a, b) => match (&**a, &**b) {
            // `zero_mul_ax` is `0 * n = 0` as a rule of the trusted list. The
            // chain this replaces reached the same conclusion in eleven steps by
            // commuting to `n * 0` first and then killing that factor; the rule
            // is the same statement, one step, and the term is identical.
            (Expr::Lit(0), _) => Ok(Some(zero_mul_ax(b)?)),
            (_, Expr::Lit(0)) => Ok(Some(peano::mul_zero_at(a)?)),
            (Expr::Lit(1), _) => Ok(Some(one_mul_at(b)?)),
            (_, Expr::Lit(1)) => Ok(Some(mul_one_at(a)?)),
            (Expr::Lit(m), Expr::Lit(n)) => Ok(Some(eval_lit(Op::Mul, *m, *n)?)),
            _ => { sigha_base::law!(catchall); Ok(None) },
        },
        Expr::Add(a, b) => match (&**a, &**b) {
            (Expr::Lit(0), _) => Ok(Some(zero_add_ax(b)?)),
            (_, Expr::Lit(0)) => Ok(Some(peano::add_zero_at(a)?)),
            (Expr::Lit(m), Expr::Lit(n)) => Ok(Some(eval_lit(Op::Add, *m, *n)?)),
            _ => { sigha_base::law!(catchall); Ok(None) },
        },
        _ => { sigha_base::law!(catchall); Ok(None) },
    }
}

/// `e` with nothing left to shrink, and the proof that it is the same term.
///
/// This is the one place these proofs read a term rather than name it, and it is
/// deliberately small: it drops a factor of zero, a factor of one and a summand of
/// zero, and it computes a product or a sum of two numerals. It does not
/// distribute, does not collect like terms, and never says two different terms are
/// equal - a coordinate that has none of the seven shapes at its head is returned
/// as it is.
fn reduced(e: &Expr) -> Result<(Expr, Thm), Error> {
    let (here, proof) = match e {
        Expr::Add(a, b) => {
            let (a2, pa) = reduced(a)?;
            let (b2, pb) = reduced(b)?;
            (a2 + b2, add_congr(&pa, &pb)?)
        }
        Expr::Mul(a, b) => {
            let (a2, pa) = reduced(a)?;
            let (b2, pb) = reduced(b)?;
            (a2 * b2, mul_congr(&pa, &pb)?)
        }
        Expr::Succ(a) => {
            let (a2, pa) = reduced(a)?;
            (Expr::Succ(Box::new(a2)), succ_congr(&pa)?)
        }
        _ => (e.clone(), refl(e)?),
    };
    match head_step(&here)? {
        None => Ok((here, proof)),
        Some(step) => {
            let at = rewrite(&here, &step)?;
            let next = right_of(&at)?;
            if next == here {
                return Err(Error::Shape("reduced: the law did not change the term"));
            }
            let (value, tail) = reduced(&next)?;
            let joined = trans(&proof, &at)?;
            Ok((value, trans(&joined, &tail)?))
        }
    }
}

/// `a = b` by reducing `a` and finding `b` at the end of it.
fn reduced_to(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (value, proof) = reduced(a)?;
    if value != *b {
        return Err(Error::Mismatch(
            "reduced_to: the term does not reduce to that",
        ));
    }
    Ok(proof)
}

/// `ZEq(a, b, c, d)` from `a = c` and `b = d`.
fn axis_from_sides(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    ac: &Thm,
    bd: &Thm,
) -> Result<Thm, Error> {
    let eq = peano::chain(&[
        add_congr(ac, &refl(d)?)?,        // a + d = c + d
        add_congr(&refl(c)?, &sym(bd)?)?, //       = c + b
    ])?;
    z_intro(a, b, c, d, &eq)
}

/// `ZEq(a, b, c, d)` when all four sides compute to numerals.
fn numeral_axis(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (a1, pa) = reduced(a)?;
    let (b1, pb) = reduced(b)?;
    let (c1, pc) = reduced(c)?;
    let (d1, pd) = reduced(d)?;
    let (na, nb, nc, nd) = (
        numeral(&a1)?,
        numeral(&b1)?,
        numeral(&c1)?,
        numeral(&d1)?,
    );
    let left = add_congr(&pa, &pd)?; // a + d = na + nd
    let left_value = eval_lit(Op::Add, na, nd)?; //       = L
    let right = add_congr(&pc, &pb)?; // c + b = nc + nb
    let right_value = eval_lit(Op::Add, nc, nb)?; //       = R
    if right_of(&left_value)? != right_of(&right_value)? {
        return Err(Error::Mismatch(
            "numeral_axis: the two sides are different numerals",
        ));
    }
    let eq = peano::chain(&[left, left_value, sym(&right_value)?, sym(&right)?])?;
    z_intro(a, b, c, d, &eq)
}

/// `x = y` in `Z[w]` when every coordinate computes to a numeral.
fn element_by_value(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let real = numeral_axis(&x.r1, &x.r2, &y.r1, &y.r2)?;
    let imag = numeral_axis(&x.i1, &x.i2, &y.i1, &y.i2)?;
    and_intro(&real, &imag)
}

/// `x = x` in `Z[w]`.
fn element_refl(x: &Coords) -> Result<Thm, Error> {
    and_intro(&z::z_refl(&x.r1, &x.r2)?, &z::z_refl(&x.i1, &x.i2)?)
}

/// The order the two factors of a product are written in, for `factors_ordered`.
fn shape_key(e: &Expr) -> String {
    format!("{e:?}")
}

/// Every product's two factors in one fixed order, and the proof.
///
/// One `mul_comm` per product, lifted by `mul_congr`: the order is chosen by the
/// printed shape of the two factors, so the same product written either way round
/// arrives at the same term. Nothing else moves.
fn factors_ordered(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = factors_ordered(a)?;
            let (b2, pb) = factors_ordered(b)?;
            Ok((a2 + b2, add_congr(&pa, &pb)?))
        }
        Expr::Mul(a, b) => {
            let (a2, pa) = factors_ordered(a)?;
            let (b2, pb) = factors_ordered(b)?;
            let joined = mul_congr(&pa, &pb)?; // a*b = a2*b2
            if shape_key(&a2) <= shape_key(&b2) {
                Ok((a2 * b2, joined))
            } else {
                let swapped = peano::mul_comm_at(&a2, &b2)?; // a2*b2 = b2*a2
                Ok((
                    b2.clone() * a2.clone(),
                    trans(&joined, &swapped)?,
                ))
            }
        }
        Expr::Succ(a) => {
            let (a2, pa) = factors_ordered(a)?;
            Ok((Expr::Succ(Box::new(a2)), succ_congr(&pa)?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(e)?)) },
    }
}

/// `a = b` when the two sums carry the same product terms, in any order.
///
/// `factors_ordered` puts each product's factors in one order with `mul_comm`,
/// `right_nest` carries each side to the shape `t1 + (t2 + (t3 + t4))` with one
/// `add_assoc` per level, and `align` moves the summands into place one at a time.
/// It is a permutation of the summands and not a normal form: a term on one side
/// that is not on the other is an error, not something to compute away.
fn same_terms(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (a2, pa) = factors_ordered(a)?;
    let (b2, pb) = factors_ordered(b)?;
    let nested_a = right_nest(&a2)?;
    let a3 = right_of(&nested_a)?;
    let nested_b = right_nest(&b2)?;
    let b3 = right_of(&nested_b)?;
    let middle = align(&a3, &b3)?;
    peano::chain(&[pa, nested_a, middle, sym(&nested_b)?, sym(&pb)?])
}

/// Every product of a sum opened out, and the proof.
///
/// `distrib_at` and `mul_distrib_right` at each product that has a sum as a
/// factor, and nothing else: a product of two variables is left as it is.
fn distributed(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = distributed(a)?;
            let (b2, pb) = distributed(b)?;
            Ok((a2 + b2, add_congr(&pa, &pb)?))
        }
        Expr::Mul(a, b) => {
            let (a2, pa) = distributed(a)?;
            let (b2, pb) = distributed(b)?;
            let joined = mul_congr(&pa, &pb)?; // a*b = a2*b2
            match &b2 {
                Expr::Add(p, q) => {
                    let split = peano::distrib_at(&a2, p, q)?; // a2*(p+q) = a2*p + a2*q
                    let opened = a2.clone() * p.as_ref().clone() + a2.clone() * q.as_ref().clone();
                    let (value, tail) = distributed(&opened)?;
                    Ok((value, peano::chain(&[joined, split, tail])?))
                }
                _ => match &a2 {
                    Expr::Add(p, q) => {
                        let split = peano::mul_distrib_right(&b2, p, q)?;
                        let opened =
                            p.as_ref().clone() * b2.clone() + q.as_ref().clone() * b2.clone();
                        let (value, tail) = distributed(&opened)?;
                        Ok((value, peano::chain(&[joined, split, tail])?))
                    }
                    _ => { sigha_base::law!(catchall); Ok((a2 * b2, joined)) },
                },
            }
        }
        Expr::Succ(a) => {
            let (a2, pa) = distributed(a)?;
            Ok((Expr::Succ(Box::new(a2)), succ_congr(&pa)?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(e)?)) },
    }
}

/// `1 - w` as an element: real `1`, `w` coordinate `-1`.
fn one_minus_omega() -> Coords {
    Coords::new(&Expr::lit(1), &Expr::lit(0), &Expr::lit(0), &Expr::lit(1))
}

/// `1 + w` as an element: real `1`, `w` coordinate `1`.
fn one_plus_omega() -> Coords {
    Coords::new(&Expr::lit(1), &Expr::lit(0), &Expr::lit(1), &Expr::lit(0))
}

// ---------------------------------------------------------------------------
// The laws
// ---------------------------------------------------------------------------

/// `|- x | x`, at one element, through the witness `1`.
///
/// `x*1` is `x` coordinate by coordinate: every other product in the four
/// coordinates has a zero factor, and `x` times one is `x`. What is left of each
/// axis is the same sum on both sides.
pub fn divides_refl(x: &Coords) -> Result<Thm, Error> {
    let product = mul_coordinates(x, &one());
    let real = axis_from_sides(
        &product.r1,
        &product.r2,
        &x.r1,
        &x.r2,
        &reduced_to(&product.r1, &x.r1)?,
        &reduced_to(&product.r2, &x.r2)?,
    )?;
    let imag = axis_from_sides(
        &product.i1,
        &product.i2,
        &x.i1,
        &x.i2,
        &reduced_to(&product.i1, &x.i1)?,
        &reduced_to(&product.i2, &x.i2)?,
    )?;
    let equality = and_intro(&real, &imag)?;
    let body = product_eq(x, &named(W), x);
    let t = intro4(
        W,
        &body,
        [Expr::lit(1), Expr::lit(0), Expr::lit(0), Expr::lit(0)],
        &equality,
    )?;
    if *t.concl() != divides(x, x) {
        return Err(Error::Mismatch("divides_refl: the witness is not 1"));
    }
    Ok(t)
}

/// `|- d | 0`: the witness is zero, and the product with zero is zero in every
/// coordinate because every product in it has a zero factor.
pub fn divides_zero(d: &Coords) -> Result<Thm, Error> {
    let product = mul_coordinates(d, &zero());
    let equality = element_by_value(&product, &zero())?;
    let body = product_eq(d, &named(W), &zero());
    let t = intro4(
        W,
        &body,
        [Expr::lit(0), Expr::lit(0), Expr::lit(0), Expr::lit(0)],
        &equality,
    )?;
    if *t.concl() != divides(d, &zero()) {
        return Err(Error::Mismatch("divides_zero: the witness is not zero"));
    }
    Ok(t)
}

/// `0 | z  |-  z = 0`.
///
/// The hypothesis is a product with zero on the left, and that product is zero in
/// all four coordinates. What is left of each axis is `0 + z2 = z1 + 0`, which is
/// `z1 = z2` read the other way round: the two axes of `z = 0`.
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

    // One axis of the hypothesis: the product's two sides are both zero, so what
    // it says is `first + 0 = 0 + second`.
    let axis = |t: &Thm, first: &Expr, second: &Expr| -> Result<Thm, Error> {
        let (p_first, p_second, _, _) = parts(t)?;
        let behind = z_elim(t)?;
        let left = add_congr(&reduced_to(&p_first, &Expr::lit(0))?, &refl(second)?)?;
        let right = add_congr(&refl(first)?, &reduced_to(&p_second, &Expr::lit(0))?)?;
        let middle = peano::chain(&[sym(&left)?, behind, right])?; // 0 + second = first + 0
        z_intro(
            first,
            second,
            &Expr::lit(0),
            &Expr::lit(0),
            &sym(&middle)?,
        )
    };
    let real = axis(&and_elim_left(&h)?, &z.r1, &z.r2)?;
    let imag = axis(&and_elim_right(&h)?, &z.i1, &z.i2)?;
    let zed = and_intro(&real, &imag)?;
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
    let product = mul_coordinates(&u, &one());
    let equality = element_by_value(&product, &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    let t = intro4(
        V,
        &body,
        [Expr::lit(1), Expr::lit(0), Expr::lit(0), Expr::lit(0)],
        &equality,
    )?;
    if *t.concl() != is_unit(&one()) {
        return Err(Error::Mismatch("unit_one: the witness is not 1"));
    }
    Ok(t)
}

/// `N(x) = n`: the norm of an element as a **natural**, with one witness.
///
/// The norm is the integer `first - second` at `z::norm_coordinates`. Written
/// `second + n = first` it is a natural with a single witness, and no
/// subtraction witness: that is the shape every comparison in this lane needs,
/// because `Prop::Le` is the kernel's only order and it is over the naturals.
///
/// One witness, not three. A statement that carries a distance and a value
/// separately pays for both in every proof under it.
pub fn element_norm(x: &Coords, n: &Expr) -> Prop {
    let (first, second) = z::norm_coordinates(&x.r1, &x.r2, &x.i1, &x.i2);
    Prop::Eq(second + n.clone(), first)
}

/// `N(x) = n  ->  N(x) = n'  ->  n = n'`: the norm has one value.
///
/// Both equations end at the norm's first side, so `n` and `n'` are equal after
/// one commutation each and a cancellation. This is the half of the predicate's
/// standing that is free; the other half is `element_norm_total`, which needs
/// `4*N` to be a sum of two squares (`four_norm`) before a norm can be said to
/// exist at all.
pub fn element_norm_unique(x: &Coords, n: &Expr, np: &Expr) -> Result<Thm, Error> {
    let (_first, second) = z::norm_coordinates(&x.r1, &x.r2, &x.i1, &x.i2);
    let h1 = assume(element_norm(x, n))?; // second + n = first
    let h2 = assume(element_norm(x, np))?; // second + n' = first
    let chained = peano::chain(&[
        sym(&peano::add_comm_at(&second, n)?)?, // n + second = second + n
        h1,                                     //             = first
        sym(&h2)?,                              //             = second + n'
        peano::add_comm_at(&second, np)?,       //             = n' + second
    ])?;
    let eq = crate::recorder::imp_elim(&peano::add_cancel_at(n, np, &second)?, &chained)?;
    let t = imp_intro(
        &element_norm(x, n),
        &imp_intro(&element_norm(x, np), &eq)?,
    )?;
    let mut t = t;
    for name in ["np", "n"] {
        t = all_intro(name, &t)?;
    }
    for name in ["x4", "x3", "x2", "x1"] {
        t = all_intro(name, &t)?;
    }
    Ok(t)
}

/// A statement, not a theorem: nothing here proves it, and it is not in `derived()`.
/// `ElementEuclid(alpha, beta)`: a quotient whose remainder is under the divisor.
///
/// `beta != 0 -> exists q. N(alpha - q*beta) < N(beta)`, with the strict bound
/// written the only way this kernel writes one: the two norms as naturals with
/// their own witnesses, and `S(nr) + j = nb`.
///
/// The quotient is the only thing asked for. There is no remainder argument,
/// because the remainder is `alpha - q*beta`: naming it would be naming a term
/// the statement already writes. And there is no induction here: this is the
/// property a nearest multiple has, and every division theorem is a corollary of
/// it rather than the other way round.
pub fn element_euclid(alpha: &Coords, beta: &Coords) -> Prop {
    let q = named(["q1", "q2", "q3", "q4"]);
    let product = mul_coordinates(&q, beta);
    // `alpha - q*beta` coordinate-wise: `(a - b) - (c - d)` is `(a + d) - (c + b)`.
    let rest = Coords {
        r1: alpha.r1.clone() + product.r2.clone(),
        r2: alpha.r2.clone() + product.r1.clone(),
        i1: alpha.i1.clone() + product.i2.clone(),
        i2: alpha.i2.clone() + product.i1.clone(),
    };
    let (nr, nb, j) = (Expr::var("nr"), Expr::var("nb"), Expr::var("j"));
    let smaller = Prop::And(
        Box::new(element_norm(&rest, &nr)),
        Box::new(Prop::And(
            Box::new(element_norm(beta, &nb)),
            Box::new(Prop::Eq(Expr::Succ(Box::new(nr)) + j, nb)),
        )),
    );
    Prop::Imp(
        Box::new(not(is_zero(beta))),
        Box::new(Prop::Exists(
            "q1".to_string(),
            Box::new(Prop::Exists(
                "q2".to_string(),
                Box::new(Prop::Exists(
                    "q3".to_string(),
                    Box::new(Prop::Exists(
                        "q4".to_string(),
                        Box::new(Prop::Exists(
                            "nr".to_string(),
                            Box::new(Prop::Exists(
                                "nb".to_string(),
                                Box::new(Prop::Exists("j".to_string(), Box::new(smaller.clone()))),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    )
}

/// `ElementDivMod(alpha, beta, q, r, w, nr, nb)`: `alpha = q*beta + r`, the two
/// norms `N(r) = nr` and `N(beta) = nb`, and `S(nr) + w = nb`.
///
/// A definition and not a rule of the kernel, the same way `divmod` is: division
/// with remainder is the conjunction of its equations, and the intro and the two
/// eliminations are `and_intro` and the two eliminations. `nr` and `nb` are
/// arguments for the reason `r` and `w` are: the norm on this carrier is a
/// difference, so "the norm of `r`" is a witness that the statement names and a
/// proof produces, not a term the statement can write.
pub fn element_divmod(
    alpha: &Coords,
    beta: &Coords,
    q: &Coords,
    r: &Coords,
    w: &Expr,
    nr: &Expr,
    nb: &Expr,
) -> Prop {
    let product = mul_coordinates(q, beta);
    let sum = Coords {
        r1: product.r1 + r.r1.clone(),
        r2: product.r2 + r.r2.clone(),
        i1: product.i1 + r.i1.clone(),
        i2: product.i2 + r.i2.clone(),
    };
    Prop::And(
        Box::new(element_eq(&sum, alpha)),
        Box::new(Prop::And(
            Box::new(element_norm(r, nr)),
            Box::new(Prop::And(
                Box::new(element_norm(beta, nb)),
                Box::new(Prop::Eq(
                    Expr::Succ(Box::new(nr.clone())) + w.clone(),
                    nb.clone(),
                )),
            )),
        )),
    )
}

/// A statement, not a theorem: nothing here proves it, and it is not in `derived()`.
/// `ElementToRegion(alpha, beta)`: a multiple whose remainder is under a third.
///
/// `beta != 0 -> exists q. exists n N. (N(alpha - q*beta) = n and N(beta) = N and
/// 3*n <= N*N)`. This is the statement `region_sharp` delivers, lifted from the
/// triangle's coordinates to elements: it names the quotient and the two norms,
/// and the bound is `3*n <= N*N`, which `1/3 < 1` turns into `N(r) < N(beta)`.
pub fn element_to_region(alpha: &Coords, beta: &Coords) -> Prop {
    let q = named(["q1", "q2", "q3", "q4"]);
    let product = mul_coordinates(&q, beta);
    let rest = Coords {
        r1: alpha.r1.clone() + product.r2.clone(),
        r2: alpha.r2.clone() + product.r1.clone(),
        i1: alpha.i1.clone() + product.i2.clone(),
        i2: alpha.i2.clone() + product.i1.clone(),
    };
    let (n, big) = (Expr::var("n"), Expr::var("N"));
    let body = Prop::And(
        Box::new(element_norm(&rest, &n)),
        Box::new(Prop::And(
            Box::new(element_norm(beta, &big)),
            Box::new(Prop::Le(
                Expr::lit(3) * n.clone(),
                big.clone() * big.clone(),
                Expr::var("s"),
            )),
        )),
    );
    let mut wrapped = body;
    for name in ["N", "n", "q4", "q3", "q2", "q1"] {
        wrapped = Prop::Exists(name.to_string(), Box::new(wrapped));
    }
    Prop::Imp(Box::new(not(is_zero(beta))), Box::new(wrapped))
}

/// `element_euclid`, proved. The first line is the hypothesis; the rest is the
/// reduction, which is where this stops today.
pub fn element_euclid_total(alpha: &Coords, beta: &Coords) -> Result<Thm, Error> {
    under!(not(is_zero(beta)), |h| {
        let _ = h;
        Err(Error::Shape(
            "element_euclid: nothing maps (alpha, beta) to the region lemmas' coordinates",
        ))
    })
}

/// `N(x) = 1  |-  x` is a unit, the conjugate being the inverse.
///
/// The norm is the integer `a*a + b*b - a*b` at the pair `z::norm_coordinates`, and
/// the conjugate is `(a1 + b2, a2 + b1, b2, b1)`. What has to be shown is that the
/// product with it is one in both coordinates, and each coordinate is one of the
/// norm's own sides once the products of sums are opened: the real one is the six
/// terms `a1a1 + a2a2 + b1b1 + b2b2 + a1b2 + a2b1`, which is the norm's first side,
/// and the `w` one is the norm's second side in another order. So the proof is
/// `distrib_at` at the four products that have a sum as a factor, the norm's
/// equation under the hypothesis, and the permutation between the two spellings of
/// each side.
pub fn unit_of_norm_one(x: &Coords) -> Result<Thm, Error> {
    let (norm_first, norm_second) = z::norm_coordinates(&x.r1, &x.r2, &x.i1, &x.i2);
    let (one_lit, zero_lit) = (Expr::lit(1), Expr::lit(0));
    let hyp = Prop::ZEq(
        norm_first.clone(),
        norm_second.clone(),
        one_lit.clone(),
        zero_lit.clone(),
    );
    let h = assume(hyp.clone())?;
    // The conjugate: `(a1 + b2, a2 + b1, b2, b1)`.
    let conj = Coords::new(
        &(x.r1.clone() + x.i2.clone()),
        &(x.r2.clone() + x.i1.clone()),
        &x.i2,
        &x.i1,
    );
    let product = mul_coordinates(x, &conj);

    let (r1_value, r1_opened) = distributed(&product.r1)?;
    let r1_is_first = peano::chain(&[r1_opened, same_terms(&r1_value, &norm_first)?])?;
    let (r2_value, r2_opened) = distributed(&product.r2)?;
    let r2_is_second = peano::chain(&[r2_opened, same_terms(&r2_value, &norm_second)?])?;
    let (i1_value, i1_opened) = distributed(&product.i1)?;
    let (i2_value, i2_opened) = distributed(&product.i2)?;
    let i1_is_i2 = peano::chain(&[
        i1_opened.clone(),
        same_terms(&i1_value, &i2_value)?,
        sym(&i2_opened.clone())?,
    ])?;

    // The real axis: `r1 + 0 = 1 + r2`, which is the norm's own equation once
    // each side is read at the coordinates the product writes.
    let real_eq = peano::chain(&[
        add_congr(&r1_is_first, &refl(&zero_lit)?)?, // r1 + 0 = first + 0
        z_elim(&h)?,                                 //        = 1 + second
        add_congr(&refl(&one_lit)?, &sym(&r2_is_second)?)?, //  = 1 + r2
    ])?;
    let real = z_intro(&product.r1, &product.r2, &one_lit, &zero_lit, &real_eq)?;

    // The w axis: `i1 + 0 = 0 + i2`, which is `i1 = i2`.
    let imag_eq = peano::chain(&[
        peano::add_zero_at(&product.i1)?,            // i1 + 0 = i1
        i1_is_i2,                                    //        = i2
        sym(&peano::add_zero_at(&product.i2)?)?,     //        = i2 + 0
        peano::add_comm_at(&product.i2, &zero_lit)?, //        = 0 + i2
    ])?;
    let imag = z_intro(&product.i1, &product.i2, &zero_lit, &zero_lit, &imag_eq)?;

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
        [
            conj.r1.clone(),
            conj.r2.clone(),
            conj.i1.clone(),
            conj.i2.clone(),
        ],
        &equality,
    )?;
    imp_intro(&hyp, &t)
}

/// `|- x` is associated to itself, through the unit `1`.
pub fn associated_refl(x: &Coords) -> Result<Thm, Error> {
    let product = mul_coordinates(&one(), x);
    let real = axis_from_sides(
        &product.r1,
        &product.r2,
        &x.r1,
        &x.r2,
        &reduced_to(&product.r1, &x.r1)?,
        &reduced_to(&product.r2, &x.r2)?,
    )?;
    let imag = axis_from_sides(
        &product.i1,
        &product.i2,
        &x.i1,
        &x.i2,
        &reduced_to(&product.i1, &x.i1)?,
        &reduced_to(&product.i2, &x.i2)?,
    )?;
    let equality = and_intro(&real, &imag)?;
    let body = Prop::And(
        Box::new(is_unit(&named(U))),
        Box::new(element_eq(&mul_coordinates(&named(U), x), x)),
    );
    let proof = and_intro(&unit_one()?, &equality)?;
    let t = intro4(
        U,
        &body,
        [Expr::lit(1), Expr::lit(0), Expr::lit(0), Expr::lit(0)],
        &proof,
    )?;
    if *t.concl() != associated(x, x) {
        return Err(Error::Mismatch("associated_refl: the witness is not 1"));
    }
    Ok(t)
}

/// `x | x*y`: the witness is `y`, and the product is the one the predicate writes
/// down.
pub fn divides_mul_right(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let body = product_eq(x, &named(W), &mul_coordinates(x, y));
    let proof = element_refl(&mul_coordinates(x, y))?;
    intro4(
        W,
        &body,
        [y.r1.clone(), y.r2.clone(), y.i1.clone(), y.i2.clone()],
        &proof,
    )
}

/// `x | y*x`: the witness is `y`, and the product is commuted.
///
/// The element product commutes coordinate by coordinate. The real axis is the
/// same four products with their factors the other way round, which is `mul_comm`
/// at each; the `w` axis is twelve products in a different order, and `same_terms`
/// is the permutation that says so.
pub fn divides_mul_left(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let left = mul_coordinates(x, y);
    let right = mul_coordinates(y, x);
    let real = z_intro(
        &left.r1,
        &left.r2,
        &right.r1,
        &right.r2,
        &same_terms(
            &(left.r1.clone() + right.r2.clone()),
            &(right.r1.clone() + left.r2.clone()),
        )?,
    )?;
    let imag = z_intro(
        &left.i1,
        &left.i2,
        &right.i1,
        &right.i2,
        &same_terms(
            &(left.i1.clone() + right.i2.clone()),
            &(right.i1.clone() + left.i2.clone()),
        )?,
    )?;
    let equality = and_intro(&real, &imag)?;
    let body = product_eq(x, &named(W), &mul_coordinates(y, x));
    intro4(
        W,
        &body,
        [y.r1.clone(), y.r2.clone(), y.i1.clone(), y.i2.clone()],
        &equality,
    )
}

/// `p*z` multiplies each coordinate by `p`, and nothing else.
///
/// The element `p` has one nonzero coordinate, so three of the four products in
/// each axis are zero and the six-term `w` axis keeps five: the product is the four
/// products `p*z1`..`p*z4` written as an element.
pub fn rational_mul(p: &Expr, z: &Coords) -> Result<Thm, Error> {
    let scaled = Coords::new(
        &(p.clone() * z.r1.clone()),
        &(p.clone() * z.r2.clone()),
        &(p.clone() * z.i1.clone()),
        &(p.clone() * z.i2.clone()),
    );
    let product = mul_coordinates(&rational(p), z);
    let real = axis_from_sides(
        &product.r1,
        &product.r2,
        &scaled.r1,
        &scaled.r2,
        &reduced_to(&product.r1, &scaled.r1)?,
        &reduced_to(&product.r2, &scaled.r2)?,
    )?;
    let imag = axis_from_sides(
        &product.i1,
        &product.i2,
        &scaled.i1,
        &scaled.i2,
        &reduced_to(&product.i1, &scaled.i1)?,
        &reduced_to(&product.i2, &scaled.i2)?,
    )?;
    and_intro(&real, &imag)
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
        [Expr::var(a), Expr::var(b), Expr::var(c), Expr::var(d)],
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
    let real_at_s1 = subst(&real_body, "a", &Expr::var(s1))?;
    let real_exists = exists_intro(&real_at_s1, "b", &Expr::var(s2), &real)?;
    let real_exists = exists_intro(&real_pair, "a", &Expr::var(s1), &real_exists)?;
    let imag_at_s3 = subst(&imag_body, "c", &Expr::var(s3))?;
    let imag_exists = exists_intro(&imag_at_s3, "d", &Expr::var(s4), &imag)?;
    let imag_exists = exists_intro(&imag_pair, "c", &Expr::var(s3), &imag_exists)?;
    let both = and_intro(&real_exists, &imag_exists)?;

    let t = exists_elim(&assume(tail3)?, s4, &both)?;
    let t = exists_elim(&assume(tail2)?, s3, &t)?;
    let t = exists_elim(&assume(tail1)?, s2, &t)?;
    let t = exists_elim(&h, s1, &t)?;
    imp_intro(&hypothesis, &t)
}

/// `3 = (1 + w) * (1 - w) * (1 - w)`: the rational prime `3` ramifies.
///
/// `w` satisfies `w^2 + w + 1 = 0`, so `(1 - w)^2 = 1 - 2w + w^2 = -3w`, and
/// `(1 + w)(-3w) = -3w - 3w^2 = -3w + 3 + 3w = 3`. Both sides are numerals and
/// products of numerals, so the statement is a computation in the four coordinates
/// and nothing in it needs a symbol.
pub fn three_is_one_plus_omega_times_one_minus_omega_squared() -> Result<Thm, Error> {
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
    let inverse = Coords::new(&Expr::lit(0), &Expr::lit(1), &Expr::lit(0), &Expr::lit(1));
    let proof = element_by_value(&mul_coordinates(&u, &inverse), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [Expr::lit(0), Expr::lit(1), Expr::lit(0), Expr::lit(1)],
        &proof,
    )
}

/// `w*w = -1 - w`: the square of `w`, with both axes negative.
fn omega_squared() -> Coords {
    Coords::new(&Expr::lit(0), &Expr::lit(1), &Expr::lit(0), &Expr::lit(1))
}

/// `-w*w = 1 + w`: minus the square of `w`, with both axes positive.
fn minus_omega_squared() -> Coords {
    Coords::new(&Expr::lit(1), &Expr::lit(0), &Expr::lit(1), &Expr::lit(0))
}

/// `w*w` is a unit: its inverse is `w`, because `w*w*w = 1`.
pub fn unit_omega_squared() -> Result<Thm, Error> {
    let u = omega_squared();
    let inverse = omega();
    let proof = element_by_value(&mul_coordinates(&u, &inverse), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [Expr::lit(0), Expr::lit(0), Expr::lit(1), Expr::lit(0)],
        &proof,
    )
}

/// `-w*w` is a unit: its inverse is `-w`, because `(-w*w)*(-w) = w*w*w = 1`.
pub fn unit_minus_omega_squared() -> Result<Thm, Error> {
    let u = minus_omega_squared();
    let inverse = minus_omega();
    let proof = element_by_value(&mul_coordinates(&u, &inverse), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [Expr::lit(0), Expr::lit(0), Expr::lit(0), Expr::lit(1)],
        &proof,
    )
}

/// `x*y = y*x`: the product of two elements does not care which came first.
///
/// Nothing is multiplied or expanded. `mul_coordinates` writes each axis as the
/// same list of monomials whichever order the factors arrive in - the real axis
/// as four products, the imaginary axis as six - so the two spellings differ only
/// in the order of the factors inside each product and the order of the products
/// inside the sum. `same_terms` puts the factors in one order and aligns the
/// summands, and the axis follows from `axis_from_sides`.
pub fn mul_is_commutative(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let p = mul_coordinates(x, y);
    let q = mul_coordinates(y, x);
    let real = axis_from_sides(
        &p.r1,
        &p.r2,
        &q.r1,
        &q.r2,
        &same_terms(&p.r1, &q.r1)?,
        &same_terms(&p.r2, &q.r2)?,
    )?;
    let imag = axis_from_sides(
        &p.i1,
        &p.i2,
        &q.i1,
        &q.i2,
        &same_terms(&p.i1, &q.i1)?,
        &same_terms(&p.i2, &q.i2)?,
    )?;
    and_intro(&real, &imag)
}

/// The six units are pairwise different: `1`, `-1`, `w`, `-w`, `w*w`, `-w*w`.
///
/// The four of `four_units_are_distinct` and the two squares. Fifteen pairs, each
/// refuted the same way: assume the two equal, read one axis, and the numeral
/// equation it becomes is false.
pub fn six_units_are_distinct() -> Result<Thm, Error> {
    let units = [
        one(),
        minus_one(),
        omega(),
        minus_omega(),
        omega_squared(),
        minus_omega_squared(),
    ];
    let n = units.len();
    let mut parts: Vec<Thm> = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            parts.push(units_differ(&units[i], &units[j])?);
        }
    }
    let mut acc = parts.pop().expect("fifteen pairs");
    while let Some(t) = parts.pop() {
        acc = and_intro(&t, &acc)?;
    }
    Ok(acc)
}

/// `-w` is a unit: its inverse is `1 + w`, which is `(1, 0, 1, 0)`.
pub fn unit_minus_omega() -> Result<Thm, Error> {
    let u = minus_omega();
    let inverse = Coords::new(&Expr::lit(1), &Expr::lit(0), &Expr::lit(1), &Expr::lit(0));
    let proof = element_by_value(&mul_coordinates(&u, &inverse), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [Expr::lit(1), Expr::lit(0), Expr::lit(1), Expr::lit(0)],
        &proof,
    )
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the number theory on the Eisenstein integers";

/// The list this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let x = coords("x");
    let y = coords("y");
    let d = coords("d");
    let zz = coords("z");
    let p = Expr::var("p");
    let names = ["x1", "x2", "x3", "x4"];
    let xs = ["x1", "x2", "x3", "x4"];
    let ys = ["y1", "y2", "y3", "y4"];
    let ds = ["d1", "d2", "d3", "d4"];
    let zs = ["z1", "z2", "z3", "z4"];
    Ok(vec![
        ("one_mul_at_axiom", one_mul_at_axiom(&Expr::var("x"))?),
        ("divides_refl", all4(names, &divides_refl(&x)?)?),
        ("divides_zero", all4(ds, &divides_zero(&d)?)?),
        ("zero_divides_only_zero", all4(zs, &zero_divides_only_zero(&zz)?)?),
        ("unit_one", unit_one()?),
        ("unit_of_norm_one", all4(names, &unit_of_norm_one(&x)?)?),
        ("associated_refl", all4(names, &associated_refl(&x)?)?),
        ("irreducible_is_not_unit", all4(names, &irreducible_is_not_unit(&x)?)?),
        ("prime_is_not_unit", all4(names, &prime_is_not_unit(&x)?)?),
        ("divides_mul_right", all4(xs, &all4(ys, &divides_mul_right(&x, &y)?)?)?),
        ("divides_mul_left", all4(xs, &all4(ys, &divides_mul_left(&x, &y)?)?)?),
        ("rational_mul_is_coordinatewise", all_intro("p", &all4(names, &rational_mul(&p, &x)?)?)?),
        ("divides_of_coordinates", all_intro("p", &all4(names, &divides_of_coordinates(&p, &x)?)?)?),
        ("coordinates_of_divides", all_intro("p", &all4(names, &coordinates_of_divides(&p, &x)?)?)?),
        ("three_is_one_plus_omega_times_one_minus_omega_squared", three_is_one_plus_omega_times_one_minus_omega_squared()?),
        ("one_minus_omega_squared_divides_three", one_minus_omega_squared_divides_three()?),
        ("unit_minus_one", unit_minus_one()?),
        ("unit_omega", unit_omega()?),
        ("unit_minus_omega", unit_minus_omega()?),
        ("four_units_are_distinct", four_units_are_distinct()?),
        ("unit_omega_squared", unit_omega_squared()?),
        ("unit_minus_omega_squared", unit_minus_omega_squared()?),
        ("six_units_are_distinct", six_units_are_distinct()?),
        ("mul_is_commutative", all4(xs, &all4(ys, &mul_is_commutative(&x, &y)?)?)?),
            (
            "element_norm_unique",
            element_norm_unique(&coords("x"), &Expr::var("n"), &Expr::var("np"))?,
        ),
])
}

#[cfg(test)]
mod tests {

    #[test]
    fn the_element_norm_is_one_witness_and_one_value() {
        let x = coords("x");
        let (n, np) = (Expr::var("n"), Expr::var("np"));
        println!("element_norm: {}", crate::peano::show(&element_norm(&x, &n)));
        let t = element_norm_unique(&x, &n, &np).unwrap();
        println!(
            "element_norm_unique steps={} occ={}",
            t.steps(),
            t.occurrences()
        );
        println!("  {}", crate::peano::show(t.concl()));
    }

    /// The two proofs of `1 * x = x` state the same thing, and the axiom path is
    /// the cheaper one. If either changes, this is where it shows.
    #[test]
    fn the_two_proofs_of_one_times_x_state_the_same_thing() {
        let x = Expr::var("x");
        let axiom = one_mul_at_axiom(&x).expect("the axiom path closes");
        let commuted = one_mul_at(&x).expect("the commutation path closes");
        assert_eq!(axiom.concl(), commuted.concl(), "the two statements drifted apart");
        println!("one_mul_at_axiom  steps={} occurrences={}", axiom.steps(), axiom.occurrences());
        println!("one_mul_at        steps={} occurrences={}", commuted.steps(), commuted.occurrences());
        assert!(axiom.hyps().is_empty() && commuted.hyps().is_empty(), "neither carries a hypothesis");
    }
    use super::*;

    #[test]
    fn the_module_registers_every_theorem_it_proves() {
        for (name, t) in derived().expect("the list builds") {
            assert!(t.hyps().is_empty(), "{name} carries a hypothesis");
            println!(
                "{name} kernel_steps={} goal_size={}",
                t.steps(),
                t.goal_size()
            );
            println!("{name} {}", peano::show(t.concl()));
        }
    }

    /// Each law measured on its own, so a number in a commit message is a number
    /// this test printed.
    #[test]
    fn each_law_is_measured_on_its_own() {
        let x = coords("x");
        let y = coords("y");
        let d = coords("d");
        let zz = coords("z");
        let p = Expr::var("p");
        let cases: Vec<(&str, Box<dyn Fn() -> Result<Thm, Error>>)> = vec![
            ("divides_refl", Box::new(|| divides_refl(&x))),
            ("divides_zero", Box::new(|| divides_zero(&d))),
            ("zero_divides_only_zero", Box::new(|| zero_divides_only_zero(&zz))),
            ("unit_one", Box::new(unit_one)),
            ("unit_minus_one", Box::new(unit_minus_one)),
            ("unit_omega", Box::new(unit_omega)),
            ("unit_minus_omega", Box::new(unit_minus_omega)),
            ("associated_refl", Box::new(|| associated_refl(&x))),
            ("divides_mul_right", Box::new(|| divides_mul_right(&x, &y))),
            ("divides_mul_left", Box::new(|| divides_mul_left(&x, &y))),
            ("rational_mul_is_coordinatewise", Box::new(|| rational_mul(&p, &x))),
            ("divides_of_coordinates", Box::new(|| divides_of_coordinates(&p, &x))),
            ("coordinates_of_divides", Box::new(|| coordinates_of_divides(&p, &x))),
            (
                "three_is_one_plus_omega_times_one_minus_omega_squared",
                Box::new(three_is_one_plus_omega_times_one_minus_omega_squared),
            ),
            (
                "one_minus_omega_squared_divides_three",
                Box::new(one_minus_omega_squared_divides_three),
            ),
            ("unit_of_norm_one", Box::new(|| unit_of_norm_one(&x))),
        ];
        for (name, build) in cases {
            let t = build().expect("the law builds");
            println!("{name} kernel_steps={}", t.steps());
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

#[cfg(test)]
mod scratch_element_divmod {
    use crate::kernel::*;
    #[test]
    fn print_element_divmod() {
        let v = |n: &str| Expr::var(n);
        let alpha = super::Coords::new(&v("a1"), &v("a2"), &v("a3"), &v("a4"));
        let beta = super::Coords::new(&v("b1"), &v("b2"), &v("b3"), &v("b4"));
        let q = super::named(["q1", "q2", "q3", "q4"]);
        let r = super::named(["r1", "r2", "r3", "r4"]);
        let p = super::element_divmod(&alpha, &beta, &q, &r, &v("w"), &v("nr"), &v("nb"));
        println!("ED :: {}", crate::peano::show(&p));
        let e = super::element_euclid(&alpha, &beta);
        println!("EU :: {}", crate::peano::show(&e));
        println!("ER :: {}", crate::peano::show(&super::element_to_region(&alpha, &beta)));
        match super::element_euclid_total(&alpha, &beta) {
            Ok(t) => println!("EUT steps={} occ={} state={}", t.steps(), t.occurrences(), t.derivation_state()),
            Err(e) => println!("EUT err {e:?}"),
        }
    }
}
