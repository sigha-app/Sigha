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
use crate::kernel::{Error, Term, Prop, Thm};
use crate::numeral::Op;
use crate::recorder::{
    add_congr, all_intro, and_elim_left, and_elim_right, and_intro, assume, eval_lit, exists_elim,
    exists_intro, imp_intro, lit_ne, mul_congr, refl, subst, succ_congr, succ_lit, sym, trans,
    z_elim, z_intro, zero_add_ax, zero_mul_ax,
};
use crate::{peano, z};
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};

/// The four coordinates of an element, named `prefix1`..`prefix4`.
fn coords(prefix: &str) -> Coords {
    Coords::new(
        &Term::var(&format!("{prefix}1")),
        &Term::var(&format!("{prefix}2")),
        &Term::var(&format!("{prefix}3")),
        &Term::var(&format!("{prefix}4")),
    )
}

/// The four coordinates of an element, from four names.
fn named(names: [&str; 4]) -> Coords {
    Coords::new(
        &Term::var(names[0]),
        &Term::var(names[1]),
        &Term::var(names[2]),
        &Term::var(names[3]),
    )
}

/// `0` as an element.
fn zero() -> Coords {
    Coords::new(&Term::lit(0), &Term::lit(0), &Term::lit(0), &Term::lit(0))
}

/// `1` as an element.
fn one() -> Coords {
    Coords::new(&Term::lit(1), &Term::lit(0), &Term::lit(0), &Term::lit(0))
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
    witnesses: [Term; 4],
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
        t = exists_intro(nat_env(), &p, names[i], &witnesses[i], &t)?;
    }
    Ok(t)
}

/// `forall` over the four coordinates of one element from a proof at them.
pub fn all4(names: [&str; 4], proof: &Thm) -> Result<Thm, Error> {
    let mut t = proof.clone();
    for name in names.iter().rev() {
        t = all_intro(nat_env(), name, &t)?;
    }
    Ok(t)
}




/// `x = y` and `y = z`  |-  `x = z`, one axis at a time.
pub fn element_trans(x: &Thm, y: &Thm) -> Result<Thm, Error> {
    let real = z::z_trans(&and_elim_left(nat_env(), x)?, &and_elim_left(nat_env(), y)?)?;
    let imag = z::z_trans(&and_elim_right(nat_env(), x)?, &and_elim_right(nat_env(), y)?)?;
    and_intro(nat_env(), &real, &imag)
}

/// `x = y`  |-  `y = x`.
pub fn element_sym(x: &Thm) -> Result<Thm, Error> {
    let real = z::z_sym(&and_elim_left(nat_env(), x)?)?;
    let imag = z::z_sym(&and_elim_right(nat_env(), x)?)?;
    and_intro(nat_env(), &real, &imag)
}








/// The four terms of an integer equality.
fn parts(t: &Thm) -> Result<(Term, Term, Term, Term), Error> {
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
        sym(nat_env(), &behind)?,         //      = a + d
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
pub fn numeral_value(term: &Term) -> Result<(Term, Thm), Error> {
    let value = match term {
        _ if add_parts(term).or_else(|| mul_parts(term)).is_some() => { let (a, b) = add_parts(term).or_else(|| mul_parts(term)).unwrap(); let (left, left_proof) = numeral_value(a)?;
            let (right, right_proof) = numeral_value(b)?;
            let joined = match term {
                _ if add_parts(term).is_some() => { let (..) = add_parts(term).unwrap(); add_congr(nat_env(), &left_proof, &right_proof)? },
                _ => mul_congr(nat_env(), &left_proof, &right_proof)?,
            };
            match (&left, &right) {
                (Term::Lit(m), Term::Lit(n)) => {
                    let op = match term {
                        _ if add_parts(term).is_some() => { let (..) = add_parts(term).unwrap(); Op::Add },
                        _ => Op::Mul,
                    };
                    let computed = eval_lit(nat_env(), op, *m, *n)?;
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
        _ => (term.clone(), refl(nat_env(), term)?),
    };
    Ok(value)
}





/// `-1` as an element.
fn minus_one() -> Coords {
    Coords::new(&Term::lit(0), &Term::lit(1), &Term::lit(0), &Term::lit(0))
}

/// `w` as an element.
fn omega() -> Coords {
    Coords::new(&Term::lit(0), &Term::lit(0), &Term::lit(1), &Term::lit(0))
}

/// `-w` as an element.
fn minus_omega() -> Coords {
    Coords::new(&Term::lit(0), &Term::lit(0), &Term::lit(0), &Term::lit(1))
}




/// `u` and `v` are different elements, by computing one axis of the equality
/// they would satisfy and refuting it.
///
/// An element equality is two integer equalities; the real axis settles five of
/// the six pairs and the `w` axis settles `w` against `-w`, which agree on the
/// real axis.
fn units_differ(u: &Coords, v: &Coords) -> Result<Thm, Error> {
    let hypothesis = element_eq(u, v);
    let h = assume(nat_env(), hypothesis.clone())?;
    let attempt = |axis: &Thm| -> Result<Thm, Error> {
        let eq = z_elim(axis)?; // first + fourth = third + second
        let (a, b) = match eq.concl() {
            Prop::Eq(a, b) => (a.clone(), b.clone()),
            _ => return Err(Error::Shape("units_differ: not an equation")),
        };
        let (left, left_proof) = numeral_value(&a)?;
        let (right, right_proof) = numeral_value(&b)?;
        let joined = crate::peano::chain(&[
            sym(nat_env(), &left_proof)?,
            eq.clone(),
            right_proof,
        ])?;
        let _ = (left, right);
        lit_ne(&joined)
    };
    let refuted = match attempt(&and_elim_left(nat_env(), &h)?) {
        Ok(t) => t,
        Err(_) => attempt(&and_elim_right(nat_env(), &h)?)?,
    };
    imp_intro(nat_env(), &hypothesis, &refuted)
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
        acc = and_intro(nat_env(), &t, &acc)?;
    }
    Ok(acc)
}



/// A rational integer `p` as an element of `Z[w]`: the real axis and nothing on
/// the `w` axis.
pub fn rational(p: &Term) -> Coords {
    Coords::new(p, &Term::lit(0), &Term::lit(0), &Term::lit(0))
}


/// `p` divides the element `z` exactly when it divides each coordinate pair.
///
/// The right side is the pair statement, not a statement about each natural: the
/// real coordinate is the integer `z1 - z2`, so `p` dividing it is
/// `ZEq(z1, z2, p*a, p*b)` with the two quotients written down.
pub fn rational_coordinate_divides(p: &Term, z: &Coords) -> Prop {
    let (a, b, c, d) = (Term::var("a"), Term::var("b"), Term::var("c"), Term::var("d"));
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
    let h = assume(nat_env(), irreducible(x))?;
    imp_intro(nat_env(), &irreducible(x), &and_elim_left(nat_env(), &h)?)
}

/// `x` prime  |-  `x` is not a unit.
pub fn prime_is_not_unit(x: &Coords) -> Result<Thm, Error> {
    let h = assume(nat_env(), prime(x))?;
    imp_intro(nat_env(), &prime(x), &and_elim_left(nat_env(), &h)?)
}

// ---------------------------------------------------------------------------
// The rules the proofs below are written from
// ---------------------------------------------------------------------------

/// The two sides of an equation.
fn equation(t: &Thm) -> Result<(Term, Term), Error> {
    match t.concl() {
        Prop::Eq(l, r) => Ok((l.clone(), r.clone())),
        _ => Err(Error::Shape("expected an equation")),
    }
}

/// The right side of an equation.
fn right_of(t: &Thm) -> Result<Term, Error> {
    Ok(equation(t)?.1)
}

/// The numeral a term is, when it is one.
fn numeral(e: &Term) -> Result<u128, Error> {
    match e {
        Term::Lit(n) => Ok(*n),
        _ => Err(Error::Shape("expected a numeral")),
    }
}

/// Whether `target` is a subterm of `e`.
fn contains(e: &Term, target: &Term) -> bool {
    if e == target {
        return true;
    }
    match e {
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); contains(a, target) || contains(b, target) },
        Term::Succ(a) => contains(a, target),
        _ => false,
    }
}

/// `e = e[target := right]`, at every occurrence, from `target = right`.
///
/// A rewrite somewhere inside a term is a congruence at the path down to it, and
/// writing that path by hand is where a chain stops meeting itself. This walks the
/// tree and lifts the equation with `add_congr`, `mul_congr` or `succ_congr` at
/// each level, so every step is still one rule at the terms it applies to.
fn rewrite(e: &Term, eq: &Thm) -> Result<Thm, Error> {
    let (target, _) = equation(eq)?;
    if *e == target {
        return Ok(eq.clone());
    }
    if !contains(e, &target) {
        return refl(nat_env(), e);
    }
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); add_congr(nat_env(), &rewrite(a, eq)?, &rewrite(b, eq)?) },
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); mul_congr(nat_env(), &rewrite(a, eq)?, &rewrite(b, eq)?) },
        Term::Succ(a) => succ_congr(nat_env(), &rewrite(a, eq)?),
        _ => refl(nat_env(), e),
    }
}

/// `x * 1 = x`: `mul_succ` at zero, then the zero sum.
fn mul_one_at(x: &Term) -> Result<Thm, Error> {
    let zero = Term::lit(0);
    peano::chain(&[
        mul_congr(nat_env(), &refl(nat_env(), x)?, &sym(nat_env(), &succ_lit(nat_env(), 0)?)?)?, // x*1 = x*S(0)
        peano::mul_succ_at(x, &zero)?,                              //     = x*0 + x
        add_congr(nat_env(), &peano::mul_zero_at(x)?, &refl(nat_env(), x)?)?,             //     = 0 + x
        zero_add_ax(x)?,                             //     = x
    ])
}

/// The one law that shrinks a term at its head, when there is one.
///
/// `x*0`, `0*x`, `x*1`, `1*x`, `x+0`, `0+x` and a numeral computation are the
/// seven, and each is a rule of the trusted list or a wrapper on one. A term with
/// none of them at its head is left alone.
fn head_step(e: &Term) -> Result<Option<Thm>, Error> {
    match e {
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); match (&**a, &**b) {
            // `zero_mul_ax` is `0 * n = 0` as a rule of the trusted list. The
            // chain this replaces reached the same conclusion in eleven steps by
            // commuting to `n * 0` first and then killing that factor; the rule
            // is the same statement, one step, and the term is identical.
            (Term::Lit(0), _) => Ok(Some(zero_mul_ax(b)?)),
            (_, Term::Lit(0)) => Ok(Some(peano::mul_zero_at(a)?)),
            // `1 * x = x` on the axiom path: 18 steps against 222 for the
            // commuted form, and the same statement. `peano::one_mul_at` reads
            // `Lit(1)` as `S(Lit(0))`, spends `succ_mul_ax`, kills `Lit(0) * x`
            // and adds zero; the chain this replaces commuted to `x * 1` first
            // and then walked `mul_one_at`.
            (Term::Lit(1), _) => Ok(Some(peano::one_mul_at(b)?)),
            (_, Term::Lit(1)) => Ok(Some(mul_one_at(a)?)),
            (Term::Lit(m), Term::Lit(n)) => Ok(Some(eval_lit(nat_env(), Op::Mul, *m, *n)?)),
            _ => { sigha_base::law!(catchall); Ok(None) },
        } },
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); match (&**a, &**b) {
            (Term::Lit(0), _) => Ok(Some(zero_add_ax(b)?)),
            (_, Term::Lit(0)) => Ok(Some(peano::add_zero_at(a)?)),
            (Term::Lit(m), Term::Lit(n)) => Ok(Some(eval_lit(nat_env(), Op::Add, *m, *n)?)),
            _ => { sigha_base::law!(catchall); Ok(None) },
        } },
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
fn reduced(e: &Term) -> Result<(Term, Thm), Error> {
    let (here, proof) = match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (a2, pa) = reduced(a)?;
            let (b2, pb) = reduced(b)?;
            (a2 + b2, add_congr(nat_env(), &pa, &pb)?)
        }
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            let (a2, pa) = reduced(a)?;
            let (b2, pb) = reduced(b)?;
            (a2 * b2, mul_congr(nat_env(), &pa, &pb)?)
        }
        Term::Succ(a) => {
            let (a2, pa) = reduced(a)?;
            (Term::Succ(Box::new(a2)), succ_congr(nat_env(), &pa)?)
        }
        _ => (e.clone(), refl(nat_env(), e)?),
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
            let joined = trans(nat_env(), &proof, &at)?;
            Ok((value, trans(nat_env(), &joined, &tail)?))
        }
    }
}

/// `a = b` by reducing `a` and finding `b` at the end of it.
fn reduced_to(a: &Term, b: &Term) -> Result<Thm, Error> {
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
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    ac: &Thm,
    bd: &Thm,
) -> Result<Thm, Error> {
    let eq = peano::chain(&[
        add_congr(nat_env(), ac, &refl(nat_env(), d)?)?,        // a + d = c + d
        add_congr(nat_env(), &refl(nat_env(), c)?, &sym(nat_env(), bd)?)?, //       = c + b
    ])?;
    z_intro(a, b, c, d, &eq)
}

/// `ZEq(a, b, c, d)` when all four sides compute to numerals.
fn numeral_axis(a: &Term, b: &Term, c: &Term, d: &Term) -> Result<Thm, Error> {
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
    let left = add_congr(nat_env(), &pa, &pd)?; // a + d = na + nd
    let left_value = eval_lit(nat_env(), Op::Add, na, nd)?; //       = L
    let right = add_congr(nat_env(), &pc, &pb)?; // c + b = nc + nb
    let right_value = eval_lit(nat_env(), Op::Add, nc, nb)?; //       = R
    if right_of(&left_value)? != right_of(&right_value)? {
        return Err(Error::Mismatch(
            "numeral_axis: the two sides are different numerals",
        ));
    }
    let eq = peano::chain(&[left, left_value, sym(nat_env(), &right_value)?, sym(nat_env(), &right)?])?;
    z_intro(a, b, c, d, &eq)
}

/// `x = y` in `Z[w]` when every coordinate computes to a numeral.
fn element_by_value(x: &Coords, y: &Coords) -> Result<Thm, Error> {
    let real = numeral_axis(&x.r1, &x.r2, &y.r1, &y.r2)?;
    let imag = numeral_axis(&x.i1, &x.i2, &y.i1, &y.i2)?;
    and_intro(nat_env(), &real, &imag)
}

/// `x = x` in `Z[w]`.
fn element_refl(x: &Coords) -> Result<Thm, Error> {
    and_intro(nat_env(), &z::z_refl(&x.r1, &x.r2)?, &z::z_refl(&x.i1, &x.i2)?)
}

/// The order the two factors of a product are written in, for `factors_ordered`.
fn shape_key(e: &Term) -> String {
    format!("{e:?}")
}

/// Every product's two factors in one fixed order, and the proof.
///
/// One `mul_comm` per product, lifted by `mul_congr`: the order is chosen by the
/// printed shape of the two factors, so the same product written either way round
/// arrives at the same term. Nothing else moves.
fn factors_ordered(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (a2, pa) = factors_ordered(a)?;
            let (b2, pb) = factors_ordered(b)?;
            Ok((a2 + b2, add_congr(nat_env(), &pa, &pb)?))
        }
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            let (a2, pa) = factors_ordered(a)?;
            let (b2, pb) = factors_ordered(b)?;
            let joined = mul_congr(nat_env(), &pa, &pb)?; // a*b = a2*b2
            if shape_key(&a2) <= shape_key(&b2) {
                Ok((a2 * b2, joined))
            } else {
                let swapped = peano::mul_comm_at(&a2, &b2)?; // a2*b2 = b2*a2
                Ok((
                    b2.clone() * a2.clone(),
                    trans(nat_env(), &joined, &swapped)?,
                ))
            }
        }
        Term::Succ(a) => {
            let (a2, pa) = factors_ordered(a)?;
            Ok((Term::Succ(Box::new(a2)), succ_congr(nat_env(), &pa)?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(nat_env(), e)?)) },
    }
}

/// `a = b` when the two sums carry the same product terms, in any order.
///
/// `factors_ordered` puts each product's factors in one order with `mul_comm`,
/// `right_nest` carries each side to the shape `t1 + (t2 + (t3 + t4))` with one
/// `add_assoc` per level, and `align` moves the summands into place one at a time.
/// It is a permutation of the summands and not a normal form: a term on one side
/// that is not on the other is an error, not something to compute away.
fn same_terms(a: &Term, b: &Term) -> Result<Thm, Error> {
    let (a2, pa) = factors_ordered(a)?;
    let (b2, pb) = factors_ordered(b)?;
    let nested_a = right_nest(&a2)?;
    let a3 = right_of(&nested_a)?;
    let nested_b = right_nest(&b2)?;
    let b3 = right_of(&nested_b)?;
    let middle = align(&a3, &b3)?;
    peano::chain(&[pa, nested_a, middle, sym(nat_env(), &nested_b)?, sym(nat_env(), &pb)?])
}

/// Every product of a sum opened out, and the proof.
///
/// `distrib_at` and `mul_distrib_right` at each product that has a sum as a
/// factor, and nothing else: a product of two variables is left as it is.
fn distributed(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (a2, pa) = distributed(a)?;
            let (b2, pb) = distributed(b)?;
            Ok((a2 + b2, add_congr(nat_env(), &pa, &pb)?))
        }
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            let (a2, pa) = distributed(a)?;
            let (b2, pb) = distributed(b)?;
            let joined = mul_congr(nat_env(), &pa, &pb)?; // a*b = a2*b2
            match &b2 {
                _ if add_parts(&b2).is_some() => { let (p, q) = add_parts(&b2).unwrap(); 
                    let split = peano::distrib_at(&a2, p, q)?; // a2*(p+q) = a2*p + a2*q
                    let opened = a2.clone() * p.as_ref().clone() + a2.clone() * q.as_ref().clone();
                    let (value, tail) = distributed(&opened)?;
                    Ok((value, peano::chain(&[joined, split, tail])?))
                }
                _ => match &a2 {
                    _ if add_parts(&a2).is_some() => { let (p, q) = add_parts(&a2).unwrap(); 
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
        Term::Succ(a) => {
            let (a2, pa) = distributed(a)?;
            Ok((Term::Succ(Box::new(a2)), succ_congr(nat_env(), &pa)?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(nat_env(), e)?)) },
    }
}

/// `1 - w` as an element: real `1`, `w` coordinate `-1`.
fn one_minus_omega() -> Coords {
    Coords::new(&Term::lit(1), &Term::lit(0), &Term::lit(0), &Term::lit(1))
}

/// `1 + w` as an element: real `1`, `w` coordinate `1`.
fn one_plus_omega() -> Coords {
    Coords::new(&Term::lit(1), &Term::lit(0), &Term::lit(1), &Term::lit(0))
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
    let equality = and_intro(nat_env(), &real, &imag)?;
    let body = product_eq(x, &named(W), x);
    let t = intro4(
        W,
        &body,
        [Term::lit(1), Term::lit(0), Term::lit(0), Term::lit(0)],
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
        [Term::lit(0), Term::lit(0), Term::lit(0), Term::lit(0)],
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
    let h = assume(nat_env(), innermost.clone())?;

    // One axis of the hypothesis: the product's two sides are both zero, so what
    // it says is `first + 0 = 0 + second`.
    let axis = |t: &Thm, first: &Term, second: &Term| -> Result<Thm, Error> {
        let (p_first, p_second, _, _) = parts(t)?;
        let behind = z_elim(t)?;
        let left = add_congr(nat_env(), &reduced_to(&p_first, &Term::lit(0))?, &refl(nat_env(), second)?)?;
        let right = add_congr(nat_env(), &refl(nat_env(), first)?, &reduced_to(&p_second, &Term::lit(0))?)?;
        let middle = peano::chain(&[sym(nat_env(), &left)?, behind, right])?; // 0 + second = first + 0
        z_intro(
            first,
            second,
            &Term::lit(0),
            &Term::lit(0),
            &sym(nat_env(), &middle)?,
        )
    };
    let real = axis(&and_elim_left(nat_env(), &h)?, &z.r1, &z.r2)?;
    let imag = axis(&and_elim_right(nat_env(), &h)?, &z.i1, &z.i2)?;
    let zed = and_intro(nat_env(), &real, &imag)?;
    if *zed.concl() != is_zero(z) {
        return Err(Error::Mismatch(
            "zero_divides_only_zero: the conclusion is not z = 0",
        ));
    }
    let t = exists_elim(nat_env(), &assume(nat_env(), tail3)?, s4, &zed)?;
    let t = exists_elim(nat_env(), &assume(nat_env(), tail2)?, s3, &t)?;
    let t = exists_elim(nat_env(), &assume(nat_env(), tail1)?, s2, &t)?;
    let t = exists_elim(nat_env(), &assume(nat_env(), divides(&d, z))?, s1, &t)?;
    imp_intro(nat_env(), &divides(&d, z), &t)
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
        [Term::lit(1), Term::lit(0), Term::lit(0), Term::lit(0)],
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
pub fn element_norm(x: &Coords, n: &Term) -> Prop {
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
pub fn element_norm_unique(x: &Coords, n: &Term, np: &Term) -> Result<Thm, Error> {
    let (_first, second) = z::norm_coordinates(&x.r1, &x.r2, &x.i1, &x.i2);
    let h1 = assume(nat_env(), element_norm(x, n))?; // second + n = first
    let h2 = assume(nat_env(), element_norm(x, np))?; // second + n' = first
    let chained = peano::chain(&[
        sym(nat_env(), &peano::add_comm_at(&second, n)?)?, // n + second = second + n
        h1,                                     //             = first
        sym(nat_env(), &h2)?,                              //             = second + n'
        peano::add_comm_at(&second, np)?,       //             = n' + second
    ])?;
    let eq = crate::recorder::imp_elim(&peano::add_cancel_at(n, np, &second)?, &chained)?;
    let t = imp_intro(nat_env(), 
        &element_norm(x, n),
        &imp_intro(nat_env(), &element_norm(x, np), &eq)?,
    )?;
    let mut t = t;
    for name in ["np", "n"] {
        t = all_intro(nat_env(), name, &t)?;
    }
    for name in ["x4", "x3", "x2", "x1"] {
        t = all_intro(nat_env(), name, &t)?;
    }
    Ok(t)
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
    let (one_lit, zero_lit) = (Term::lit(1), Term::lit(0));
    let hyp = Prop::ZEq(
        norm_first.clone(),
        norm_second.clone(),
        one_lit.clone(),
        zero_lit.clone(),
    );
    let h = assume(nat_env(), hyp.clone())?;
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
        sym(nat_env(), &i2_opened.clone())?,
    ])?;

    // The real axis: `r1 + 0 = 1 + r2`, which is the norm's own equation once
    // each side is read at the coordinates the product writes.
    let real_eq = peano::chain(&[
        add_congr(nat_env(), &r1_is_first, &refl(nat_env(), &zero_lit)?)?, // r1 + 0 = first + 0
        z_elim(&h)?,                                 //        = 1 + second
        add_congr(nat_env(), &refl(nat_env(), &one_lit)?, &sym(nat_env(), &r2_is_second)?)?, //  = 1 + r2
    ])?;
    let real = z_intro(&product.r1, &product.r2, &one_lit, &zero_lit, &real_eq)?;

    // The w axis: `i1 + 0 = 0 + i2`, which is `i1 = i2`.
    let imag_eq = peano::chain(&[
        peano::add_zero_at(&product.i1)?,            // i1 + 0 = i1
        i1_is_i2,                                    //        = i2
        sym(nat_env(), &peano::add_zero_at(&product.i2)?)?,     //        = i2 + 0
        peano::add_comm_at(&product.i2, &zero_lit)?, //        = 0 + i2
    ])?;
    let imag = z_intro(&product.i1, &product.i2, &zero_lit, &zero_lit, &imag_eq)?;

    let equality = and_intro(nat_env(), &real, &imag)?;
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
    imp_intro(nat_env(), &hyp, &t)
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
    let equality = and_intro(nat_env(), &real, &imag)?;
    let body = Prop::And(
        Box::new(is_unit(&named(U))),
        Box::new(element_eq(&mul_coordinates(&named(U), x), x)),
    );
    let proof = and_intro(nat_env(), &unit_one()?, &equality)?;
    let t = intro4(
        U,
        &body,
        [Term::lit(1), Term::lit(0), Term::lit(0), Term::lit(0)],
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
    let equality = and_intro(nat_env(), &real, &imag)?;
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
pub fn rational_mul(p: &Term, z: &Coords) -> Result<Thm, Error> {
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
    and_intro(nat_env(), &real, &imag)
}

/// The coordinate statement  |-  `p | z`.
///
/// The two quotients the hypothesis carries are the four coordinates of the
/// witness, in order: `p*a`, `p*b`, `p*c`, `p*d` are what `p` multiplies the
/// coordinates by, and `rational_mul` says so.
pub fn divides_of_coordinates(p: &Term, z: &Coords) -> Result<Thm, Error> {
    let (a, b, c, d) = ("ra", "rb", "rc", "rd");
    let real_body = |a: &str, b: &str| {
        Prop::ZEq(
            z.r1.clone(),
            z.r2.clone(),
            p.clone() * Term::var(a),
            p.clone() * Term::var(b),
        )
    };
    let imag_body = |c: &str, d: &str| {
        Prop::ZEq(
            z.i1.clone(),
            z.i2.clone(),
            p.clone() * Term::var(c),
            p.clone() * Term::var(d),
        )
    };
    let real_pair = Prop::Exists("b".to_string(), Box::new(real_body(a, "b")));
    let imag_pair = Prop::Exists("d".to_string(), Box::new(imag_body(c, "d")));
    let hypothesis = rational_coordinate_divides(p, z);
    let h = assume(nat_env(), hypothesis.clone())?;

    let witness = Coords::new(
        &Term::var(a),
        &Term::var(b),
        &Term::var(c),
        &Term::var(d),
    );
    let scaled = rational_mul(p, &witness)?;
    let both = and_intro(nat_env(), 
        &z::z_sym(&assume(nat_env(), real_body(a, b))?)?,
        &z::z_sym(&assume(nat_env(), imag_body(c, d))?)?,
    )?;
    let equality = element_trans(&scaled, &both)?;
    let body = product_eq(&rational(p), &named(W), z);
    let exists = intro4(
        W,
        &body,
        [Term::var(a), Term::var(b), Term::var(c), Term::var(d)],
        &equality,
    )?;

    let t = exists_elim(nat_env(), &assume(nat_env(), imag_pair.clone())?, d, &exists)?;
    let t = exists_elim(nat_env(), &and_elim_right(nat_env(), &h)?, c, &t)?;
    let t = exists_elim(nat_env(), &assume(nat_env(), real_pair.clone())?, b, &t)?;
    let t = exists_elim(nat_env(), &and_elim_left(nat_env(), &h)?, a, &t)?;
    imp_intro(nat_env(), &hypothesis, &t)
}

/// `p | z`  |-  the coordinate statement.
pub fn coordinates_of_divides(p: &Term, z: &Coords) -> Result<Thm, Error> {
    let (s1, s2, s3, s4) = ("s1", "s2", "s3", "s4");
    let hypothesis = divides(&rational(p), z);
    let h = assume(nat_env(), hypothesis.clone())?;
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
    let opened = assume(nat_env(), innermost.clone())?;
    let real = z::z_sym(&z::z_trans(
        &z::z_sym(&and_elim_left(nat_env(), &scaled)?)?,
        &and_elim_left(nat_env(), &opened)?,
    )?)?;
    let imag = z::z_sym(&z::z_trans(
        &z::z_sym(&and_elim_right(nat_env(), &scaled)?)?,
        &and_elim_right(nat_env(), &opened)?,
    )?)?;

    let real_body = Prop::ZEq(
        z.r1.clone(),
        z.r2.clone(),
        p.clone() * Term::var("a"),
        p.clone() * Term::var("b"),
    );
    let imag_body = Prop::ZEq(
        z.i1.clone(),
        z.i2.clone(),
        p.clone() * Term::var("c"),
        p.clone() * Term::var("d"),
    );
    let real_pair = Prop::Exists(
        "b".to_string(),
        Box::new(Prop::ZEq(
            z.r1.clone(),
            z.r2.clone(),
            p.clone() * Term::var("a"),
            p.clone() * Term::var("b"),
        )),
    );
    let imag_pair = Prop::Exists(
        "d".to_string(),
        Box::new(Prop::ZEq(
            z.i1.clone(),
            z.i2.clone(),
            p.clone() * Term::var("c"),
            p.clone() * Term::var("d"),
        )),
    );
    let real_at_s1 = subst(&real_body, "a", &Term::var(s1))?;
    let real_exists = exists_intro(nat_env(), &real_at_s1, "b", &Term::var(s2), &real)?;
    let real_exists = exists_intro(nat_env(), &real_pair, "a", &Term::var(s1), &real_exists)?;
    let imag_at_s3 = subst(&imag_body, "c", &Term::var(s3))?;
    let imag_exists = exists_intro(nat_env(), &imag_at_s3, "d", &Term::var(s4), &imag)?;
    let imag_exists = exists_intro(nat_env(), &imag_pair, "c", &Term::var(s3), &imag_exists)?;
    let both = and_intro(nat_env(), &real_exists, &imag_exists)?;

    let t = exists_elim(nat_env(), &assume(nat_env(), tail3)?, s4, &both)?;
    let t = exists_elim(nat_env(), &assume(nat_env(), tail2)?, s3, &t)?;
    let t = exists_elim(nat_env(), &assume(nat_env(), tail1)?, s2, &t)?;
    let t = exists_elim(nat_env(), &h, s1, &t)?;
    imp_intro(nat_env(), &hypothesis, &t)
}

/// `3 = (1 + w) * (1 - w) * (1 - w)`: the rational prime `3` ramifies.
///
/// `w` satisfies `w^2 + w + 1 = 0`, so `(1 - w)^2 = 1 - 2w + w^2 = -3w`, and
/// `(1 + w)(-3w) = -3w - 3w^2 = -3w + 3 + 3w = 3`. Both sides are numerals and
/// products of numerals, so the statement is a computation in the four coordinates
/// and nothing in it needs a symbol.
pub fn three_is_one_plus_omega_times_one_minus_omega_squared() -> Result<Thm, Error> {
    let square = mul_coordinates(&one_minus_omega(), &one_minus_omega());
    let left = rational(&Term::lit(3));
    let right = mul_coordinates(&one_plus_omega(), &square);
    element_by_value(&left, &right)
}

/// `(1 - w)^2` divides `3`, and `1 + w` is the witness.
pub fn one_minus_omega_squared_divides_three() -> Result<Thm, Error> {
    let divisor = mul_coordinates(&one_minus_omega(), &one_minus_omega());
    let body = product_eq(&divisor, &named(W), &rational(&Term::lit(3)));
    let proof = element_by_value(
        &mul_coordinates(&divisor, &one_plus_omega()),
        &rational(&Term::lit(3)),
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
        [Term::lit(0), Term::lit(1), Term::lit(0), Term::lit(0)],
        &proof,
    )
}

/// `w` is a unit: its inverse is `w^2 = -1 - w`, which is `(0, 1, 0, 1)`.
pub fn unit_omega() -> Result<Thm, Error> {
    let u = omega();
    let inverse = Coords::new(&Term::lit(0), &Term::lit(1), &Term::lit(0), &Term::lit(1));
    let proof = element_by_value(&mul_coordinates(&u, &inverse), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [Term::lit(0), Term::lit(1), Term::lit(0), Term::lit(1)],
        &proof,
    )
}

/// `w*w = -1 - w`: the square of `w`, with both axes negative.
fn omega_squared() -> Coords {
    Coords::new(&Term::lit(0), &Term::lit(1), &Term::lit(0), &Term::lit(1))
}

/// `-w*w = 1 + w`: minus the square of `w`, with both axes positive.
fn minus_omega_squared() -> Coords {
    Coords::new(&Term::lit(1), &Term::lit(0), &Term::lit(1), &Term::lit(0))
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
        [Term::lit(0), Term::lit(0), Term::lit(1), Term::lit(0)],
        &proof,
    )
}

/// `w*w*w = 1`: three multiplications by `w` come back to `1`.
///
/// The relation is in the representation - `w*w` is the pair `-1 - w` - so this is
/// the evaluation of `(w*w)*w` and nothing else. `unit_omega_squared` already
/// performs that evaluation inside its own proof, because `w` is the inverse of
/// `w*w` and the inverse is found by multiplying; here it is the statement, which
/// is what anything counting the three multiplications wants to name.
pub fn omega_cubed() -> Result<Thm, Error> {
    let cube = mul_coordinates(&omega_squared(), &omega());
    element_by_value(&cube, &one())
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
        [Term::lit(0), Term::lit(0), Term::lit(0), Term::lit(1)],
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
    and_intro(nat_env(), &real, &imag)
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
        acc = and_intro(nat_env(), &t, &acc)?;
    }
    Ok(acc)
}

/// `-w` is a unit: its inverse is `1 + w`, which is `(1, 0, 1, 0)`.
pub fn unit_minus_omega() -> Result<Thm, Error> {
    let u = minus_omega();
    let inverse = Coords::new(&Term::lit(1), &Term::lit(0), &Term::lit(1), &Term::lit(0));
    let proof = element_by_value(&mul_coordinates(&u, &inverse), &one())?;
    let body = element_eq(&mul_coordinates(&u, &named(V)), &one());
    intro4(
        V,
        &body,
        [Term::lit(1), Term::lit(0), Term::lit(1), Term::lit(0)],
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
    let p = Term::var("p");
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
        ("omega_cubed", omega_cubed()?),
        ("unit_of_norm_one", all4(names, &unit_of_norm_one(&x)?)?),
        ("associated_refl", all4(names, &associated_refl(&x)?)?),
        ("irreducible_is_not_unit", all4(names, &irreducible_is_not_unit(&x)?)?),
        ("prime_is_not_unit", all4(names, &prime_is_not_unit(&x)?)?),
        ("divides_mul_right", all4(xs, &all4(ys, &divides_mul_right(&x, &y)?)?)?),
        ("divides_mul_left", all4(xs, &all4(ys, &divides_mul_left(&x, &y)?)?)?),
        ("rational_mul_is_coordinatewise", all_intro(nat_env(), "p", &all4(names, &rational_mul(&p, &x)?)?)?),
        ("divides_of_coordinates", all_intro(nat_env(), "p", &all4(names, &divides_of_coordinates(&p, &x)?)?)?),
        ("coordinates_of_divides", all_intro(nat_env(), "p", &all4(names, &coordinates_of_divides(&p, &x)?)?)?),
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
            element_norm_unique(&coords("x"), &Term::var("n"), &Term::var("np"))?,
        ),
])
}

#[cfg(test)]
mod tests {

    #[test]
    fn the_element_norm_is_one_witness_and_one_value() {
        let x = coords("x");
        let (n, np) = (Term::var("n"), Term::var("np"));
        println!("element_norm: {}", crate::peano::show(&element_norm(&x, &n)));
        let t = element_norm_unique(&x, &n, &np).unwrap();
        println!(
            "element_norm_unique steps={} occ={}",
            t.steps(),
            t.occurrences()
        );
        println!("  {}", crate::peano::show(t.concl()));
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
        let p = Term::var("p");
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
mod one_mul_on_the_axiom_path {
    use crate::kernel::Term;

    /// `1 * x = x` at the head costs 18 recorded steps, against 222 for the
    /// commuted form it replaced: `mul_comm_at(Lit(1), x)` alone was 148 and
    /// `mul_one_at` 99, and the two together are the same statement.
    #[test]
    fn head_step_reads_one_mul_in_eighteen_steps() {
        let x = Term::var("x");
        let e = Term::lit(1) * x.clone();
        let t = super::head_step(&e).unwrap().expect("a head step");
        assert_eq!(*t.concl(), crate::kernel::Prop::Eq(e.clone(), x.clone()));
        let steps = crate::recorder::distinct_steps(t.trace.as_ref().expect("recorded"));
        assert_eq!(steps, 18, "1 * x = x at the head");
    }
}
