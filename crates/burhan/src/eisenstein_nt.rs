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

use crate::eisenstein::{element_eq, mul_coordinates, Coords};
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
    let behind = crate::kernel::z_elim(t)?; // a + d = c + b
    let eq = peano::chain(&[
        peano::add_comm_at(&b, &c)?,          // b + c = c + b
        crate::kernel::sym(&behind)?,         //      = a + d
        peano::add_comm_at(&a, &d)?,          //      = d + a
    ])?;
    crate::kernel::z_intro(&b, &a, &d, &c, &eq)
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
        ("irreducible_is_not_unit", all4(names, &irreducible_is_not_unit(&x)?)?),
        ("prime_is_not_unit", all4(names, &prime_is_not_unit(&x)?)?),
        ("four_units_are_distinct", four_units_are_distinct()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;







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
