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

use crate::eisenstein::{element_eq, mul_coordinates, Coords};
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
                Box::new(Prop::Eq(z.r1.clone().clone() + p.clone() * b.clone(), p.clone() * a.clone() + z.r2.clone().clone())),
            )),
        )),
        Box::new(Prop::Exists(
            "c".to_string(),
            Box::new(Prop::Exists(
                "d".to_string(),
                Box::new(Prop::Eq(z.i1.clone().clone() + p.clone() * d.clone(), p.clone() * c.clone() + z.i2.clone().clone())),
            )),
        )),
    )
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










/// The order the two factors of a product are written in, for `factors_ordered`.
fn shape_key(e: &Term) -> String {
    format!("{e:?}")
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













/// `w*w = -1 - w`: the square of `w`, with both axes negative.
fn omega_squared() -> Coords {
    Coords::new(&Term::lit(0), &Term::lit(1), &Term::lit(0), &Term::lit(1))
}

/// `-w*w = 1 + w`: minus the square of `w`, with both axes positive.
fn minus_omega_squared() -> Coords {
    Coords::new(&Term::lit(1), &Term::lit(0), &Term::lit(1), &Term::lit(0))
}







/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the number theory on the Eisenstein integers";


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
