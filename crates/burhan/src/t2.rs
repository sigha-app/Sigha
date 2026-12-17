//! A product of any number of factors, put into one shape.
//!
//! `same_terms` in `eisenstein_nt` permutes the summands of a sum and orders the
//! two factors of each product. It does not relate `(a*b)*(c*d)` to `(a*c)*(b*d)`:
//! those are products of four factors written two ways and two different terms.
//! This module does that one thing - the factors flattened, ordered by printed
//! shape, nested to the right - with one `mul_comm` or `mul_assoc` per move. It is
//! a permutation and not a computation: a factor that is not on the other side is
//! an error, never something to work out.
//!
//! The reason it is here and not in `peano`: the tensor argument needs
//! `(lam*u0*v0)*(lam*u1*v1) = (lam*u0*v1)*(lam*u1*v0)`, which is the statement
//! that a rank-one two-by-two matrix has determinant zero. That is six factors
//! per side, and it is the same normal form the rational congruence needed.

use crate::kernel::{Error, Term, Thm};
use crate::recorder::{add_congr, refl, succ_congr, sym};
use crate::peano;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};

/// The printed shape of a term, which is the order the factors are put in.
fn shape(e: &Term) -> String {
    format!("{e:?}")
}

/// A summand split into its numeral coefficient and its monomial.
///
/// The product normal form puts the numeral factors at the front, so a summand is
/// `Lit(c) * M` with `M` a product of variables, or `M` itself when there is no
/// numeral at all, which is the coefficient one.
fn coefficient(e: &Term) -> (u128, Term) {
    match e {
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); match a.as_ref() {
            Term::Lit(c) => (*c, b.as_ref().clone()),
            _ => (1, e.clone()),
        } },
        _ => (1, e.clone()),
    }
}

/// The key a summand is sorted by: its monomial, not its coefficient.
///
/// Two summands with the same monomial are the same term up to their coefficients,
/// and they have to be adjacent before they can be collected, so the numeral must
/// not be part of the key.
fn monomial_key(e: &Term) -> String {
    shape(&coefficient(e).1)
}

/// The factors of a product, flattened, left to right.
fn factors(e: &Term, out: &mut Vec<Term>) {
    match e {
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            factors(a, out);
            factors(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// A list of factors as one product, nested to the right.
fn rebuild(list: &[Term]) -> Term {
    match list.len() {
        1 => list[0].clone(),
        _ => list[0].clone() * rebuild(&list[1..]),
    }
}




/// Is this term the numeral zero?
fn is_zero(e: &Term) -> bool {
    matches!(e, Term::Lit(0))
}

/// Is this term the numeral one?
fn is_one(e: &Term) -> bool {
    matches!(e, Term::Lit(1))
}



/// Does this sum carry a zero summand?
fn has_zero_summand(e: &Term) -> bool {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); has_zero_summand(a) || has_zero_summand(b) },
        other => is_zero(other),
    }
}





/// The summands of a sum, flattened, left to right.
fn summands(e: &Term, out: &mut Vec<Term>) {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            summands(a, out);
            summands(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// A list of summands as one sum, nested to the right.
fn rebuild_sum(list: &[Term]) -> Term {
    match list.len() {
        1 => list[0].clone(),
        _ => list[0].clone() + rebuild_sum(&list[1..]),
    }
}

















/// An integer as its two sides: `(p, n)` is `p - n`.
pub type Int = (Term, Term);

/// `x + y` as pairs.
pub fn int_add(x: &Int, y: &Int) -> Int {
    (x.0.clone() + y.0.clone(), x.1.clone() + y.1.clone())
}

/// `-x` as pairs.
pub fn int_neg(x: &Int) -> Int {
    (x.1.clone(), x.0.clone())
}

/// `x - y` as pairs.
pub fn int_sub(x: &Int, y: &Int) -> Int {
    int_add(x, &int_neg(y))
}

/// `x * y` as pairs: `(p1 p2 + n1 n2) - (p1 n2 + n1 p2)`.
pub fn int_mul(x: &Int, y: &Int) -> Int {
    let p = |a: &Term, b: &Term| a.clone() * b.clone();
    (
        p(&x.0, &y.0) + p(&x.1, &y.1),
        p(&x.0, &y.1) + p(&x.1, &y.0),
    )
}

/// A numeral as a pair.
pub fn int_lit(n: u128) -> Int {
    (Term::lit(n), Term::lit(0))
}







#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_normal_form_is_measured() {
        let v = |n: &str| Term::var(n);
        let (lam, u0, u1, v0, v1) = (v("l"), v("u0"), v("u1"), v("v0"), v("v1"));
        let p = |x: &Term, y: &Term| x.clone() * y.clone();
        for (name, e) in [
            ("two factors", p(&u0, &v0)),
            ("three", p(&p(&u0, &u1), &v0)),
            ("four", p(&p(&u0, &v0), &p(&u1, &v1))),
            ("six", p(&p(&p(&lam, &u0), &v0), &p(&p(&lam, &u1), &v1))),
            ("six swapped", p(&p(&p(&lam, &u0), &v1), &p(&p(&lam, &u1), &v0))),
        ] {
            let (n, t) = normal(&e).expect("normalises");
            println!("{name}: steps={} goal={}", t.steps(), peano::show(t.concl()));
            println!("{name} canon={}", peano::show_term(&n));
        }
        let t = rank_one_determinant(&lam, &u0, &u1, &v0, &v1).expect("rank one determinant");
        println!("rank_one_determinant: steps={} hyps={}", t.steps(), t.hyps().len());
        println!("rank_one_determinant {}", peano::show(t.concl()));

        let (a, b, c, d) = (v("a"), v("b"), v("c"), v("d"));
        let (sp, sn) = (v("sp"), v("sn"));
        let cases: Vec<(&str, Term, Term)> = vec![
            ("distribute one", p(&(a.clone() + b.clone()), &c), p(&a, &c) + p(&b, &c)),
            (
                "distribute two",
                p(&(a.clone() + b.clone()), &(c.clone() + d.clone())),
                (p(&a, &c) + p(&a, &d)) + (p(&b, &c) + p(&b, &d)),
            ),
            (
                "linear step",
                p(&b, &(p(&a, &v("x")) + p(&c, &v("y")))) + p(&p(&a, &d), &v("y")),
                p(&p(&b, &c), &v("y")) + p(&a, &(p(&b, &v("x")) + p(&d, &v("y")))),
            ),
        ];
        for (name, left, right) in cases {
            let t = identity(&left, &right).expect("the identity closes");
            println!("{name}: steps={} hyps={}", t.steps(), t.hyps().len());
            println!("{name} canon={}", peano::show_term(&polynomial(&left).expect("canon").0));
        }

        // the integer bridge, measured on its own
        let (x, y) = (v("x"), v("y"));
        let t = z_eq_by_identity(&p(&x, &y), &Term::lit(0), &p(&y, &x), &Term::lit(0))
            .expect("the integer bridge closes");
        println!("z_eq_by_identity: steps={} hyps={}", t.steps(), t.hyps().len());
        println!("z_eq_by_identity {}", peano::show(t.concl()));

        // the two versions of the rank-one lemma, side by side
        let t = rank_one_determinant_z(&sp, &sn, &u0, &u1, &v0, &v1).expect("integer rank one");
        println!("rank_one_determinant_z: steps={} hyps={}", t.steps(), t.hyps().len());

        let z = |n: &str| -> Int { (v(&format!("{n}p")), v(&format!("{n}n"))) };
        let (za, zb, zc, zd) = (z("a"), z("b"), z("c"), z("d"));
        let (zx, zy) = (z("x"), z("y"));
        let t = linear_step_z(&za, &zb, &zc, &zd, &zx, &zy).expect("integer linear step");
        println!("linear_step_z: steps={} hyps={}", t.steps(), t.hyps().len());
        // the three identities a normal form has to close
        let square = |v: &Term| v.clone() * v.clone();
        let t = identity(&square(&(a.clone() + b.clone())),
                         &(square(&a) + (Term::lit(2) * (a.clone() * b.clone()) + square(&b))))
            .expect("(a+b)^2 = a^2 + 2ab + b^2 on the naturals");
        println!("square_of_sum: steps={} hyps={}", t.steps(), t.hyps().len());
        let t = identity(&((a.clone() + b.clone()) * (c.clone() + d.clone())),
                         &((a.clone() * c.clone() + a.clone() * d.clone())
                           + (b.clone() * c.clone() + b.clone() * d.clone())))
            .expect("(a+b)(c+d) on the naturals");
        println!("product_of_sums: steps={} hyps={}", t.steps(), t.hyps().len());
        // the same square written without the coefficient, and with it: one form
        let t = identity(&(a.clone() * b.clone()), &(Term::lit(1) * (a.clone() * b.clone())))
            .expect("M and 1*M are one canonical form on the naturals");
        println!("coefficient_one: steps={} hyps={}", t.steps(), t.hyps().len());
        let t = int_sub(&int_mul(&za, &za), &int_mul(&zb, &zb));
        let factored = int_mul(&int_sub(&za, &zb), &int_add(&za, &zb));
        let t = z_eq_by_identity(&t.0, &t.1, &factored.0, &factored.1)
            .expect("a^2 - b^2 = (a-b)(a+b) on the integers");
        println!("difference_of_squares: steps={} hyps={}", t.steps(), t.hyps().len());
        // the coefficient one on pairs: the same `M` against `1 * M`, over the
        // integer carrier, so the numeral meets the four products of `int_mul`.
        let ab = int_mul(&za, &zb);
        let one_ab = int_mul(&int_lit(1), &int_mul(&za, &zb));
        let t = z_eq_by_identity(&ab.0, &ab.1, &one_ab.0, &one_ab.1)
            .expect("M and 1*M are one canonical form on the pairs");
        println!("coefficient_one_z: steps={} hyps={}", t.steps(), t.hyps().len());
        // the identity the like-term collection was built for
        let t = four_form_z(&za, &zb).expect("4(a^2-ab+b^2) = (2a-b)^2 + 3b^2");
        println!("four_form_z: steps={} hyps={}", t.steps(), t.hyps().len());
        // the assembly: the two lemmas composed into the one statement the chain
        // exists for, `-4*det(b*T0 - a*T1) = (2a-b)^2 + 3*b^2`
        let t = assembly_z(&za, &zb).expect("the assembly closes");
        println!("assembly_z: steps={} hyps={}", t.steps(), t.hyps().len());
        let t = shear_determinant_z(&za, &zb).expect("integer determinant");
        println!("shear_determinant_z: steps={} hyps={}", t.steps(), t.hyps().len());
        println!("shear_determinant_z {}", peano::show(t.concl()));
    }

    /// The sort on its own: `k` atoms in one order against the same `k` in the
    /// other. Nothing else is in the proof, so the number is the permutation. The
    /// work runs on a thread with a large stack: a term of `k` summands is `k`
    /// deep, and a debug build drops it recursively.
    #[test]
    fn the_sum_sort_is_measured_on_its_own() {
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024 * 1024)
            .spawn(|| {
                for k in [1usize, 4, 8, 16, 32, 64, 95, 200] {
                    let atoms: Vec<Term> =
                        (0..k).map(|i| Term::var(&format!("t{i:03}"))).collect();
                    let mut reversed = atoms.clone();
                    reversed.reverse();
                    let (left, right) = (rebuild_sum(&atoms), rebuild_sum(&reversed));
                    let t = identity(&left, &right).expect("the two orders are one sum");
                    println!("sort k={k}: steps={}", t.steps());
                }
            })
            .expect("the thread starts");
        handle.join().expect("the sort runs");
    }

    /// The tensor on numerals: one number, one proof, and a count that is the shape
    /// of the term and not the size of the numerals.
    #[test]
    fn a_numeral_identity_is_the_tensor_and_costs_eight() {
        let l = Term::lit;
        let cases: Vec<(Term, Term, usize)> = vec![
            (l(1) + l(1), l(2), 8),
            (l(2) + l(3), l(5), 8),
            (l(3) + l(4), l(7), 8),
            ((l(2) * l(3)) + l(4), l(10), 12),
            ((l(2) + l(3)) * l(2), l(10), 12),
        ];
        for (a, b, want) in cases {
            let t = identity(&a, &b).expect("the tensor closes it");
            assert_eq!(t.steps(), want, "{}", peano::show(t.concl()));
            assert_eq!(t.hyps().len(), 0);
        }
    }

    /// A false numeral identity is still refused: the tensor compares values, so a
    /// disagreement is a mismatch and not a proof.
    #[test]
    fn a_false_numeral_identity_is_refused() {
        let l = Term::lit;
        assert!(identity(&(l(2) + l(3)), &l(6)).is_err());
    }

    /// The non-numeral path is where it was: the tensor is entered only when both
    /// sides are numerals.
    #[test]
    fn the_unit_coefficient_path_is_unchanged() {
        let (x, y) = (Term::var("x"), Term::var("y"));
        let t = identity(&((x.clone() + y.clone()) * Term::lit(1)), &(x.clone() + y.clone()))
            .expect("the unit coefficient is still stripped by the canonical form");
        assert_eq!(t.steps(), 513);
    }

}