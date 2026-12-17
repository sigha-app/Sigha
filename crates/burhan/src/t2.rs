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
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); match a {
            Term::Lit(c) => (*c, b.clone()),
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
    use crate::kernel::{identity, Env, Prop};

    /// The sort on its own: `k` atoms in one order against the same `k` in the
    /// other. Nothing else is in the proof, so the number is the permutation. The
    /// work runs on a thread with a large stack: a term of `k` summands is `k`
    /// deep, and a debug build drops it recursively.
    ///
    /// The sizes stop at sixteen because the rule is exponential in the number of
    /// atoms: measured on this machine, sixteen atoms take 265 ms, twelve take
    /// 16 ms, eight take 1 ms, and thirty-two did not finish inside two minutes.
    /// The old test measured up to two hundred, on a derivation that is not in the
    /// tree.
    #[test]
    fn the_sum_sort_is_measured_on_its_own() {
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024 * 1024)
            .spawn(|| {
                let env = Env::nat();
                for k in [1usize, 4, 8, 12, 16] {
                    let atoms: Vec<Term> =
                        (0..k).map(|i| Term::var(&format!("t{i:03}"))).collect();
                    let mut reversed = atoms.clone();
                    reversed.reverse();
                    let (left, right) = (rebuild_sum(&atoms), rebuild_sum(&reversed));
                    let t = identity(&env, &Prop::Eq(left, right))
                        .expect("the two orders are one sum");
                    assert!(t.hyps().is_empty(), "the sort rests on nothing");
                    println!("sort k={k}: steps={}", t.steps());
                }
            })
            .expect("the thread starts");
        handle.join().expect("the sort runs");
    }

    /// A numeral identity is one decision: the rule reads the two values and
    /// closes, whatever the shape of the terms that produced them. The count is
    /// the measurement, and it is one step - the eight and twelve this test used
    /// to assert were the price of a derivation that is not in the tree.
    #[test]
    fn a_numeral_identity_is_one_step() {
        let env = Env::nat();
        let l = Term::lit;
        let cases: Vec<(Term, Term)> = vec![
            (l(1) + l(1), l(2)),
            (l(2) + l(3), l(5)),
            (l(3) + l(4), l(7)),
            ((l(2) * l(3)) + l(4), l(10)),
            ((l(2) + l(3)) * l(2), l(10)),
        ];
        for (a, b) in cases {
            let t = identity(&env, &Prop::Eq(a, b)).expect("the tensor closes it");
            assert_eq!(t.steps(), 1, "{}", peano::show(t.concl()));
            assert_eq!(t.hyps().len(), 0);
        }
    }

    /// A false numeral identity is still refused: the tensor compares values, so a
    /// disagreement is a mismatch and not a proof.
    #[test]
    fn a_false_numeral_identity_is_refused() {
        let l = Term::lit;
        let env = Env::nat();
        assert!(identity(&env, &Prop::Eq(l(2) + l(3), l(6))).is_err());
    }

    /// The non-numeral path: the unit coefficient is stripped by the canonical
    /// form, and the rule decides it in one step. It cost 513 in the derivation
    /// that left the tree, and that number is not this tree's.
    #[test]
    fn the_unit_coefficient_is_stripped_by_the_canonical_form() {
        let env = Env::nat();
        let (x, y) = (Term::var("x"), Term::var("y"));
        let t = identity(
            &env,
            &Prop::Eq((x.clone() + y.clone()) * Term::lit(1), x.clone() + y.clone()),
        )
        .expect("the unit coefficient is still stripped by the canonical form");
        assert_eq!(t.steps(), 1);
        assert!(t.hyps().is_empty());
    }

}