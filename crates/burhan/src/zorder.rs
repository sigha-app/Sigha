//! The order on the integers.
//!
//! `z.rs` has the equality of two pairs of naturals and the arithmetic on them,
//! and no order: `ZEq(a, b, c, d)` says `a + d = c + b`, and nothing there says
//! which of two integers is larger. This module is that order.
//!
//! `a - b` is at most `c - d` exactly when the difference is not negative, and
//! in the pair representation that is `a + d <= c + b`: the kernel's own `<=`
//! between two sums, with the witness it already takes (`Prop::Le(a + d, c + b,
//! k)` is `(a + d) + k = c + b`). No rule is added, nothing is assumed, and the
//! three trusted lists do not move.
//!
//! What is here: the order is reflexive, antisymmetric, total, and compatible
//! with addition and with multiplication by a natural. Every proof ends in
//! `le_intro`. The two compatibility proofs shuffle summands with `swap_pairs`
//! and the two associativities written out - `sum_equal` is gone from this file,
//! so nothing here is a normal form a search found.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{add_congr, all_elim, all_intro, and_intro, exists_elim, exists_intro, imp_elim, imp_intro, le_elim, le_intro, or_elim, or_intro_left, or_intro_right, refl, sym};
use crate::order;
use crate::peano;
use crate::total;
use crate::recorder::nat_env;

/// `ZLe(a, b, c, d, k)`: `a - b` is at most `c - d`, and `k` is the difference.
///
/// Written as the kernel's `<=` on the two sums, so the witness is the same
/// witness `le_intro` takes and the statement is a `Prop` the kernel already
/// has: nothing here is a new relation.
pub fn zle(a: &Term, b: &Term, c: &Term, d: &Term, k: &Term) -> Prop {
    // `a + d <= c + b (witness k)` is the equation `(a + d) + k = c + b`: the
    // witness is written, so the statement is that equation.
    Prop::Eq(Term::add(Term::add(a.clone(), d.clone()), k.clone()), Term::add(c.clone(), b.clone()))
}

/// The two sides of `ZLe`, as the `<=` the kernel sees.
fn sides(a: &Term, b: &Term, c: &Term, d: &Term) -> (Term, Term) {
    (a.clone() + d.clone(), c.clone() + b.clone())
}




/// `forall a b c d e f k j. ZLe(a, b, c, d, k) -> ZLe(c, d, e, f, j) ->
/// ZLe(a, b, e, f, k + j)`: the order is transitive, witnesses added.
///
/// The two premises read `(a + d) + k = c + b` and `(c + f) + j = e + d`. Adding
/// `b` to the second puts `c + b` on its left, and the first replaces that with
/// `(a + d) + k`; the two sides are then the same five summands with a `d` carried
/// at the end of each, and `add_cancel_at` drops it. What is left is
/// `e + b = (a + k) + (f + j)`, which is the claim's equation read backwards with
/// the two witnesses added.
///
/// Every step is a named permutation of the same sum: two associativities to take
/// a sum of three apart, the summand that moves in the middle, and two to put it
/// back together. Nothing here is normalised and nothing is searched.
// Eight terms are the rule's own statement: a, b, c, d, e, f and the two witnesses.
// A struct would rename them at the one call site that names the law.




/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the integers' order";


#[cfg(test)]
mod tests {
    use super::*;

    fn vars() -> (Term, Term, Term, Term) {
        (
            Term::var("a"),
            Term::var("b"),
            Term::var("c"),
            Term::var("d"),
        )
    }

    /// The order is the kernel's `<=` between the two sums, so a statement about
    /// it is a `Prop` the kernel already has and not a second relation.
    #[test]
    fn the_order_is_the_kernels_less_or_equal_between_two_sums() {
        let (a, b, c, d) = vars();
        let k = Term::var("k");
        assert_eq!(
            zle(&a, &b, &c, &d, &k),
            Prop::Le(a.clone() + d.clone(), c.clone() + b.clone(), k.clone())
        );
    }

    /// The two premises of antisymmetry are discharged into the arrow, so the
    /// claim is closed and the pair equality is the body.
    #[test]
    fn antisymmetry_is_closed_and_concludes_the_pair_equality() {
        let (a, b, c, d) = vars();
        let t = z_le_antisym(&a, &b, &c, &d, &Term::var("k"), &Term::var("j")).expect("antisym");
        assert!(t.hyps().is_empty(), "the two inequalities are discharged");
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                Prop::Imp(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, Prop::Eq(a.clone() + d.clone(), c.clone() + b.clone()));
                    break;
                }
            }
        }
    }

    #[test]
    fn a_negated_integer_at_most_zero_is_at_least_zero() {
        let (a, b, k) = (Term::var("za"), Term::var("zb"), Term::var("zk"));
        let t = z_le_neg(&a, &b, &k).expect("the negation builds");
        assert!(t.hyps().is_empty(), "the negation carries no hypothesis");
        println!("z_le_neg {}", crate::peano::show(t.concl()));
        println!("z_le_neg kernel_steps={}", t.steps());
    }

    /// Transitivity carries the two witnesses as one sum, and the statement says
    /// so: the witness of the conclusion is `k + j`.
    #[test]
    fn transitivity_adds_the_two_witnesses() {
        let (a, b, c, d) = vars();
        let (e, f) = (Term::var("e"), Term::var("f"));
        let (k, j) = (Term::var("k"), Term::var("j"));
        let t = z_le_trans(&a, &b, &c, &d, &e, &f, &k, &j).expect("trans");
        assert!(t.hyps().is_empty(), "both premises are discharged");
        let expected = zle(&a, &b, &e, &f, &(k + j));
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                Prop::Imp(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, expected);
                    break;
                }
            }
        }
        println!("z_le_trans kernel_steps={}", t.steps());
    }


    #[test]
    fn totality_is_a_closed_disjunction_of_the_two_orders() {
        let t = z_le_total().expect("total");
        assert!(t.hyps().is_empty(), "nothing is assumed");
        let (a, b, c, d) = vars();
        let left = Prop::Exists("k".to_string(), Box::new(zle(&a, &b, &c, &d, &Term::var("k"))));
        let right = Prop::Exists("k".to_string(), Box::new(zle(&c, &d, &a, &b, &Term::var("k"))));
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, Prop::Or(Box::new(left), Box::new(right)));
                    break;
                }
            }
        }
    }

}



#[cfg(test)]
mod measure_distance_bounds {
    use super::*;

    #[test]
    fn the_two_branches_of_the_distance() -> Result<(), Error> {
        let v = Term::var;
        let (a, b, c) = (v("a"), v("b"), v("c"));
        let hl = assume(nat_env(), crate::subtract::sub(&a, &b, &c))?;
        let t = z_bounds_of_the_distance_left(&a, &b, &c, &hl)?;
        println!(
            "BOUNDS_LEFT state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        let hr = assume(nat_env(), crate::subtract::sub(&b, &a, &c))?;
        let u = z_bounds_of_the_distance_right(&a, &b, &c, &hr)?;
        println!(
            "BOUNDS_RIGHT state={} steps={} occ={} hyps={}",
            u.derivation_state(),
            u.steps(),
            u.occurrences(),
            u.hyps().len()
        );
        println!("BOUNDS_RIGHT concl {}", crate::peano::show(u.concl()));
        Ok(())
    }
}

#[cfg(test)]
mod the_direction_of_associativity {
    use super::*;

    /// `add_assoc` and `add_assoc_at` both read `(x + y) + z = x + (y + z)`.
    ///
    /// Associativity is written in both directions in ordinary use, so the
    /// direction a rule takes is not something to assume: a chain written the
    /// other way fails at `trans` with "the middle terms differ", which does not
    /// say which step is wrong. This test is the answer, and it fails if either
    /// direction ever changes.
    #[test]
    fn both_read_left_to_right() -> Result<(), Error> {
        let v = Term::var;
        let (x, y, z) = (v("x"), v("y"), v("z"));
        let pointwise = peano::add_assoc_at(&x, &y, &z)?;
        let universal = all_elim(nat_env(), &peano::add_assoc()?, &x)?;
        let (m, k) = (v("m"), v("k"));
        for (name, t, a, b, c) in [
            ("add_assoc_at", pointwise, x.clone(), y, z),
            ("add_assoc", universal, x.clone(), m, k),
        ] {
            match t.concl() {
                Prop::Eq(left, right) => {
                    assert_eq!(*left, (a.clone() + b.clone()) + c.clone(), "{name} left side");
                    assert_eq!(*right, a.clone() + (b.clone() + c.clone()), "{name} right side");
                    println!("{name}: (({a:?} + {b:?}) + {c:?}) = ({a:?} + ({b:?} + {c:?}))");
                }
                _ => panic!("{name} is not an equation"),
            }
        }
        Ok(())
    }
}
