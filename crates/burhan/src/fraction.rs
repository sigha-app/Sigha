//! Nonnegative fractions as representatives with positive denominators.
//! Equality of values is a proposition, not equality of representatives.
//! This is a library, not a general quotient type.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::numeral::Op;
use crate::recorder::{exists_elim, imp_elim, imp_intro, refl, sym, trans};
use crate::{order, peano};
use crate::recorder::nat_env;

#[derive(Clone, Debug)]
pub struct Fraction {
    numerator: Term,
    predecessor: Term,
}

impl Fraction {
    /// Construct `numerator / S(predecessor)`, including symbolic inputs.
    pub fn from_predecessor(numerator: Term, predecessor: Term) -> Self {
        Self {
            numerator,
            predecessor,
        }
    }

    pub fn literal(numerator: u128, denominator: u128) -> Result<Self, Error> {
        let predecessor = denominator
            .checked_sub(1)
            .ok_or(Error::Refused("fraction: denominator must be positive".to_string()))?;
        Ok(Self::from_predecessor(
            Term::lit(numerator),
            Term::lit(predecessor),
        ))
    }

    pub fn denominator(&self) -> Term {
        Term::Succ(Box::new(self.predecessor.clone()))
    }

    pub fn equivalent(&self, other: &Self) -> Prop {
        Prop::Eq(
            self.numerator.clone() * other.denominator(),
            other.numerator.clone() * self.denominator(),
        )
    }

    fn product_predecessor(&self, other: &Self) -> Term {
        other.predecessor.clone() + self.predecessor.clone() * other.denominator()
    }

    pub fn plus(&self, other: &Self) -> Self {
        Self::from_predecessor(
            self.numerator.clone() * other.denominator()
                + other.numerator.clone() * self.denominator(),
            self.product_predecessor(other),
        )
    }

    pub fn times(&self, other: &Self) -> Self {
        Self::from_predecessor(
            self.numerator.clone() * other.numerator.clone(),
            self.product_predecessor(other),
        )
    }



    /// `a/b <= c/d` is the tree's own `Le`: some `k` with `a*d + k = c*b`.
    ///
    /// The denominator is a successor by construction - `from_predecessor` keeps
    /// `S(p)`, never a numeral that could be zero - so cross-multiplying is
    /// monotone with no hypothesis about signs, and this relation needs no case
    /// split that the rest of the tree does not already have.
    pub fn le(&self, other: &Self, witness: Term) -> Prop {
        Prop::Le(
            self.numerator.clone() * other.denominator(),
            other.numerator.clone() * self.denominator(),
            witness,
        )
    }

    /// `a/b <= c/d` with its witness bound, which is the shape a statement uses.
    pub fn le_exists(&self, other: &Self, name: &str) -> Prop {
        Prop::Exists(
            name.to_string(),
            Box::new(self.le(other, Term::var(name))),
        )
    }

    /// `a/b <= c/d` at the module's own name for the witness.
    pub fn le_prop(&self, other: &Self) -> Prop {
        self.le_exists(other, "k")
    }

    /// `a/b <= c/d` by the other definition: `c/d` is `a/b` plus something.
    ///
    /// Kept beside `le` on purpose. `equivalent(c, a.plus(q))` is invariant under
    /// equivalent replacements of `a` and of `c` for free - `fraction_add_congruence`
    /// and `fraction_transitive` are already theorems here - while `le`'s
    /// invariance is the hard direction (see the note at the end of the file).
    pub fn le_by_quotient(&self, other: &Self, name: &str) -> Prop {
        let quotient = Fraction::from_predecessor(
            Term::var(name),
            Term::var(&format!("{name}_p")),
        );
        Prop::Exists(
            name.to_string(),
            Box::new(Prop::Exists(
                format!("{name}_p"),
                Box::new(other.equivalent(&self.plus(&quotient))),
            )),
        )
    }
}

// The reorderings below are semiring identities in the existing prover's
// fragment. The result is a kernel theorem, not a comparison of normal forms.










/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about fractions";


fn representative(n: &str, p: &str) -> Fraction {
    Fraction::from_predecessor(Term::var(n), Term::var(p))
}








#[cfg(test)]
mod tests {
    use super::*;

    fn peel<'a>(t: &'a Thm, names: &[&str]) -> &'a Prop {
        assert!(t.hyps().is_empty());
        let mut body = t.concl();
        for wanted in names {
            let Prop::All(name, inner) = body else {
                panic!("missing binder {wanted}")
            };
            assert_eq!(name, wanted);
            body = inner;
        }
        body
    }

    fn implies(a: Prop, b: Prop) -> Prop {
        Prop::Imp(Box::new(a), Box::new(b))
    }

    #[test]
    fn literal_equality_inequality_and_reflexivity_are_theorems() {
        let (a, b, c, self_pair) = (
            Fraction::literal(1, 2).unwrap(),
            Fraction::literal(2, 4).unwrap(),
            Fraction::literal(2, 5).unwrap(),
            Fraction::literal(2, 3).unwrap(),
        );
        let equal = fraction_literal_comparison(&a, &b).unwrap();
        assert_eq!(equal.concl(), &a.equivalent(&b));
        assert!(equal.hyps().is_empty());
        let unequal = fraction_literal_comparison(&a, &c).unwrap();
        assert_eq!(unequal.concl(), &implies(a.equivalent(&c), Prop::False));
        assert!(unequal.hyps().is_empty());
        let same =
            fraction_literal_comparison(&self_pair, &Fraction::literal(2, 3).unwrap()).unwrap();
        assert_eq!(same.concl(), &self_pair.equivalent(&self_pair));
        assert!(same.hyps().is_empty());
        assert_eq!(same.steps(), 1);
        assert!(matches!(Fraction::literal(0, 0), Err(Error::Refused(_.to_string()))));
    }

    #[test]
    fn operations_prove_that_their_denominator_is_the_positive_product() {
        let (a, b) = (representative("n1", "p1"), representative("n2", "p2"));
        let proof = a.denominator_product(&b).unwrap();
        assert!(proof.hyps().is_empty());
        for result in [a.plus(&b), a.times(&b)] {
            assert!(matches!(result.denominator(), Term::Succ(_)));
            assert_eq!(
                proof.concl(),
                &Prop::Eq(a.denominator() * b.denominator(), result.denominator())
            );
        }
    }

    #[test]
    fn symbolic_equivalence_and_congruence_have_the_expected_closed_statements() {
        let (a, b, c, _d) = (
            representative("n1", "p1"),
            representative("n2", "p2"),
            representative("n3", "p3"),
            representative("n4", "p4"),
        );
        let names = ["n1", "p1", "n2", "p2", "n3", "p3", "n4", "p4"];
        let symmetric = fraction_symmetric().unwrap();
        assert_eq!(
            peel(&symmetric, &names[..4]),
            &implies(a.equivalent(&b), b.equivalent(&a))
        );
        let left = fraction_le_respects_the_left_equivalence().unwrap();
        assert_eq!(
            peel(&left, &names[..6]),
            &implies(
                a.equivalent(&b),
                implies(
                    Prop::Exists("k".to_string(), Box::new(a.le(&c, Term::var("k")))),
                    Prop::Exists(
                        "k".to_string(),
                        Box::new(Prop::Eq(
                            b.numerator.clone() * c.denominator() + Term::var("k"),
                            c.numerator.clone() * b.denominator(),
                        )),
                    ),
                )
            )
        );
        let right = fraction_le_respects_the_right_equivalence().unwrap();
        assert_eq!(
            peel(&right, &names[..6]),
            &implies(
                b.equivalent(&c),
                implies(
                    Prop::Exists("k".to_string(), Box::new(a.le(&b, Term::var("k")))),
                    Prop::Exists(
                        "k".to_string(),
                        Box::new(Prop::Eq(
                            a.numerator.clone() * c.denominator() + Term::var("k"),
                            c.numerator.clone() * a.denominator(),
                        )),
                    ),
                )
            )
        );
        println!(
            "kernel steps: symmetry {}, left {}, right {}",
            symmetric.steps(),
            left.steps(),
            right.steps()
        );
    }
}

// A note on `le` and equivalence, because the shape of the proof is decided here
// and not in the lemma.
//
// `le(a/b, c/d)` is `Le(a*d, c*b)`, and `le(a'/b', c/d)` is `Le(a'*d, c*b')`. The
// two are not the same statement and no rewriting makes them one: `a/b = a'/b'`
// does not give `a = a'` (1/2 = 2/4 and 1 != 2), so the terms being compared
// cannot be replaced term by term. The only route is to multiply both statements
// by a common positive factor until the cross products agree, and then divide it
// out again - and dividing it out is multiplicative cancellation for `Le`:
//
//     a * S(m) <= b * S(m)  |-  a <= b
//
// `order.rs` has the additive form (`le_cancel_right`) and the one-sided
// multiplicative form (`mul_le_left`), and it does not have this one. Without it
// the equivalence lemma is not provable, so it is the lemma the work depends on,
// and it is not a formality: `Le(a*Sm, b*Sm, k)` is `a*Sm + k = b*Sm`, the sum
// blocks `mul_cancel`, and the honest route is the order itself - if `b < a` then
// `b*Sm < a*Sm`, so `a <= b` follows from trichotomy, which needs the strict order
// `order.rs` builds for `le_antisym_of` and `le_trans`.
//
// The other definition in this file, `le_by_quotient`, has the opposite property:
// its invariance is two existing theorems, and its totality and antisymmetry are
// the arithmetic. Which of the two carries the module is a choice about where to
// spend the proof, not a choice about which is true; the two are equivalent, and
// the equivalence is the cancellation lemma above.

#[cfg(test)]
mod script_probe {
    use super::*;

    /// `fraction_symmetric`, the implication shape: `under!` then `close!`.
    #[test]
    fn fraction_symmetric_as_a_script() -> Result<(), Error> {
        let hand = super::fraction_symmetric().expect("hand");
        let (a, b) = (representative("n1", "p1"), representative("n2", "p2"));
        let eq = a.equivalent(&b);
        let t = crate::under!(eq.clone(), |h| { Ok::<Thm, Error>(sym(nat_env(), &h)?) }).expect("under");
        let script = crate::close!(t, "n1", "p1", "n2", "p2").expect("close");
        crate::tactics::report_probe("fraction_symmetric", &hand, &script);
        Ok(())
    }
}
