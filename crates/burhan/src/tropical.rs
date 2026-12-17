//! The first layer of the tropical algebra: `min` as a relation, and what it does.
//!
//! `subtract::min_rel(a, b, m)` says `m` is the smaller of `a` and `b`, and it
//! says it as a disjunction over the kernel's own `Eq` and `+`: `m = a` together
//! with `a <= b`, or `m = b` together with `b <= a`. So `min` is not a function
//! here and there is no `min(a, b)` term to write: a lemma about the smaller of
//! two numbers is a statement with a `Min(_, _, _)` premise, and the premise is
//! what hands the proof its two cases.
//!
//! That shape is why nothing here adds a rule. `min_exists` already says every
//! pair has a smaller one, and every theorem below is the disjunction it returns
//! read one way or the other, so the whole module is `or_elim` over premises the
//! caller supplies.
//!
//! `<=` is spelled the way `min_rel` spells it - `exists k. x + k = y`, an
//! existential over the kernel's `Eq` - and not the kernel's own `Prop::Le`,
//! which carries its witness as a field. The two are different propositions, and
//! the one inside `Min` is the existential, so the inequalities this module
//! hands back are the ones a `Min` premise can be built from.
//!
//! What is here, in the order a tropical algebra needs it:
//!
//! - `min_is_the_least`: the smaller of two numbers is below both of them.
//! - `add_distributes_over_min`: adding a number to the choice adds it to the
//!   answer, which is what makes `min` a semiring operation rather than a
//!   relation with nothing under it.
//! - `min_assoc`: the choice is associative, so `min(a, min(b, c))` and
//!   `min(min(a, b), c)` are the same number. This is the one that has to split
//!   on which of the three is smallest, and it does it with the equalities the
//!   three `Min` premises already carry rather than with `total::le_total`.
//!
//! Every proof is written out: `or_elim` for the cases, `le_trans`,
//! `le_antisym` and the two congruences for the arithmetic. Nothing goes through
//! `prove`, so no theorem here is prover-backed.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{add_congr, all_intro, and_elim_left, and_elim_right, and_intro, exists_elim, exists_intro, imp_elim, imp_intro, or_elim, or_intro_left, or_intro_right, refl, subst, sym};
use crate::peano::{self};
use crate::subtract::min_rel;
use crate::recorder::nat_env;

// ---------------------------------------------------------------------------
// `<=`, spelled the way `min_rel` spells it.

/// The witness name `min_rel` binds its inequality with.
fn k() -> Term {
    Term::var("k")
}

/// `x + k = y`, the body of `x <= y`.
fn le_body(x: &Term, y: &Term) -> Prop {
    Prop::Eq(x.clone() + k(), y.clone())
}

/// `x <= y`: some `k` makes `x + k = y`.
fn le(x: &Term, y: &Term) -> Prop {
    Prop::Exists("k".to_string(), Box::new(le_body(x, y)))
}

/// The two terms of an inequality, read back from the existential stating it.
fn le_terms(t: &Thm) -> Result<(Term, Term), Error> {
    let body = match t.concl() {
        Prop::Exists(_, body) => body,
        _ => return Err(Error::Shape("le_terms: not an inequality")),
    };
    match &**body {
        // `a + k = b` is the call `add(a, k) = b`, and the left side is its first
        // argument.
        Prop::Eq(left, y) => match crate::term_ops::add_parts(left) {
            Some((x, _)) => Ok((x.clone(), y.clone())),
            None => Err(Error::Shape("le_terms: not an inequality")),
        },
        _ => Err(Error::Shape("le_terms: not an inequality")),
    }
}






// ---------------------------------------------------------------------------
// The three theorems.






/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the smaller of two numbers";


#[cfg(test)]
mod tests {
    use super::*;

    /// Peel the binders off a closed theorem and hand back what it states.
    fn under_binders(t: &Thm, count: usize) -> Prop {
        let mut current = t.concl().clone();
        for _ in 0..count {
            current = match current {
                Prop::All(_, next) => *next,
                other => panic!("expected a binder, found {other:?}"),
            };
        }
        current
    }

    /// `Min(a, b, m) -> m <= a and m <= b`, and nothing assumed.
    #[test]
    fn the_smaller_of_two_is_below_both() {
        let t = min_is_the_least().expect("min_is_the_least builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "the premise is discharged");
        let (a, b, m) = (Term::var("a"), Term::var("b"), Term::var("m"));
        let want = Prop::Imp(
            Box::new(min_rel(&a, &b, &m)),
            Box::new(Prop::And(Box::new(le(&m, &a)), Box::new(le(&m, &b)))),
        );
        assert_eq!(under_binders(&t, 3), want);
    }

    /// `Min(b, c, m) -> Min(a + b, a + c, a + m)`, and nothing assumed.
    #[test]
    fn adding_a_number_carries_across_the_choice() {
        let t = add_distributes_over_min().expect("add_distributes_over_min builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "the premise is discharged");
        let (a, b, c, m) = (
            Term::var("a"),
            Term::var("b"),
            Term::var("c"),
            Term::var("m"),
        );
        let (ab, ac, am) = (
            a.clone() + b.clone(),
            a.clone() + c.clone(),
            a.clone() + m.clone(),
        );
        let want = Prop::Imp(
            Box::new(min_rel(&b, &c, &m)),
            Box::new(min_rel(&ab, &ac, &am)),
        );
        assert_eq!(under_binders(&t, 4), want);
    }

    /// `Min(b, c, n) -> Min(a, n, p) -> Min(a, b, q) -> Min(q, c, p)`, closed.
    #[test]
    fn the_choice_is_associative() {
        let t = min_assoc().expect("min_assoc builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "the three premises are discharged");
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let (n, p, q) = (Term::var("n"), Term::var("p"), Term::var("q"));
        let want = Prop::Imp(
            Box::new(min_rel(&b, &c, &n)),
            Box::new(Prop::Imp(
                Box::new(min_rel(&a, &n, &p)),
                Box::new(Prop::Imp(
                    Box::new(min_rel(&a, &b, &q)),
                    Box::new(min_rel(&q, &c, &p)),
                )),
            )),
        );
        assert_eq!(under_binders(&t, 6), want);
    }
}
