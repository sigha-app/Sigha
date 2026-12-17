//! The one lemma totality needs: a natural is zero or a successor.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::*;
use crate::peano;
use crate::recorder::nat_env;

fn zero() -> Term {
    Term::Lit(0)
}

/// `k = 0 or exists j. k = S(j)`, the statement.
fn zero_or_succ_prop(k: &Term) -> Prop {
    Prop::Or(
        Box::new(Prop::Eq(k.clone(), zero())),
        Box::new(Prop::Exists(
            "j".to_string(),
            Box::new(Prop::Eq(k.clone(), Term::Succ(Box::new(Term::var("j"))))),
        )),
    )
}


/// `(S(b) <= a) -> False`, the shape a guard leaves behind: the code refused
/// the case above the bound, so what is left is the negation.
fn not_succ_le(b: &Term, a: &Term) -> Prop {
    Prop::Imp(
        Box::new(le(&Term::Succ(Box::new(b.clone())), a)),
        Box::new(Prop::False),
    )
}


/// `exists j. k = S(j)`.
fn succ_of(k: &Term) -> Prop {
    Prop::Exists(
        "j".to_string(),
        Box::new(Prop::Eq(k.clone(), Term::Succ(Box::new(Term::var("j"))))),
    )
}

/// `a <= b`, as `exists k. a + k = b`.
fn le(a: &Term, b: &Term) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(a.clone() + Term::var("k"), b.clone())),
    )
}

/// `a <= b or b <= a`.
fn total(a: &Term, b: &Term) -> Prop {
    Prop::Or(Box::new(le(a, b)), Box::new(le(b, a)))
}






/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about totality";


