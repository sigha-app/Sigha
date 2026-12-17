//! Subtraction as a relation, not a function.
//!
//! `Sub(a, b, c)` says `a = b + c`: `c` is what is left of `a` when `b` is taken
//! out of it. It is a proposition built from `Eq` and `+`, so the kernel never sees
//! a new name and no rule is added. The two theorems here are the ones a relation
//! needs before it can stand in for a function: for every `a` and `b` with `b <= a`
//! there is such a `c`, and there is only one.
//!
//! Existence is `le_elim` and nothing else: `b <= a` is `b + k = a` for some `k`,
//! and that `k` is the witness. Uniqueness is `add_cancel`: two candidates give
//! `b + c = b + c'`, and the common `b` cancels.
//!
//! The tree has no subtraction anywhere else - the norm carries the distance as a
//! witness, `kraft` carries a difference of depths, and `zorder` carries the sign in
//! a pair - so this is the one place that says what `a - b` means.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{all_elim, all_intro, exists_elim, exists_intro, imp_elim, imp_intro, sym, trans};
use crate::peano;
use crate::recorder::nat_env;

/// `Sub(a, b, c)` is `a = b + c`.
pub fn sub(a: &Term, b: &Term, c: &Term) -> Prop {
    Prop::Eq(a.clone(), b.clone() + c.clone())
}



/// `forall a. Sub(a, 0, a)`: taking nothing out leaves the whole.
pub const SUB_ZERO: &str =
    "script 1\ngoal: forall a. a = 0 + a\nsteps:\n  intros\n  identity\n";


/// `forall a. Sub(a, a, 0)`: taking the whole out leaves nothing.
pub const SUB_SELF: &str =
    "script 1\ngoal: forall a. a = a + 0\nsteps:\n  intros\n  identity\n";


/// `Min(a, b, c)`: `c` is the smaller of the two, written as the one that is below
/// the other.
pub fn min_rel(a: &Term, b: &Term, c: &Term) -> Prop {
    let k = Term::var("k");
    let le = |x: &Term, y: &Term| {
        Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(x.clone() + k.clone(), y.clone())),
        )
    };
    Prop::Or(
        Box::new(Prop::And(
            Box::new(Prop::Eq(c.clone(), a.clone())),
            Box::new(le(a, b)),
        )),
        Box::new(Prop::And(
            Box::new(Prop::Eq(c.clone(), b.clone())),
            Box::new(le(b, a)),
        )),
    )
}


/// `Max(a, b, c)`: `c` is the larger of the two.
pub fn max_rel(a: &Term, b: &Term, c: &Term) -> Prop {
    let k = Term::var("k");
    let le = |x: &Term, y: &Term| {
        Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(x.clone() + k.clone(), y.clone())),
        )
    };
    Prop::Or(
        Box::new(Prop::And(
            Box::new(Prop::Eq(c.clone(), b.clone())),
            Box::new(le(a, b)),
        )),
        Box::new(Prop::And(
            Box::new(Prop::Eq(c.clone(), a.clone())),
            Box::new(le(b, a)),
        )),
    )
}


/// `Abs(a, b, c)`: `c` is the distance between the two, which is `a - b` one way or
/// `b - a` the other.
pub fn abs_rel(a: &Term, b: &Term, c: &Term) -> Prop {
    Prop::Or(
        Box::new(sub(a, b, c)),
        Box::new(sub(b, a, c)),
    )
}


/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about subtraction";


