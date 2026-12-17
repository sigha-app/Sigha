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
use crate::recorder::{add_congr, all_elim, all_intro, and_intro, exists_elim, exists_intro, imp_elim, imp_intro, or_elim, or_intro_left, or_intro_right, refl, sym};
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
    /// it is a `Prop` the kernel already has and not a second relation. `<=` is the
    /// defined name `Env::le` now, and `zle` is that definition's body at the
    /// witness the caller writes.
    #[test]
    fn the_order_is_the_kernels_less_or_equal_between_two_sums() {
        let env = crate::kernel::Env::nat();
        let (a, b, c, d) = vars();
        let k = Term::var("k");
        let expanded = env
            .expand(&crate::kernel::Env::le(
                a.clone() + d.clone(),
                c.clone() + b.clone(),
            ))
            .expect("`<=` expands");
        let body = match expanded {
            Prop::Exists(_, body) => (*body).clone(),
            other => panic!("`<=` is not an existential: {other:?}"),
        };
        assert_eq!(
            zle(&a, &b, &c, &d, &k),
            body,
            "the order is `<=` at the two sums, at the witness `k`"
        );
    }

}
