//! `<=` on the naturals, from its definition: `a <= b` when some `k` makes
//! `a + k = b`.
//!
//! Nothing here is assumed. Every theorem builds a witness and hands the kernel
//! the equation behind it, so the only rules involved are `le_intro`,
//! `le_elim` and the arithmetic in `peano`.

use crate::at;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::*;
use crate::peano::*;

fn split(t: &Thm) -> Result<(Term, Term, Term), Error> {
    // An inequality is sugar: `a <= b (witness k)` means `a + k = b`, and that
    // equation is what the kernel holds. The three parts are read off it, so a
    // theorem about an inequality is a theorem about the sum.
    match t.concl() {
        Prop::Eq(lhs, b) => {
            let (a, k) = crate::term_ops::add_parts(lhs)
                .ok_or(Error::Shape("expected an inequality"))?;
            Ok((a.clone(), b.clone(), k.clone()))
        }
        _ => Err(Error::Shape("expected an inequality")),
    }
}




/// `a = c  |-  a <= c`, witness zero.
/// The two terms of `a <= b`, read off a proposition.
///
/// The environment defines `le(a, b)` as `Exists("k", Eq(add(a, k), b))`, and
/// `Env::expand` unfolds a `Prop::Call` before any rule sees it, so a `Thm`
/// never carries the call: every reader of an inequality reads this shape. It is
/// written down once here rather than once per reader.
pub fn le_parts(p: &Prop) -> Option<(&Term, &Term)> {
    let Prop::Exists(_, body) = p else { return None };
    let Prop::Eq(left, right) = &**body else { return None };
    let Term::App(head, args) = left else { return None };
    let Term::Name(name) = &**head else { return None };
    if name != "add" || args.len() != 2 {
        return None;
    }
    Some((&args[0], right))
}











/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about <=";


// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, none, script, test, theorem};
use crate::recorder::nat_env;

// ---------------------------------------------------------------------------
// The cells of the `le` row: this is the module that defines `<=`.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `le` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "le",
    column: "commutative",
    state: "owed",
    evidence: [none("le_commutative")],
    risk: "-",
    shape: "-",
    note: "false: 0 <= 1 holds by lit_le (order.rs:32) and 1 <= 0 is refused; refutations.rs asserts the refusal",
}

cell! {
    row: "le",
    column: "associative",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "`<=` is a relation, not an operation: there is nothing to associate",
}

cell! {
    row: "le",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "le",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "le",
    column: "identity",
    state: "proved",
    evidence: [script("le_refl", "library.proofs"), none("zero_le")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "cancellation",
    state: "owed",
    evidence: [none("le_cancel_right"), test("crates/burhan/tests/proofs.rs::a_term_cancels_on_the_right_of_an_inequality")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "monotone",
    state: "proved",
    evidence: [none("le_trans")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "total",
    state: "owed",
    evidence: [none("le_total")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "distinct",
    state: "owed",
    evidence: [none("le_antisym")],
    risk: "-",
    shape: "-",
    note: "two numbers each at most the other are equal: `add_cancel_at` on `(k + j) + a = 0 + a` gives `k + j = 0`, and `peano::zero_sum_all` gives `k = 0`. The test that witnessed it here called `le_antisym_at`, which left at 333e7b89, and `<=` is the defined name `Env::le` now, so the statement has to be restated before a script can state it. The cell is owed, and the withdrawal is recorded in gates/matrix/withdrawn.tsv",
}

cell! {
    row: "le",
    column: "injective",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "injectivity is a property of a function; `Le(a, b, k)` is a relation with a witness",
}

cell! {
    row: "le",
    column: "transport",
    state: "proved",
    evidence: [none("le_congr_left"), none("le_congr_right")],
    risk: "-",
    shape: "-",
    note: "-",
}


/// `lt(a, b, k)` is `a < b`: `S(a) + k = b`.
///
/// The same proposition the tree wrote by hand as a `Le` with a witness -
/// `eisenstein::three_lt_four` at `eisenstein.rs:653` is one place - with a name.
pub fn lt(a: &Term, b: &Term, k: &Term) -> Prop {
    // `S a <= b (witness k)` is the equation `S a + k = b`. The witness is
    // written, so the statement is the equation and not the existential.
    Prop::Eq(Term::add(Term::succ(a.clone()), k.clone()), b.clone())
}





#[cfg(test)]
mod antisym_tests {
    use super::*;

    // `le_refl_as_a_script` lived here. Its subject was `le_refl`, deleted at
    // `333e7b89`; the law is a row in `gates/probes.tsv` now and the row is a script
    // the kernel runs, so the test that compared a hand-built proof against a scripted
    // one has nothing left to compare.
}

// The `script_probe` module held one test, `le_refl_as_a_script`. Its subject was
// `le_refl`, deleted at `333e7b89`; the law is a row in `gates/probes.tsv` now and the
// row is a script the kernel runs, so a test comparing a hand-built proof against a
// scripted one has nothing left to compare.

#[cfg(test)]
mod lt_tests {
    use super::*;

    /// `lt` is the equation a hand-written proof states: `S a + k = b`. `<=` is a
    /// defined name now, so the witness is written out rather than carried in a
    /// `Le` proposition that no longer exists.
    #[test]
    fn lt_is_the_shape_the_tree_wrote_by_hand() {
        let (a, b, k) = (Term::var("a"), Term::var("b"), Term::var("k"));
        assert_eq!(
            lt(&a, &b, &k),
            Prop::Eq(Term::add(Term::succ(a.clone()), k.clone()), b.clone()),
            "`S a <= b` at the witness `k` is the equation `S a + k = b`"
        );
    }

}
