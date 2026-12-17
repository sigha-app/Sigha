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
use crate::cells::{cell, test, theorem};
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
    state: "refuted",
    evidence: [test("crates/burhan/tests/refutations.rs::le_is_not_commutative")],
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
    evidence: [theorem("le_refl", "order.rs", 21, "a633e52830ff63c2"), theorem("zero_le", "order.rs", 27, "9d7fa65acecf5a9d")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "cancellation",
    state: "proved",
    evidence: [theorem("le_cancel_right", "order.rs", 204, "7e8f40f3e2d1343f"), test("crates/burhan/tests/proofs.rs::a_term_cancels_on_the_right_of_an_inequality")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "monotone",
    state: "proved",
    evidence: [theorem("le_trans", "order.rs", 139, "70fac73972266d89")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "total",
    state: "proved",
    evidence: [theorem("le_total", "total.rs", 207, "9e98d6732d4d19e2"), test("crates/burhan/tests/total.rs::every_two_naturals_are_comparable")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "distinct",
    state: "proved",
    evidence: [theorem("le_antisym", "order.rs", 474, "607b077e77485c12"), test("crates/burhan/src/order.rs::two_numbers_each_at_most_the_other_are_the_same")],
    risk: "-",
    shape: "-",
    note: "two numbers each at most the other are equal: `add_cancel_at` on `(k + j) + a = 0 + a` gives `k + j = 0`, and `peano::zero_sum_all` gives `k = 0`. That theorem is still `pending` in this matrix: the cell is proved and it leans on one theorem with no cell, named here rather than smoothed over",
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
    evidence: [theorem("le_congr_left", "order.rs", 124, "a36be31478f134fb"), theorem("le_congr_right", "order.rs", 107, "4f2425d2bff2241f")],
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

    /// Two numbers each at most the other are the same number, and the claim
    /// comes out closed: no hypothesis survives, so the two `Le`s are
    /// discharged.
    #[test]
    fn two_bounds_add() {
        let env = crate::data::Env::new();
        let [a, b, c, d, k, j] = ["a", "b", "c", "d", "k", "j"].map(Term::var);
        let one = assume(nat_env(), Prop::Le(a.clone(), b.clone(), k.clone())).unwrap();
        let two = assume(nat_env(), Prop::Le(c.clone(), d.clone(), j.clone())).unwrap();
        let t = le_add(&one, &two).unwrap();
        assert_eq!(t.concl(), &Prop::Le(a + c, b + d, k + j),);
        assert_eq!(t.hyps().len(), 2);
        let _ = env;
        println!("two bounds add kernel_steps={}", t.steps());
    }

    #[test]
    fn two_numbers_each_at_most_the_other_are_the_same() -> Result<(), Error> {
        let (a, b) = (Term::var("a"), Term::var("b"));
        let (k, j) = (Term::var("k"), Term::var("j"));
        let t = le_antisym_at(&a, &b, &k, &j)?;
        assert_eq!(t.hyps().len(), 0, "both inequalities are discharged");
        match t.concl() {
            Prop::Imp(_, inner) => match &**inner {
                Prop::Imp(_, body) => assert_eq!(**body, Prop::Eq(a.clone(), b.clone())),
                other => panic!("the second premise is not an implication: {other:?}"),
            },
            other => panic!("the claim is not an implication: {other:?}"),
        }
        println!("{}", t.measure_line());
        Ok(())
    }
}

#[cfg(test)]
mod script_probe {
    use super::*;

    /// `le_refl`, the floor: one `all_elim`, and `at!` is the whole script.
    #[test]
    fn le_refl_as_a_script() -> Result<(), Error> {
        let a = Term::var("a");
        let hand = super::le_refl(&a).expect("hand");
        let z = Term::lit(0);
        let script = le_intro(nat_env(), &a, &a, &z, &crate::at!(super::add_zero()?, &a).expect("at")).expect("le_intro");
        crate::tactics::report_probe("le_refl", &hand, &script);
        Ok(())
    }
}

#[cfg(test)]
mod lt_tests {
    use super::*;

    #[test]
    fn lt_irrefl_is_measured() {
        let t = lt_irrefl().expect("the law");
        println!("{}", t.measure_line());
    }

    #[test]
    fn lt_trans_is_measured() {
        let t = lt_trans().expect("the law");
        println!("{}", t.measure_line());
    }

    #[test]
    fn lt_of_le_of_ne_is_measured() {
        let t = lt_of_le_of_ne().expect("the law");
        println!("{}", t.measure_line());
    }

    #[test]
    fn the_three_laws_as_they_print() {
        for (name, t) in [
            ("lt_irrefl", lt_irrefl().expect("the law")),
            ("lt_trans", lt_trans().expect("the law")),
            ("lt_of_le_of_ne", lt_of_le_of_ne().expect("the law")),
        ] {
            println!("{name} :: {}", show(t.concl()));
        }
    }

    #[test]
    fn lt_is_the_shape_the_tree_wrote_by_hand() {
        let (a, b, k) = (Term::var("a"), Term::var("b"), Term::var("k"));
        assert_eq!(
            lt(&a, &b, &k),
            Prop::Le(Term::Succ(Box::new(a.clone())), b.clone(), k.clone()),
            "the same proposition `eisenstein::three_lt_four` writes at eisenstein.rs:653"
        );
    }

    #[test]
    fn nothing_is_below_itself() -> Result<(), Error> {
        let (three, zero) = (Term::lit(3), Term::lit(0));
        let hyp = assume(nat_env(), lt(&three, &three, &zero))?;
        let t = imp_elim(nat_env(), &at!(lt_irrefl()?, &three, &zero)?, &hyp)?;
        assert_eq!(t.concl(), &Prop::False);
        println!("lt_irrefl at 3: steps={}", t.steps());
        Ok(())
    }

    #[test]
    fn at_most_and_not_equal_is_smaller() -> Result<(), Error> {
        let (two, five, three) = (Term::lit(2), Term::lit(5), Term::lit(3));
        let le = assume(nat_env(), Prop::Le(two.clone(), five.clone(), three.clone()))?;
        let ne = assume(nat_env(), Prop::Imp(
            Box::new(Prop::Eq(two.clone(), five.clone())),
            Box::new(Prop::False),
        ))?;
        let law = at!(lt_of_le_of_ne()?, &two, &five, &three)?;
        let t = imp_elim(nat_env(), &imp_elim(nat_env(), &law, &le)?, &ne)?;
        assert_eq!(
            t.concl(),
            &Prop::Exists("m".to_string(), Box::new(lt(&two, &five, &Term::var("m")))),
            "2 <= 5 and 2 != 5 leaves a witness for 2 < 5"
        );
        println!("lt_of_le_of_ne at 2 <= 5: steps={} :: {}", t.steps(), show(t.concl()));
        Ok(())
    }

    #[test]
    fn a_chain_of_two_small_steps() -> Result<(), Error> {
        let (one, two, three) = (Term::lit(1), Term::lit(2), Term::lit(3));
        let z = Term::lit(0);
        let h1 = assume(nat_env(), lt(&one, &two, &z))?;
        let h2 = assume(nat_env(), lt(&two, &three, &z))?;
        let law = at!(lt_trans()?, &one, &two, &three, &z, &z)?;
        let t = imp_elim(nat_env(), &imp_elim(nat_env(), &law, &h1)?, &h2)?;
        let witness = Term::Succ(Box::new(z.clone())) + z.clone();
        assert_eq!(t.concl(), &lt(&one, &three, &witness));
        println!("lt_trans 1 < 2 < 3: steps={}", t.steps());
        Ok(())
    }
}
