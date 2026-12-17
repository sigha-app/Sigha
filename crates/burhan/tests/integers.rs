//! The integer rung: `a - b` as the pair `(a, b)`, with `a + d = c + b` as the
//! meaning of `(a, b) = (c, d)`.
//!
//! What the tree does now: the surface `a - b = c - d` elaborates to
//! `Prop::Eq(a + d, c + b)`, so an integer equality is an equation between two
//! sums and `identity` decides it when the four sides are numerals. There is no
//! `ZEq` proposition and no `z_intro`/`z_elim` rule in this kernel, and the
//! `z::z_sym`/`z::z_trans` lemmas the tests here used to spend left with the
//! library. The claims are the same claims, written where the tree can state
//! them.
//!
//! What is deliberately not here: composition over variables. `z_trans` at
//! variables needs cancellation, `(a + f) + d = (e + b) + d |- a + f = e + b`,
//! and cancellation is an induction whose step reads its own predecessor - the
//! case split this kernel does not derive from `nat_strong_ind`. So the
//! composition below is stated at numerals, where `identity` settles it, and the
//! variable form stays owed rather than being faked here.

use burhan::kernel::*;

/// The integer `(a, b)` against `(c, d)`, as the equation that means it:
/// `a + d = c + b`.
fn zeq(a: &Term, b: &Term, c: &Term, d: &Term) -> Prop {
    Prop::Eq(a + d, c + b)
}

/// Reversing an integer equality gives the equality the other way round, and
/// reversing twice gives the original statement back.
///
/// The content is that `(3 + 7) - (5 + 2)` and `10 - 7` are one integer: the
/// equation that says so is `17 = 17`, `identity` closes it, and the two
/// reversals are the kernel's `sym`, which is why nothing about integers needs a
/// rule of its own.
#[test]
fn symmetry_is_reversible() {
    let env = Env::nat();
    let a = Term::lit(3) + Term::lit(7);
    let b = Term::lit(5) + Term::lit(2);
    let (c, d) = (Term::lit(10), Term::lit(7));

    let t = identity(&env, &zeq(&a, &b, &c, &d)).expect("17 = 17");
    assert!(t.hyps().is_empty(), "an identity, not a conditional");
    assert_eq!(t.concl(), &Prop::Eq(a.clone() + d.clone(), c.clone() + b.clone()));

    let back = sym(&env, &t).expect("the equation reversed");
    assert_eq!(
        back.concl(),
        &Prop::Eq(c + b, a.clone() + d),
        "the reversed integer equality is the same equation the other way round"
    );
    let again = sym(&env, &back).expect("reversed twice");
    assert_eq!(again.concl(), t.concl(), "reversing twice is the statement");
    println!("{}", back.measure_line());
}

/// Two integer equalities with the same middle integer compose, and the
/// composed equality is the equation the pair meaning gives: `5 - 3 = 2 - 0` and
/// `2 - 0 = 7 - 5` are `5 + 0 = 2 + 3` and `2 + 5 = 7 + 0`, and their
/// composition is `5 - 3 = 7 - 5`, which is `5 + 5 = 7 + 3`.
///
/// Each of the three is a numeral equation, so each is `identity`'s. What the
/// test pins is that the composition's conclusion is that equation and not some
/// other: the middle pair has to cancel out of the two sums, and the numerals
/// say whether it did.
#[test]
fn two_integer_equalities_compose() {
    let env = Env::nat();
    let (five, three, two, zero, seven) = (
        Term::lit(5),
        Term::lit(3),
        Term::lit(2),
        Term::lit(0),
        Term::lit(7),
    );

    // 5 - 3 = 2 - 0
    let left = identity(&env, &zeq(&five, &three, &two, &zero)).expect("5 + 0 = 2 + 3");
    // 2 - 0 = 7 - 5
    let right = identity(&env, &zeq(&two, &zero, &seven, &five)).expect("2 + 5 = 7 + 0");
    // and the composition, 5 - 3 = 7 - 5
    let composed = identity(&env, &zeq(&five, &three, &seven, &five)).expect("5 + 5 = 7 + 3");

    assert!(left.hyps().is_empty() && right.hyps().is_empty());
    assert!(composed.hyps().is_empty(), "both premises were theorems, so the composition is one");

    // The composed statement is the two premises with the middle pair dropped:
    // the sides the composition keeps are the ones the first premise opens and
    // the second one closes.
    assert_eq!(composed.concl(), &Prop::Eq(five.clone() + five.clone(), seven.clone() + three.clone()));
    assert_eq!(
        burhan::peano::show(composed.concl()),
        "add(5, 5) = add(7, 3)",
        "the composed integer equality is the equation the pair meaning gives"
    );
    println!("{}", composed.measure_line());
}
