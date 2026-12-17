//! Associativity of multiplication: `(a * b) * c = a * (b * c)`.
//!
//! The fourth law of the semiring, and the one nothing in the tree needed until
//! three factors showed up. It is a definitional consequence now: `mul` is a table
//! of clauses in the environment and `identity` reads a product symbolically, so
//! the two sides are one polynomial and no rule had to be added for it.
//!
//! This test used to call `peano::mul_assoc`, a theorem that left with the library
//! at `333e7b89`, and to spell its terms with `Expr`, which left with the prover.
//! The statement is the same statement; what changed is that the kernel can decide
//! it directly.

use burhan::kernel::*;

/// The statement, with all three factors bound and nothing assumed.
#[test]
fn the_theorem_is_what_it_says() {
    let env = Env::nat();
    let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
    let lhs = Term::mul(Term::mul(a.clone(), b.clone()), c.clone());
    let rhs = Term::mul(a.clone(), Term::mul(b.clone(), c.clone()));
    let at_the_variables = identity(&env, &Prop::Eq(lhs, rhs))
        .expect("`identity` reads both sides as one polynomial in `a`, `b` and `c`");
    let under_c = all_intro(&env, "c", &at_the_variables).expect("`c` is not in a hypothesis");
    let under_b = all_intro(&env, "b", &under_c).expect("`b` is not in a hypothesis");
    let t = all_intro(&env, "a", &under_b).expect("`a` is not in a hypothesis");
    let want = Prop::All(
        "a".into(),
        Box::new(Prop::All(
            "b".into(),
            Box::new(Prop::All(
                "c".into(),
                Box::new(Prop::Eq(
                    Term::mul(Term::mul(a, b), c),
                    Term::mul(Term::var("a"), Term::mul(Term::var("b"), Term::var("c"))),
                )),
            )),
        )),
    );
    assert_eq!(t.concl(), &want);
    assert!(t.hyps().is_empty(), "no hypotheses: nothing was assumed");
    assert_eq!(t.steps(), 4, "one `identity` and three `all_intro`");
    println!("{}", t.measure_line());
}
