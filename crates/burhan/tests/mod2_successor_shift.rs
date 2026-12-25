//! One successor on a sum, and the reduction that does not answer.
//!
//! The equation is true: both sides are `a + b + 1` under two, and moving `a`
//! through `mod2` does not change the parity of the sum. It is the shape the
//! library already reads one level up - `mod2(S(S(j)))` reduces to `mod2(j)`,
//! which is what `mod2_of_succ` and `mod2_is_a_bit` stand on - and the script it
//! should take is `intros` and then `identity`, with no case split and no
//! induction, because the two sides are the same number.
//!
//! What happens instead, measured on `c00b23c` with rustc 1.100.1: `identity`
//! refuses at step 2 with `identity: the two sides are not one polynomial`, because
//! neither side reduces - `mod2(S(a + b))` is stuck (its argument is a successor of
//! a sum, and no clause of the table reads that shape) and `mod2(S(mod2(a)) + b)`
//! is stuck for the same reason. The same refusal comes back from `mod2(a + b) =
//! mod2(mod2(a) + b)`, from the same goal under a `mod2(a) = 0` hypothesis, and from
//! the automatic search (`attempt::attempt`), which stops without a proof.
//!
//! THE PATH DECIDES WHICH FAILURE IT IS, AND THE GOAL DOES NOT. This file runs the
//! goal through `run_script` in an integration-test binary and gets the refusal
//! above. The same script written as a `library.proofs` entry and run by
//! `library::every_entry_closes_at_the_numbers_it_states` dies instead: `thread '...'
//! has overflowed its stack`, `fatal runtime error: stack overflow`, SIGABRT, and the
//! suite with it. Both were measured on `c00b23c` - the abort by the corrector that
//! ran this patch, and again here when the entry was put in the library by hand. So
//! the same statement is a refusal on one path and a process abort on the other, and
//! neither run is the other's evidence.
//!
//! So the test below is the statement that should close and does not. It is
//! `#[ignore]`d because a failing test here would stop the crate's suite from
//! reporting; the day the reduction reads a successor of a sum, drop the
//! attribute and the three steps are the whole proof.
//!
//! Run it on its own to see the refusal:
//!
//! ```text
//! cargo test -p burhan --test mod2_successor_shift -- --ignored
//! ```

use burhan::kernel::{run_script, Env};

/// `mod2(S(a + b)) = mod2(S(mod2(a)) + b)` at every `a` and `b`, by `intros` and
/// `identity`. Ignored: `identity` refuses, because neither side reduces.
#[test]
#[ignore = "identity refuses: mod2(S(a + b)) is stuck, so the two sides are not one polynomial"]
fn a_successor_on_a_sum_drops_through_mod2() {
    let env = Env::nat();
    let text = "script 1\ngoal: forall a. forall b. mod2(S(a + b)) = mod2(S(mod2(a)) + b)\nsteps:\n  intros\n  identity\n";
    let thm = run_script(&env, text).expect("the two sides are the same number under two");
    assert_eq!(thm.steps(), 3, "two binders and one identity, nothing else");
}
