//! `identity` as a decision, for a caller that does not own the kernel.
//!
//! `identity` is the kernel's two-sided meet: it normalises both sides of an equation
//! and closes when they are one polynomial. Measured over the library's 762 entries,
//! `intros` and `identity` alone close 239 of them, at a mean of 7.44 kernel steps -
//! so a statement that is one polynomial is decided in a handful of steps and needs no
//! search at all. That is what this module hands to a caller through
//! `sigha_base::decide::DecideEq`: a statement in, steps or nothing out.
//!
//! It is the same call the interpreter makes, and the same surface: the statement is
//! written the way a script writes its `goal:` line, and the decider builds the two
//! steps `intros` and `identity` and runs them. A statement with no binder is tried
//! with `identity` alone, because `intros` on a closed statement is a refusal and not
//! a decision.

use crate::kernel::{self, Env};
use sigha_base::decide::DecideEq;

/// The statement, with `intros` and `identity` after it.
///
/// The text is built here and not by the caller: a caller that assembled its own
/// script would be writing the surface, and the surface is this crate's.
fn script_for(goal: &str) -> String {
    format!("script 1\ngoal: {goal}\nsteps:\n  intros\n  identity\n")
}

/// The same, without `intros`, for a statement that has no binder to open.
fn script_without_intros(goal: &str) -> String {
    format!("script 1\ngoal: {goal}\nsteps:\n  identity\n")
}

/// The kernel's `identity`, as a decider.
///
/// It holds nothing: the environment is built per call, which is what the binary does
/// too, and an environment carried across calls would be a cache nobody measured.
pub struct Identity;

impl DecideEq for Identity {
    fn closes(&self, goal: &str) -> Option<u32> {
        let env = Env::nat();
        if let Ok(thm) = kernel::run_script(&env, &script_for(goal)) {
            return Some(thm.steps() as u32);
        }
        // A statement with no binder refuses `intros`, and that refusal is not a
        // failure to decide: the same statement is tried at `identity` alone.
        if let Ok(thm) = kernel::run_script(&env, &script_without_intros(goal)) {
            return Some(thm.steps() as u32);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A statement that is one polynomial closes, and the number is the kernel's own.
    #[test]
    fn an_identity_closes_and_carries_its_steps() {
        let steps = Identity.closes("forall a. a + 0 = a").expect("a + 0 = a is an identity");
        assert!(steps > 0, "a closed statement has steps: {steps}");
    }

    /// A statement that is not an identity is not decided here, and `None` is not a
    /// refutation: the same decider refuses a true statement it has no rule for.
    #[test]
    fn a_statement_that_is_not_one_polynomial_is_not_decided() {
        assert_eq!(Identity.closes("forall a. a + 1 = a"), None);
    }

    /// The hook is what a table holds: asked through a reference, the answer is the
    /// same.
    #[test]
    fn the_decider_answers_through_the_trait_object() {
        let d: &dyn DecideEq = &Identity;
        assert!(d.closes("forall a. forall b. a + b = b + a").is_some());
    }
}
