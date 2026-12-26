//! The judge: burhan's decision, inside the model.
//!
//! The model answers by counting - a window it has seen, the symbol that followed it most
//! often - and a count always names something, so nothing in the model can be wrong. burhan
//! answers by computing: a statement in, the steps of its proof out, or the goal that stayed
//! open. This module is the join, and it carries the four laws the prover was built on into
//! the crate the model lives in.
//!
//! - **the identity decides first.** `kernel::identity` reduces both sides of an equation to
//!   one polynomial and closes when they are the same one, so `17 * 23 = 391` is one kernel
//!   step and `a + b = b + a` is three: no search, no distribution over answers. Measured on
//!   the library, `intros` and `identity` alone close 239 of its 762 entries at a mean of
//!   7.44 steps, which is what makes the decision cheap enough to ask once per candidate.
//! - **the fewest variables wins.** A proof is measured by the binders it introduced and then
//!   by its steps ([`Cost`]), and [`choose`] takes the cheapest proof among the candidates
//!   rather than the first one that closed. It is the library's own counter and not a second
//!   one, read off the theorem the kernel built.
//! - **no model.** Nothing here is learned, stored or seeded: the environment is built per
//!   call, and one statement judged twice gives one verdict.
//! - **computation, not guessing.** A statement the kernel does not close is [`Verdict::Unsolved`],
//!   which is not `false`. The only way this module says no is [`Verdict::Refuted`], and it
//!   says it only for an equation whose two sides are closed numerals that differ, which is
//!   the case where the canonical form is the answer and nothing is left to prove.
//!
//! What it is not: a prover for the model's own objects. The kernel's surface is the naturals
//! with `add`, `mul`, `pow` and `<=` defined over them, so a statement about the cell's ring or
//! the window's state cannot be written here yet, and this module does not pretend otherwise:
//! such a statement comes back [`Verdict::Unreadable`]. What can be written is arithmetic, and
//! arithmetic is where a counter is most confidently wrong - `examples/judge.rs` asks the
//! reference ladder for sums and hands every answer to this module.

use sigha_base::decide::DecideEq;

/// What a proof cost: the variables it introduced, then its steps.
///
/// The order of the fields is the order of the comparison. The owner's rule for the library is
/// that the fewest variables wins and speed comes after it, so a proof that introduces one
/// binder is worse than one that introduces none however few steps it takes, and `Ord` here
/// says exactly that: `variables` first, `steps` second.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Cost {
    /// The binders the proof made: `aux_vars` and `witness_vars` added.
    pub variables: u32,
    /// Kernel rule applications.
    pub steps: u32,
}

/// A statement the kernel closed, with the steps that closed it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The statement as the kernel holds it, binders closed over it.
    pub statement: String,
    /// Kernel rule applications.
    pub steps: u32,
    /// Binders the proof introduced at a variable nobody chose.
    pub aux_vars: u32,
    /// Variables the proof introduced by choosing a value.
    pub witness_vars: u32,
}

impl Proof {
    /// The library's counter for this proof.
    pub fn cost(&self) -> Cost {
        Cost { variables: self.aux_vars + self.witness_vars, steps: self.steps }
    }
}

/// What one statement came to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The kernel closed it, and this is what the proof cost.
    Proved(Proof),
    /// An equation between two closed numerals that are not one number: it is false, and the
    /// canonical form is the whole proof of that.
    Refuted,
    /// The kernel did not close it. **Not** a refutation: a search that stopped says nothing
    /// about whether the statement is true.
    Unsolved,
    /// The statement could not be read at all, with the reader's own message.
    Unreadable(String),
}

impl Verdict {
    /// Whether the kernel closed the statement.
    pub fn proved(&self) -> bool {
        matches!(self, Verdict::Proved(_))
    }

    /// What the proof cost, when there is one.
    pub fn cost(&self) -> Option<Cost> {
        match self {
            Verdict::Proved(proof) => Some(proof.cost()),
            _ => None,
        }
    }
}

/// Decide one statement: the model's question, answered by the prover.
///
/// The calculator is burhan's own (`calc::answer`): the scripts it writes first are `intros`
/// and `identity`, which is the law above, and the tactic list is tried after them for a
/// statement the identity alone does not close. `Err` from the calculator is a statement that
/// could not be read, and it comes back as [`Verdict::Unreadable`] rather than as an answer.
pub fn judge(statement: &str) -> Verdict {
    match burhan::calc::answer(statement) {
        Err(why) => Verdict::Unreadable(why),
        Ok(burhan::calc::Answer::Proved(proved)) => Verdict::Proved(read(&proved)),
        Ok(burhan::calc::Answer::Unclosed(_)) => match refutation(statement) {
            Some(_) => Verdict::Refuted,
            None => Verdict::Unsolved,
        },
    }
}

/// The cheapest proof among the candidates, and which candidate it was.
///
/// A candidate list is what a model produces: several answers to one question, ordered by
/// whatever the model counts. The one taken here is the one the kernel proved at the lowest
/// [`Cost`], and `None` when nothing closed - which is the honest answer for a list the
/// prover could not decide, and not the first candidate on the list.
pub fn choose(candidates: &[&str]) -> Option<(usize, Proof)> {
    let mut best: Option<(usize, Proof)> = None;
    for (index, statement) in candidates.iter().enumerate() {
        let Verdict::Proved(proof) = judge(statement) else { continue };
        let cheaper = match &best {
            None => true,
            Some((_, current)) => proof.cost() < current.cost(),
        };
        if cheaper {
            best = Some((index, proof));
        }
    }
    best
}

/// The decision as the tree's own hook: a statement in, steps or nothing out.
///
/// `sigha_base::decide::DecideEq` is the surface a cell row asks a kernel through, and it is
/// implemented here so a table that wants a decision can be handed one without learning about
/// burhan. The trait's own contract holds: `None` is "this decider did not close it" and never
/// "false", so a `Refuted` statement and an `Unsolved` one are the same answer through this
/// door. A caller that needs the difference asks [`judge`].
pub struct Judge;

impl DecideEq for Judge {
    fn closes(&self, goal: &str) -> Option<u32> {
        match judge(goal) {
            Verdict::Proved(proof) => Some(proof.steps),
            _ => None,
        }
    }
}

/// The proof, with its cost read off the theorem the calculator says closed the statement.
fn read(proved: &burhan::calc::Proved) -> Proof {
    let mut proof = Proof {
        statement: burhan::show::show(&proved.statement),
        steps: proved.report.steps as u32,
        aux_vars: 0,
        witness_vars: 0,
    };
    // The calculator hands back the script that closed the statement and the report of the
    // replay it did itself. The report carries the steps and not the binders, so the script is
    // replayed once more to read them: one to four steps, at microseconds, and the number then
    // comes from the theorem instead of being assumed to be zero.
    if let Ok(thm) = burhan::kernel::run_script(&burhan::kernel::Env::nat(), &proved.artifact) {
        proof.steps = thm.steps() as u32;
        proof.aux_vars = thm.aux_vars() as u32;
        proof.witness_vars = thm.witness_vars() as u32;
    }
    proof
}

/// The two numerals a false equation's sides reduce to, when both sides are closed numerals.
///
/// This is the whole of what the module will call false, and the limits are the point. A
/// statement with a binder is left alone, because `forall n. n * n = n + n` is not a numeral
/// question and the kernel's failure to close it is not a counterexample. A comparison or a
/// negated proposition is left alone, because `=` is the only connective whose two sides this
/// reduces. What is left is a closed equation, and there the canonical form decides: two
/// distinct numerals are not one number, and that is not a search that gave up.
fn refutation(statement: &str) -> Option<(u128, u128)> {
    if statement.contains("forall") || statement.contains("exists") {
        return None;
    }
    if statement.contains('<') || statement.contains('>') || statement.contains('!') {
        return None;
    }
    let (left, right) = statement.split_once('=')?;
    if right.contains('=') {
        return None;
    }
    let left = numeral(left)?;
    let right = numeral(right)?;
    (left != right).then_some((left, right))
}

/// A term's canonical form, when that form is one numeral.
fn numeral(text: &str) -> Option<u128> {
    let form = burhan::simplify::canonical(text.trim()).ok()?.form;
    if form.is_empty() || !form.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    form.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The identity is the whole proof of a closed equation, and the cost says so: one kernel
    /// step and no binder introduced.
    #[test]
    fn the_identity_closes_a_closed_equation_in_one_step() {
        let Verdict::Proved(proof) = judge("17 * 23 = 391") else {
            panic!("a product of two numerals is decided by the identity");
        };
        assert_eq!(proof.cost(), Cost { variables: 0, steps: 1 });
        assert_eq!(proof.statement, "mul(17, 23) = 391");
    }

    /// A law with two names costs the two binders `intros` makes, and that is the number the
    /// library's entries carry for the same statement (`01_comm_add`: steps 3, aux 2).
    #[test]
    fn a_law_over_two_names_costs_its_two_binders() {
        let Verdict::Proved(proof) = judge("a + b = b + a") else {
            panic!("commutativity is one polynomial");
        };
        assert_eq!(proof.cost(), Cost { variables: 2, steps: 3 });
        assert_eq!(proof.aux_vars, 2);
    }

    /// The one way this module says no: two closed numerals that are not one number. The
    /// statement is false, and it is false by computation and not by a search that stopped.
    #[test]
    fn a_false_equation_is_refuted_and_not_merely_unproved() {
        assert_eq!(judge("2 + 2 = 5"), Verdict::Refuted);
        assert_eq!(judge("25 + 25 = 49"), Verdict::Refuted);
    }

    /// A statement over names that the kernel does not close is unsolved, and it is not called
    /// false: there is no numeral to compare, and a counterexample is not something a failed
    /// search produces.
    #[test]
    fn a_statement_the_kernel_does_not_close_is_unsolved() {
        assert_eq!(judge("forall n. n * n = n + n"), Verdict::Unsolved);
    }

    /// A text that is not a statement is not an answer about anything, and the reader's own
    /// message comes back with it.
    #[test]
    fn a_text_that_is_not_a_statement_says_so() {
        assert!(matches!(judge("hello world"), Verdict::Unreadable(_)));
    }

    /// No seed, no state, no second answer: the same statement judged twice is one verdict,
    /// and the proof it carries is the same proof.
    #[test]
    fn one_statement_judged_twice_gives_one_verdict() {
        for statement in ["a + b = b + a", "2 + 2 = 4", "2 + 2 = 5", "forall n. n * n = n + n"] {
            assert_eq!(judge(statement), judge(statement), "{statement}");
        }
    }

    /// Between two true candidates the cheaper proof is taken, and the cheaper one is the one
    /// with fewer variables even when the list puts it second.
    #[test]
    fn choose_takes_the_cheapest_proof_and_not_the_first() {
        let (index, proof) = choose(&["forall x. x + 2 = 2 + x", "2 + 2 = 4"]).expect("both close");
        assert_eq!(index, 1, "the closed equation introduces no binder and is taken");
        assert_eq!(proof.cost(), Cost { variables: 0, steps: 1 });
    }

    /// A candidate the kernel refutes is not a candidate, and a list where nothing closes is
    /// `None` rather than the first line of the list.
    #[test]
    fn choose_skips_a_refuted_candidate_and_says_none_when_nothing_closes() {
        assert_eq!(choose(&["2 + 2 = 5", "2 + 2 = 4"]).map(|(index, _)| index), Some(1));
        assert_eq!(choose(&["2 + 2 = 5", "3 + 3 = 7"]), None);
    }

    /// The same decision through the trait the tree's tables ask through: steps for a statement
    /// that closed, and nothing for one that did not, with `Refuted` and `Unsolved` the same
    /// answer there because the trait's contract says `None` is not `false`.
    #[test]
    fn the_judge_answers_the_decider_trait() {
        assert_eq!(Judge.closes("a + b = b + a"), Some(3));
        assert_eq!(Judge.closes("2 + 2 = 5"), None);
        assert_eq!(Judge.closes("forall n. n * n = n + n"), None);
    }
}
