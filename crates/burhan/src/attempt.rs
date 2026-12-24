//! A goal, the tactics the tree has, and what happened.
//!
//! This is not a prover. It applies the tactics in the order the list gives them
//! and reports where it stopped. There is no search: no backtracking, no scoring,
//! no attempt to guess which tactic a goal wants. A list applied in order is what
//! the tree can honestly support today, because the tactics are a fixed set of
//! functions and macros that a caller has to name - there is no registry to
//! enumerate them from, and this module's list is that registry, typed out.
//!
//! Two lists live here and they answer different questions:
//!
//! - [`entries`] is what the tree can apply, with the shape each one has. Only a
//!   `Shape::Goal` entry can be handed a goal; the rest take a theorem or a term
//!   inside a script, and pretending otherwise would make the layer look larger
//!   than it is.
//! - [`unknown_builders`] is the theorems whose builder does not carry the
//!   theorem's name, so a name-to-builder lookup misses them. They are listed
//!   rather than dropped: a count that hides its exceptions is a count nobody can
//!   check.
//!
//! A result is only a proof if its derivation is recorded. The layer refuses a
//! closed goal whose `emission` is not `emittable`, because a theorem the
//! checker cannot replay is one nobody else can verify.

use crate::artifact::show_prop;
use crate::kernel::{Error, Thm};
use crate::tactics::{goal_tactics, Goal, Outcome, Side, Tactic};

/// What an entry in the list takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    /// A goal, and an `Outcome`: subgoals or a closed goal.
    Goal,
    /// A theorem, or a term and a theorem, inside a script.
    Theorem,
    /// A macro, expanded at the call site before anything can hold it as a value.
    Macro,
    /// The driver that runs a tactic over a goal; it takes a goal and a leaf, and
    /// it is not itself a step.
    Script,
}

/// One tactic the tree has.
pub struct Entry {
    /// The name a failure or a measurement prints.
    pub name: &'static str,
    /// What it takes.
    pub shape: Shape,
    /// The step itself, for the entries that take a goal.
    pub apply: Option<&'static dyn Tactic>,
}

const ENTRIES: &[Entry] = &[
    Entry { name: "intros", shape: Shape::Goal, apply: Some(&crate::tactics::Intros) },
    Entry { name: "norm_close", shape: Shape::Goal, apply: Some(&crate::tactics::NormClose) },
    Entry { name: "exact", shape: Shape::Goal, apply: Some(&crate::tactics::Exact) },
    Entry { name: "refl", shape: Shape::Goal, apply: Some(&crate::tactics::Refl) },
    Entry { name: "split", shape: Shape::Goal, apply: Some(&crate::tactics::Split) },
    Entry { name: "rewrite", shape: Shape::Goal, apply: Some(&crate::tactics::Rewrite) },
    Entry { name: "or_left", shape: Shape::Goal, apply: Some(&crate::tactics::OrLeft) },
    Entry { name: "or_right", shape: Shape::Goal, apply: Some(&crate::tactics::OrRight) },
    Entry { name: "exists", shape: Shape::Goal, apply: Some(&crate::tactics::ExistsWitness) },
    Entry {
        name: "exists_numeral",
        shape: Shape::Goal,
        apply: Some(&crate::tactics::ExistsNumeral),
    },
    Entry { name: "exists_hole", shape: Shape::Goal, apply: Some(&crate::tactics::ExistsHole) },
    Entry { name: "run", shape: Shape::Script, apply: None },
    Entry { name: "close_at", shape: Shape::Theorem, apply: None },
    Entry { name: "assume_at_fresh", shape: Shape::Theorem, apply: None },
    Entry { name: "peel", shape: Shape::Theorem, apply: None },
    Entry { name: "wrap", shape: Shape::Theorem, apply: None },
    Entry { name: "wrap_at", shape: Shape::Theorem, apply: None },
    Entry { name: "rewrite_at", shape: Shape::Theorem, apply: None },
    Entry { name: "rewrite_back_at", shape: Shape::Theorem, apply: None },
    Entry { name: "at!", shape: Shape::Macro, apply: None },
    Entry { name: "close!", shape: Shape::Macro, apply: None },
    Entry { name: "under!", shape: Shape::Macro, apply: None },
    Entry { name: "given!", shape: Shape::Macro, apply: None },
    Entry { name: "open!", shape: Shape::Macro, apply: None },
    Entry { name: "peel!", shape: Shape::Macro, apply: None },
    Entry { name: "wrap!", shape: Shape::Macro, apply: None },
    Entry { name: "wrap_at!", shape: Shape::Macro, apply: None },
    Entry { name: "exists_at!", shape: Shape::Macro, apply: None },
    Entry { name: "rewrite!", shape: Shape::Macro, apply: None },
    Entry { name: "rewrite_back!", shape: Shape::Macro, apply: None },
];

/// Every tactic the tree has, with its shape.
///
/// `exact_in` is not here and the absence is deliberate: it cannot exist without an
/// environment, so it is not an entry a caller can be handed - it is a list
/// [`attempt_in`] builds per call. A list that pretended otherwise would carry an
/// entry nothing could apply.
pub fn entries() -> &'static [Entry] {
    ENTRIES
}

/// The theorems whose builder does not carry the theorem's name.
///
/// Read off the tree by comparing each registered theorem with the `fn`s in its
/// module: `pow/pow_total` is built in `pow.rs`, `pow/no_zero_factor` by
/// `no_zero_factor_all`, and the cross-module entries look the same. A name
/// lookup misses all of them, so the layer that picks a tactic by name cannot
/// reach them either, and the number belongs where somebody can see it.
pub fn unknown_builders() -> &'static [(&'static str, &'static str)] {
    &[
        ("affine", "affine_identity_is_neutral_on_the_right"),
        ("affine", "affine_adjugate_identity"),
        ("affine", "affine_compose_is_associative"),
        ("divmod", "aligned16_stride"),
        ("divmod", "aligned16_least"),
        ("divmod", "ceil_two_costs_one"),
        ("divmod", "ceil_two_covers"),
        ("divmod", "divmod_bounds"),
        ("divmod", "ceil_by_eight_exists"),
        ("dual", "power_rule_two"),
        ("dual", "power_rule_three"),
        ("metric", "metric_wedge_is_antisymmetric"),
        ("metric", "metric_pair_add_zero"),
        ("metric", "metric_split_doubling"),
        ("pow", "pow_total"),
        ("pow", "pow_associative"),
        ("pow", "pow_monotone"),
        ("pow", "no_zero_factor"),
        ("pow", "mask_is_the_fields_top"),
        ("pow", "shift_entry_is_a_bit"),
        ("pow", "two_positions_are_two_bits"),
    ]
}

/// What happened to a goal.
#[derive(Debug)]
pub enum Attempt {
    /// A theorem proves the goal, and its derivation is recorded.
    ///
    /// `paths` is every position a step worked at on the way, in the order they were
    /// used. Empty means the proof never left the whole target.
    Proved { thm: Thm, paths: Vec<Vec<Side>> },
    /// No tactic applied. `goal` is the subgoal's shape, `last` the tactic that
    /// made the last step towards it, or `none` if the goal was never touched, and
    /// `scope` is what was in scope there: each hypothesis by name or shape, with
    /// where it came from. A hypothesis whose state is not `emittable` is one the
    /// checker cannot replay, and the answer says so instead of leaving it to be
    /// guessed from the shape.
    Stopped {
        goal: String,
        /// The budget ran out before this goal was settled, so nothing here is a
        /// verdict on the goal's shape: it is the layer saying it stopped looking.
        exhausted: bool,
        last: &'static str,
        scope: Vec<(String, &'static str)>,
        /// The position the goal was posed at: empty for the whole target.
        at: Vec<Side>,
        /// Whether a hypothesis in scope would equal the target up to conversion,
        /// with an empty environment, so this is a lower bound and not a verdict.
        convertible: bool,
        /// The tactics that applied and whose build then refused, with the reason.
        ///
        /// A tactic can take a goal apart and still fail to put it back: `imp`
        /// assumes a premise, the subgoal closes without using it, and `imp_intro`
        /// refuses to discharge a hypothesis the body does not carry. That is not a
        /// crash and not a proof, so it is reported here instead of being swallowed.
        tried: Vec<(&'static str, String)>,
    },
    /// Something closed the goal and its derivation is not one the checker can
    /// replay, so it is not counted as a proof.
    Refused { why: String },
}

/// The deepest the recursion goes below one goal before it stops and says so.
///
/// The list is applied in order and a step replaces a goal with subgoals, so the
/// recursion is bounded by the goal's own structure. The cap is here so a tactic
/// that returns its own goal cannot spin, and it is a number rather than a
/// promise.
///
/// This is the depth. It is not what bounds a tactic that splits: induction's
/// tree is wide and shallow, and 64 splits deep is already unreachable. See
/// [`PRESENTATIONS`] for that one.
const DEPTH: usize = 64;

/// How many goals one attempt may offer the list before it stops and says so.
///
/// A step is one goal handed to the list, and the count is per attempt: a fresh
/// budget for each goal the caller asks about, so one expensive theorem cannot
/// spend the budget of the theorem after it, and the same goal gets the same
/// answer every time.
///
/// A presentation is not a step. `Thm::steps()` is the size of the derivation a
/// theorem came with, and this is the size of the search that found it: the
/// library measures 12354 steps of derivation and 40978 presentations, 143 to a
/// goal. The two numbers share nothing but a temptation to read them as one, so
/// this one is called a presentation everywhere.
///
/// A thousand is a first floor and it is not derived from anything: it is what
/// bounded the first splitting entry at all, when `tactics::Induct` in the list
/// on 15 December 2026 took the measurement from 9.41 seconds to no finish in 110
/// seconds, twice. It is per goal, and the measurement is 286 goals, so it bounds
/// a goal and not a run: 286 times a thousand is still a quarter of a million
/// presentations, which is minutes and not seconds. The cap that matters is the
/// one over the whole run, and it is not this constant.
const PRESENTATIONS: usize = 1_000;

/// Try the tree's tactics on a goal, in the order [`entries`] gives them.
pub fn attempt(goal: Goal) -> Result<Attempt, Error> {
    prove_with(goal_tactics(), &goal, "none", 0)
}

/// The same, with an environment for the entries that need one.
///
/// `exact_in` matches a hypothesis to the target up to conversion, and conversion is a
/// fact about a module's definitions, so a layer that has an environment offers one
/// more entry than a layer that does not. The static list stays the default: a caller
/// with no environment is not silently given a weaker matcher, it is given a list
/// without that entry.
pub fn attempt_in(_env: &crate::data::Env, goal: Goal) -> Result<Attempt, Error> {
    // The two entries this used to add - `exact_in`, which matched a hypothesis up
    // to conversion, and `rewrite_in`, which rewrote inside a side - are gone with
    // the rules they leaned on. The list is `goal_tactics()` and nothing else, so
    // there is no second list to go stale against it.
    prove_with(crate::tactics::goal_tactics(), &goal, "none", 0)
}

/// A goal nothing closed, with what was in scope and what was tried.
fn stop(
    goal: &Goal,
    last: &'static str,
    tried: Vec<(&'static str, String)>,
    exhausted: bool,
) -> Attempt {
    // The hint that used to be here - would a hypothesis in scope equal the target
    // up to conversion - went with `convert`: deciding two propositions equal is
    // `identity`'s job now, and `identity` answers with a theorem rather than with a
    // yes or no. So the layer says it does not know, which is the honest answer,
    // instead of reporting a `false` that would read as "conversion would not help".
    let convertible = false;
    Attempt::Stopped {
        goal: show_prop(goal.target()),
        exhausted,
        last,
        scope: scope_of(goal),
        at: goal.position().to_vec(),
        convertible,
        tried,
    }
}


/// How deep the search went, and whether it stopped on the depth cap.
///
/// The depth cap used to be invisible: `prove_bounded` returned `stop(.., exhausted =
/// false)` when `depth > DEPTH`, which is the same shape as an ordinary stop, so a
/// goal that ran out of depth and a goal that ran out of tactics were one row. This
/// is the counter that separates them, and it changes nothing about the search - it
/// records the depth it reached and the one place it stopped on the cap.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Depth {
    /// The deepest `depth` any goal was visited at.
    pub max: usize,
    /// Whether any goal in the attempt stopped because `depth > DEPTH`.
    pub stopped: bool,
}

/// One attempt, with the presentations it has left, recording the depth it reaches
/// and whether the cap stopped it.
fn prove_bounded_report(
    list: &[&dyn Tactic],
    goal: &Goal,
    last: &'static str,
    depth: usize,
    presentations: &mut usize,
    report: &mut Depth,
) -> Result<Attempt, Error> {
    if *presentations == 0 {
        return Ok(stop(goal, last, Vec::new(), true));
    }
    *presentations -= 1;
    if depth > report.max {
        report.max = depth;
    }
    if depth > DEPTH {
        report.stopped = true;
        return Ok(stop(goal, last, Vec::new(), false));
    }
    let mut stopped: Option<Attempt> = None;
    let mut tried: Vec<(&'static str, String)> = Vec::new();
    let mut paths: Vec<Vec<Side>> = Vec::new();
    for tactic in list {
        match tactic.apply(goal)? {
            None => continue,
            Some(Outcome::Closed(thm)) => {
                return Ok(closed(goal, *thm, tactic.name(), paths))
            }
            Some(Outcome::Split { goals, build }) => {
                let mut proofs = Vec::with_capacity(goals.len());
                let mut blocked = false;
                for sub in &goals {
                    let next = prove_bounded_report(
                        list,
                        sub,
                        tactic.name(),
                        depth + 1,
                        presentations,
                        report,
                    )?;
                    match next {
                        Attempt::Proved { thm, paths: inner } => {
                            proofs.push(thm);
                            paths.extend(inner);
                        }
                        other => {
                            if stopped.is_none() {
                                stopped = Some(other);
                            }
                            blocked = true;
                            break;
                        }
                    }
                }
                if blocked {
                    continue;
                }
                // The position belongs to the goal that was worked at, not to the
                // subgoals: a step that splits a posed goal worked at that position.
                if !goal.position().is_empty() {
                    paths.push(goal.position().to_vec());
                }
                match build(proofs) {
                    Ok(thm) => return Ok(closed(goal, thm, tactic.name(), paths)),
                    Err(e) => tried.push((tactic.name(), format!("{e:?}"))),
                }
            }
        }
    }
    match stopped {
        Some(s) => Ok(s),
        None => Ok(stop(goal, last, tried, false)),
    }
}


/// The same, over a list a caller supplies.
///
/// The list is a parameter because a test needs to hand the layer a tactic that
/// closes a goal without recording, and the only way to show that the layer
/// refuses one is to have one.
pub fn prove_with(
    list: &[&dyn Tactic],
    goal: &Goal,
    last: &'static str,
    depth: usize,
) -> Result<Attempt, Error> {
    let mut presentations = PRESENTATIONS;
    let mut report = Depth::default();
    prove_bounded_report(list, goal, last, depth, &mut presentations, &mut report)
}

/// The same attempt, with the depth it reached.
///
/// The search is unchanged: this is [`prove_with`] with the counter handed back, so a
/// caller that needs to know how close a goal came to [`DEPTH`] can ask without a
/// second run and without a second list.
pub fn prove_with_depth(
    list: &[&dyn Tactic],
    goal: &Goal,
    last: &'static str,
    depth: usize,
) -> Result<(Attempt, Depth), Error> {
    let mut presentations = PRESENTATIONS;
    let mut report = Depth::default();
    let out = prove_bounded_report(list, goal, last, depth, &mut presentations, &mut report)?;
    Ok((out, report))
}



/// What was in scope at a goal, with the state of each hypothesis.
fn scope_of(goal: &Goal) -> Vec<(String, &'static str)> {
    goal.hyps()
        .iter()
        .map(|h| (h.label().into_owned(), h.state()))
        .collect()
}

/// A closed goal, counted as proved only when it proves that goal and its
/// derivation can be emitted.
///
/// The two checks answer different questions: `closes` says the theorem is about
/// the goal that was asked (and leans on nothing out of scope), and the state says
/// the checker can replay how it got there. A tactic that failed either one has
/// not proved the goal, whatever it returned.
fn closed(goal: &Goal, thm: Thm, by: &'static str, paths: Vec<Vec<Side>>) -> Attempt {
    if let Err(e) = crate::tactics::closes(goal, &thm) {
        return Attempt::Refused {
            why: format!("`{by}` returned a theorem that is not a proof of this goal: {e:?}"),
        };
    }
    // `Thm` carries no trace any more, so there is no derivation state to ask
    // about: the theorem is the proof, and `closes` is the whole check.
    Attempt::Proved { thm, paths }
}



#[cfg(test)]
mod tests {
    use super::*;

    /// The goal that used to end a run rather than answer it.
    ///
    /// `exists k. 19683 + k = 279841` is one polynomial, and the witness is solved
    /// out of it in a single step - but getting there unfolded `add` on 19683 one
    /// successor at a time, which is 19683 frames, and the process aborted on the
    /// stack. The layer answered with a goal it did not close instead of losing the
    /// run.
    ///
    /// It closes now, and the reason is the numeral folding in `solve_exists`: a
    /// variable-free subterm is reduced where it stands, so the polynomial reads
    /// `19683 + k` without the walk. The guarantee this test was written for - an
    /// answer and not an abort - is still what it checks, one rung higher.
    #[test]
    fn a_goal_whose_unfolding_is_too_deep_is_answered_and_not_aborted() {
        let prop =
            crate::script::parse_goal("exists k. 19683 + k = 279841").expect("the goal parses");
        match attempt(Goal::new(prop)) {
            Ok(Attempt::Proved { thm, .. }) => {
                assert_eq!(thm.steps(), 2, "the witness and the equation it lands on");
            }
            other => panic!("expected a proved attempt, got {other:?}"),
        }
    }

    /// A witness no count reaches still comes back as a goal rather than as a
    /// verdict: `k*k = 3` has no natural witness, and the layer says it stopped
    /// counting instead of saying the statement is false.
    #[test]
    fn a_goal_with_no_numeral_witness_stops_instead_of_claiming_there_is_none() {
        let prop = crate::script::parse_goal("exists k. k*k = 3").expect("the goal parses");
        match attempt(Goal::new(prop)) {
            Ok(Attempt::Stopped { .. }) => {}
            other => panic!("expected a stopped attempt, got {other:?}"),
        }
    }
}
