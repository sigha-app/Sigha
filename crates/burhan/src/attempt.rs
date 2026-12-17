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
//! closed goal whose `derivation_state` is not `emittable`, because a theorem the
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
    Entry { name: "exact", shape: Shape::Goal, apply: Some(&crate::tactics::Exact) },
    Entry { name: "refl", shape: Shape::Goal, apply: Some(&crate::tactics::Refl) },
    Entry { name: "split", shape: Shape::Goal, apply: Some(&crate::tactics::Split) },
    Entry { name: "imp", shape: Shape::Goal, apply: Some(&crate::tactics::Imp) },
    Entry { name: "rewrite", shape: Shape::Goal, apply: Some(&crate::tactics::Rewrite) },
    Entry { name: "rewrite_law", shape: Shape::Goal, apply: Some(&crate::tactics::RewriteLaw) },
    Entry { name: "zeq", shape: Shape::Goal, apply: Some(&crate::tactics::Zeq) },
    Entry { name: "le", shape: Shape::Goal, apply: Some(&crate::tactics::Le) },
    Entry { name: "or_left", shape: Shape::Goal, apply: Some(&crate::tactics::OrLeft) },
    Entry { name: "or_right", shape: Shape::Goal, apply: Some(&crate::tactics::OrRight) },
    Entry { name: "false_from", shape: Shape::Goal, apply: Some(&crate::tactics::FalseFrom) },
    Entry { name: "add_comm", shape: Shape::Goal, apply: Some(&crate::tactics::AddComm) },
    Entry { name: "sum_norm", shape: Shape::Goal, apply: Some(&crate::tactics::SumNorm) },
    Entry { name: "exists", shape: Shape::Goal, apply: Some(&crate::tactics::ExistsWitness) },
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
/// module: `peano/pow_total` is built in `pow.rs`, `peano/no_zero_factor` by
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
        ("eisenstein_nt", "rational_mul_is_coordinatewise"),
        ("grassmann", "grassmann_dimension_is_two_to_the_n"),
        ("grassmann", "grassmann_blade_squares_to_zero"),
        ("grassmann", "grassmann_top_blade_squares_to_zero"),
        ("grassmann", "grassmann_blades_commute_with_the_koszul_sign"),
        ("grassmann", "grassmann_basis_is_associative"),
        ("metric", "metric_wedge_is_antisymmetric"),
        ("metric", "metric_pair_add_zero"),
        ("metric", "metric_split_doubling"),
        ("peano", "pow_total"),
        ("peano", "pow_associative"),
        ("peano", "pow_monotone"),
        ("peano", "no_zero_factor"),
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
pub fn attempt_in(env: &crate::data::Env, goal: Goal) -> Result<Attempt, Error> {
    let exact_in = crate::tactics::ExactIn { env };
    // The list is `goal_tactics()` with `exact_in` put after the binder, not a copy of
    // it. A copy is a second list that goes stale in silence: an entry added to one and
    // not the other leaves the two layers measuring different numbers, and both numbers
    // look plausible. That is exactly what happened when `sum_norm` was added to
    // `goal_tactics()` alone: `plain` printed 17 and `with exact_in` printed 13 in the
    // same run.
    let mut list: Vec<&dyn Tactic> = Vec::with_capacity(crate::tactics::goal_tactics().len() + 1);
    let mut steps = crate::tactics::goal_tactics().iter();
    // The binder first, so `exact_in` sees the hypotheses a goal actually carries.
    if let Some(first) = steps.next() {
        list.push(*first);
    }
    list.push(&exact_in);
    // The positional rewrite comes next: it rewrites inside a side rather than a
    // whole side, which is what a goal posed at the whole target needs when the
    // equation fits a subterm and not the side itself.
    list.push(&crate::tactics::RewriteIn);
    list.extend(steps);
    prove_with(&list, &goal, "none", 0)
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
    prove_bounded(list, goal, last, depth, &mut presentations)
}

/// The same walk, with the step count carried through the recursion.
///
/// The count is one number for the whole attempt and not one per goal: the thing
/// being bounded is the size of the search, and a per-goal count bounds the depth
/// again, which is [`DEPTH`]'s job.
fn prove_bounded(
    list: &[&dyn Tactic],
    goal: &Goal,
    last: &'static str,
    depth: usize,
    presentations: &mut usize,
) -> Result<Attempt, Error> {
    if *presentations == 0 {
        return Ok(stop(goal, last, Vec::new(), true));
    }
    *presentations -= 1;
    if depth > DEPTH {
        return Ok(stop(goal, last, Vec::new(), false));
    }
    let mut stopped: Option<Attempt> = None;
    let mut tried: Vec<(&'static str, String)> = Vec::new();
    let mut paths: Vec<Vec<Side>> = Vec::new();
    for tactic in list {
        match tactic.apply(goal)? {
            None => continue,
            Some(Outcome::Closed(thm)) => {
                return Ok(closed(goal, thm, tactic.name(), paths))
            }
            Some(Outcome::Split { goals, build }) => {
                let mut proofs = Vec::with_capacity(goals.len());
                let mut blocked = false;
                for sub in &goals {
                    match prove_bounded(list, sub, tactic.name(), depth + 1, presentations)? {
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

/// A goal nothing closed, with what was in scope and what was tried.
fn stop(
    goal: &Goal,
    last: &'static str,
    tried: Vec<(&'static str, String)>,
    exhausted: bool,
) -> Attempt {
    // The cheapest answer to "is `exact` too literal here": would a hypothesis in
    // scope equal the target up to conversion? The environment is empty, so this is
    // a lower bound - a `false` is not evidence that conversion would not help.
    let env = crate::data::Env::new();
    let convertible = goal
        .hyps()
        .iter()
        .filter_map(|h| h.prop())
        .any(|p| crate::kernel::prop_convert(&env, p, goal.target()).unwrap_or(false));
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

/// What was in scope at a goal, with the state of each hypothesis.
fn scope_of(goal: &Goal) -> Vec<(String, &'static str)> {
    goal.hyps()
        .iter()
        .map(|h| (h.label(), h.state()))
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
    match thm.derivation_state() {
        "emittable" => Attempt::Proved { thm, paths },
        state => Attempt::Refused {
            why: format!(
                "`{by}` closed the goal and the derivation is `{state}`: the checker cannot replay it, so this is not a proof"
            ),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{Term, Prop};
    use crate::tactics::{Goal, Outcome};

    fn forall_eq(x: &str) -> Goal {
        let v = Term::var(x);
        Goal::new(Prop::All(x.to_string(), Box::new(Prop::Eq(v.clone(), v))))
    }

    #[test]
    fn a_goal_the_list_closes_is_proved_and_recorded() {
        let Attempt::Proved { thm, paths } = attempt(forall_eq("x")).unwrap() else {
            panic!("`forall x. x = x` is the smallest thing intros and refl close");
        };
        assert_eq!(thm.derivation_state(), "emittable");
        assert!(crate::recorder::emit(&thm).is_ok());
        assert!(thm.hyps().is_empty());
        assert!(paths.is_empty(), "nothing was rewritten, so no position was used");
    }

    #[test]
    fn a_goal_the_list_cannot_close_stops_and_says_where() {
        // `forall x. S(x) = x`: intros applies, and nothing in the list closes
        // `S(x) = x`.
        let x = Term::var("x");
        let goal = Goal::new(Prop::All(
            "x".to_string(),
            Box::new(Prop::Eq(Term::Succ(Box::new(x.clone())), x)),
        ));
        let Attempt::Stopped { goal, last, .. } = attempt(goal).unwrap() else {
            panic!("nothing in the list proves a successor equal to its argument");
        };
        assert_eq!(last, "intros", "the stop is reported with the step that got there");
        assert!(goal.contains("(s "), "the subgoal's shape is the target: {goal}");
    }

    /// Closes a goal by calling the kernel, so the theorem has no record.
    struct Unrecorded;

    impl Tactic for Unrecorded {
        fn name(&self) -> &'static str {
            "unrecorded"
        }

        fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
            let Prop::Eq(a, b) = goal.target() else {
                return Ok(None);
            };
            if a != b {
                return Ok(None);
            }
            // The point of this tactic is to close a goal with no record, so the test can
            // show the engine refusing it.
            // kernel-ok: an unrecorded step is what this fixture is for.
            Ok(Some(Outcome::Closed(crate::kernel::refl(a)?)))
        }
    }

    #[test]
    fn a_close_the_checker_cannot_replay_is_refused() {
        static BAD: &[&'static dyn Tactic] = &[&Unrecorded];
        let v = Term::var("x");
        let goal = Goal::new(Prop::Eq(v.clone(), v));
        let Attempt::Refused { why } = prove_with(BAD, &goal, "none", 0).unwrap() else {
            panic!("a theorem built by the kernel has no derivation and must not count");
        };
        assert!(why.contains("no-derivation"), "{why}");
    }

    #[test]
    fn a_conjunction_is_proved_by_both_halves_and_not_by_either_alone() {
        // `forall x. x = x and x = x`: intros, then split into two goals, each
        // closed by refl. A split that returned one of its halves as the proof of
        // the conjunction would be refused by `closes`.
        let v = Term::var("x");
        let eq = Prop::Eq(v.clone(), v);
        let goal = Goal::new(Prop::All(
            "x".to_string(),
            Box::new(Prop::And(Box::new(eq.clone()), Box::new(eq))),
        ));
        let Attempt::Proved { thm, .. } = attempt(goal).unwrap() else {
            panic!("a conjunction of two reflexive equations is two refls and a split");
        };
        assert_eq!(thm.derivation_state(), "emittable");
        let text = crate::recorder::emit(&thm).unwrap();
        assert_eq!(text.matches("refl").count(), 2, "one refl per half");
        assert_eq!(text.matches("and_intro").count(), 1, "one and_intro for the pair");
    }

    #[test]
    fn an_implication_whose_premise_is_used_is_proved_from_the_assumption() {
        // `(x = x) -> (x = x)`: `imp` assumes the premise and `exact` hands it
        // back, which is the only way `imp_intro` accepts a body that carries it.
        let v = Term::var("x");
        let eq = Prop::Eq(v.clone(), v);
        let goal = Goal::new(Prop::Imp(Box::new(eq.clone()), Box::new(eq)));
        let Attempt::Proved { thm, .. } = attempt(goal).unwrap() else {
            panic!("an implication from a premise to itself is one assumption and one use");
        };
        assert_eq!(thm.derivation_state(), "emittable");
        let text = crate::recorder::emit(&thm).unwrap();
        // The artifact carries the assumption twice and both are the point: once
        // as the environment's hypothesis (`assume h1 <prop>`) and once as the step
        // that built it. One discharge, one use.
        assert_eq!(text.matches("assume").count(), 2, "one declaration and one step");
        assert_eq!(text.matches("imp_intro").count(), 1, "and one discharge");
        assert_eq!(text.matches("imp_intro").count(), 1, "and discharged once");
    }

    #[test]
    fn the_scope_reports_where_each_hypothesis_came_from() {
        // `forall x. S(x) = x` stops with `x` in scope as a binder: no proposition,
        // no theorem, and the answer says `binder` rather than guessing.
        let x = Term::var("x");
        let goal = Goal::new(Prop::All(
            "x".to_string(),
            Box::new(Prop::Eq(Term::Succ(Box::new(x.clone())), x)),
        ));
        let Attempt::Stopped { scope, .. } = attempt(goal).unwrap() else {
            panic!("nothing proves a successor equal to its argument");
        };
        assert_eq!(scope, vec![("x".to_string(), "binder")]);
    }

    /// The layer against the whole library, one goal per registered theorem.
    ///
    /// The baseline every new tactic is measured against, and the classification of
    /// every stop by the reason it stopped, because the largest box is the tactic
    /// worth writing next and guessing is not a measurement.
    ///
    /// The boxes, and how each is decided from what the layer already knows:
    ///
    /// 1. no entry can ever apply, because the target's shape is one the list has no
    ///    entry for: `exists`, `or`, `le`, `zeq`, `pow`, `false`.
    /// 2. the target is an equation and nothing closed it: the closers exist (`refl`,
    ///    `exact`, `rewrite`) and every one declined, so what is missing is an
    ///    equation to rewrite with - a theorem the library does not have in scope.
    /// 3. the goal was posed at a position and the guards refused it: `refl` and
    ///    `exact` prove the whole target or nothing, so a posed goal is not theirs.
    /// 4. something applied and its build refused: `tried` is not empty. `imp` taking
    ///    a premise apart and `imp_intro` refusing to discharge it is the shape.
    ///
    /// The environment is the module's when the module exposes one and empty
    /// otherwise, which is a limitation and is printed rather than hidden.
    #[test]
    fn the_layer_measured_on_the_tree() {
        use std::collections::BTreeMap;
        let mut plain = Tally::default();
        let mut converted = Tally::default();
        let mut boxes: BTreeMap<&'static str, usize> = BTreeMap::new();
        let mut box_shapes: BTreeMap<(&'static str, String), usize> = BTreeMap::new();
        let mut shapes: BTreeMap<String, usize> = BTreeMap::new();
        let mut proved: Vec<(String, String, usize)> = Vec::new();
        let mut blocked: Vec<(String, String)> = Vec::new();
        let mut real_env: Vec<&str> = Vec::new();
        for (module, _, list) in crate::catalogue::MODULES {
            let theorems = match list() {
                Ok(t) => t,
                Err(e) => panic!("{module} does not build: {e:?}"),
            };
            let env = match module {
                "c3" => {
                    real_env.push(module);
                    crate::c3::c3_environment().expect("c3 builds its environment")
                }
                "kraft" => {
                    real_env.push(module);
                    crate::kraft::kraft_environment().expect("kraft builds its environment")
                }
                _ => crate::data::Env::new(),
            };
            for (name, thm) in theorems {
                plain.total += 1;
                converted.total += 1;
                if !thm.hyps().is_empty() {
                    plain.with_hyps += 1;
                }
                let goal = Goal::new(thm.concl().clone());
                let outcome = match attempt(goal.clone()) {
                    Ok(a) => a,
                    Err(e) => panic!("{module}/{name}: {e:?}"),
                };
                match outcome {
                    Attempt::Proved { thm, .. } => {
                        plain.proved += 1;
                        plain.steps += thm.steps();
                        proved.push((
                            format!("{module}/{name}"),
                            show_prop(thm.concl()),
                            thm.steps(),
                        ));
                    }
                    Attempt::Refused { why } => {
                        plain.refused += 1;
                        println!("REFUSED {module}/{name}: {why}");
                    }
                    Attempt::Stopped { goal, last, scope, at, tried, exhausted, .. } => {
                        plain.stopped += 1;
                        if goal.contains("hole") {
                            plain.reduced += 1;
                        }
                        if !scope.is_empty() {
                            plain.scoped += 1;
                        }
                        let head = goal.split(' ').next().unwrap_or("?").to_string();
                        *shapes.entry(format!("{head} after {last}")).or_insert(0) += 1;
                        let box_name = if exhausted {
                            "6 the budget ran out"
                        } else if !at.is_empty() {
                            "3 posed at a position"
                        } else if !tried.is_empty() {
                            "4 applied and the build refused"
                        } else if matches!(
                            head.as_str(),
                            "(exists" | "(or" | "(<=" | "(zeq" | "(pow" | "false"
                        ) {
                            "1 no entry for the shape"
                        } else if head == "(=" {
                            "2 needs an equation to rewrite with"
                        } else {
                            "5 other"
                        };
                        *boxes.entry(box_name).or_insert(0) += 1;
                        *box_shapes
                            .entry((box_name, format!("{head} after {last}")))
                            .or_insert(0) += 1;
                        blocked.push((format!("{module}/{name}"), head));
                    }
                }
                match attempt_in(&env, goal).unwrap() {
                    Attempt::Proved { thm, .. } => {
                        converted.proved += 1;
                        converted.steps += thm.steps();
                    }
                    Attempt::Refused { .. } => converted.refused += 1,
                    Attempt::Stopped { goal, scope, convertible, .. } => {
                        converted.stopped += 1;
                        if goal.contains("hole") {
                            converted.reduced += 1;
                        }
                        if !scope.is_empty() {
                            converted.scoped += 1;
                        }
                        if convertible {
                            converted.convertible += 1;
                        }
                    }
                }
            }
        }
        for (label, t) in [("plain", &plain), ("with exact_in", &converted)] {
            println!(
                "LAYER {label}: proved={} stopped={} refused={} total={} steps={} scoped_stops={} convertible={} reduced={}",
                t.proved, t.stopped, t.refused, t.total, t.steps, t.scoped, t.convertible, t.reduced
            );
        }
        println!(
            "LAYER with_hypotheses={} modules_with_a_real_environment={real_env:?}",
            plain.with_hyps
        );
        for (name, n) in &boxes {
            println!("BOX {n:>4}  {name}");
            let mut inner: Vec<(&(&'static str, String), &usize)> = box_shapes
                .iter()
                .filter(|((b, _), _)| b == name)
                .collect();
            inner.sort_by(|a, b| b.1.cmp(a.1));
            for ((_, shape), m) in inner.iter().take(4) {
                println!("      {m:>4}  {shape}");
            }
        }
        let mut top: Vec<(&String, &usize)> = shapes.iter().collect();
        top.sort_by(|a, b| b.1.cmp(a.1));
        for (shape, n) in top.iter().take(8) {
            println!("LAYER stop {n:>4}  {shape}");
        }
        for (name, statement, steps) in &proved {
            println!("PROVED {name} steps={steps} :: {statement}");
            // The nearest stop in the same module with the same shape: what separates
            // a theorem this list proves from its neighbour it does not.
            let module = name.split('/').next().unwrap_or("");
            if let Some((near, head)) = blocked
                .iter()
                .find(|(n, h)| n.starts_with(module) && statement.starts_with(h.as_str()))
            {
                println!("   nearest blocked in the same module: {near} shape={head}");
            }
        }
        assert_eq!(
            plain.proved + plain.stopped + plain.refused,
            plain.total,
            "every theorem got one answer and none was skipped"
        );
        assert_eq!(
            boxes.values().sum::<usize>(),
            plain.stopped,
            "every stop landed in one box"
        );
        assert_eq!(converted.total, plain.total);
    }

    /// One pass over the library, counted.
    #[derive(Default)]
    struct Tally {
        proved: usize,
        stopped: usize,
        refused: usize,
        total: usize,
        steps: usize,
        with_hyps: usize,
        scoped: usize,
        convertible: usize,
        /// Stops whose goal carries a witness hole: the layer got further, and the
        /// place nobody filled is in the goal it stopped at.
        reduced: usize,
    }

    #[test]
    fn a_goal_posed_at_a_position_is_rewritten_there_and_the_path_is_in_the_answer() {
        // `x = x` posed at the left, with the hypothesis `x = x`: the rewrite turns
        // the target into `x = x` again, `refl` closes it, and the answer says which
        // position was used.
        let v = Term::var("x");
        let eq = Prop::Eq(v.clone(), v);
        let by = crate::recorder::assume(eq.clone()).unwrap();
        let goal = Goal::at(eq.clone(), vec![Side::L]).assuming(eq, by);
        let Attempt::Proved { thm, paths } = attempt(goal).unwrap() else {
            panic!("a rewrite at a position plus refl closes this");
        };
        assert_eq!(thm.derivation_state(), "emittable");
        assert_eq!(paths, vec![vec![Side::L]], "the answer names the position");
        let text = crate::recorder::emit(&thm).unwrap();
        assert_eq!(text.matches("trans").count(), 1, "the rewrite composes with trans");
    }

    #[test]
    fn a_goal_posed_at_the_whole_target_never_rewrites() {
        // The same equation with no position: `rewrite` has nothing to say, and the
        // goal closes by `refl` with no path in the answer.
        let v = Term::var("x");
        let eq = Prop::Eq(v.clone(), v);
        let Attempt::Proved { paths, .. } = attempt(Goal::new(eq)).unwrap() else {
            panic!("a reflexive equation closes without a rewrite");
        };
        assert!(paths.is_empty());
    }

    #[test]
    fn an_unfilled_witness_hole_stops_and_is_never_a_theorem() {
        // `exists k. S(k) = 0` has no witness. The hole states the goal at `hole0`,
        // nothing closes `S(hole0) = 0`, and the answer has to be a stop that names the
        // place nobody filled. A theorem with an unfilled hole would be a theorem about
        // a term that does not exist.
        let goal = Goal::new(Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(
                Term::Succ(Box::new(Term::var("k"))),
                Term::lit(0),
            )),
        ));
        let Attempt::Stopped { goal: stopped, .. } = attempt(goal).unwrap() else {
            panic!("an unfilled witness hole is not a proof");
        };
        assert!(
            stopped.contains("hole"),
            "the stop names the place nobody filled: {stopped}"
        );
    }

    #[test]
    fn every_goal_entry_carries_its_step_and_no_other_entry_does() {
        for e in entries() {
            assert_eq!(
                e.shape == Shape::Goal,
                e.apply.is_some(),
                "`{}` is a {:?} and its step is {}",
                e.name,
                e.shape,
                if e.apply.is_some() { "set" } else { "absent" }
            );
        }
        let goal_names: Vec<&str> = entries()
            .iter()
            .filter(|e| e.shape == Shape::Goal)
            .map(|e| e.name)
            .collect();
        let listed: Vec<&str> = goal_tactics().iter().map(|t| t.name()).collect();
        assert_eq!(goal_names, listed, "the two lists are one list");
    }

    #[test]
    fn the_lists_say_what_they_hold() {
        assert_eq!(entries().len(), 35, "sixteen goal steps, the script runner, seven theorem steps, eleven macros");
        assert_eq!(
            entries().iter().filter(|e| e.shape == Shape::Goal).count(),
            16,
            "intros, exact, refl, split, imp, rewrite, rewrite_law, zeq, le, or_left, or_right, false_from, add_comm, sum_norm, exists and exists_hole take a goal today"
        );
        assert_eq!(
            unknown_builders().len(),
            27,
            "the theorems whose builder does not carry their name, measured on the tree"
        );
    }

/// Every `kernel::` call in the tactic layer has to say why it is not the recording one.
///
/// The kernel and the recorder export the same names, and one of each pair writes down what
/// the step was applied to while the other does not. Calling the kernel one by mistake does
/// not fail where it is written: the proof is built, the arithmetic is right, and the
/// derivation comes back `no-derivation` or `hole` when the checker tries to replay it, ten
/// steps later. It has happened three times in one day, 15 December 2026:
///
/// - `kernel::all_elim` instead of `recorder::all_elim` in the ring lane, which produced a
///   number about a path with no sharing in it;
/// - `kernel::eval_lit` instead of `recorder::eval_lit` in `sum::eval_numeral`, which made
///   every theorem built on the numeral step a `hole` and had the engine refuse three of
///   them;
/// - `kernel::induction` instead of `recorder::induction` in the `induct` entry, written
///   after the second one was found, which cost all forty-six proofs in the measurement.
///
/// So the default is inverted: a `kernel::` call in these files is refused unless its name
/// is one of the few that build no theorem, or the line carries `kernel-ok: <reason>`.
/// A reason is required because a guard that refuses for a reason nobody wrote stops people
/// by luck.
///
/// This sits in the layer's own test module and not in `crates/burhan/tests/` because the
/// claims matrix requires every test in that directory to be a cell's evidence or a contract
/// row, and this guard is neither: it is a fact about the layer's code, not about a theorem.
/// The kernel calls that build nothing: they answer a question about a proposition or a
/// term and hand back no theorem, so there is no derivation to leave a hole in.
const BUILD_NOTHING: &[&str] = &["subst", "prop_convert", "mentions"];

/// The files that make up the tactic layer.
const LAYER: &[&str] = &["tactics.rs", "sum.rs", "attempt.rs", "prove.rs"];

#[test]
fn no_unrecorded_kernel_call_in_the_layer() {
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut refused: Vec<String> = Vec::new();
    for file in LAYER {
        let text = std::fs::read_to_string(src.join(file))
            .unwrap_or_else(|e| panic!("{file}: {e}"));
        let mut previous = String::new();
        for (index, line) in text.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            let mut rest = code;
            while let Some(at) = rest.find("kernel::") {
                let after = &rest[at + "kernel::".len()..];
                let name: String = after
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                let excused = line.contains("kernel-ok:") || previous.contains("kernel-ok:");
                // A type is not a rule: `kernel::Prop` builds nothing either.
                let is_type = name.chars().next().is_some_and(|c| c.is_ascii_uppercase());
                if !name.is_empty() && !is_type && !BUILD_NOTHING.contains(&name.as_str()) && !excused {
                    refused.push(format!("{file}:{}: kernel::{name}", index + 1));
                }
                rest = &after[name.len()..];
            }
            previous = line.to_string();
        }
    }
    assert!(
        refused.is_empty(),
        "these call the kernel where the recorder has the same name, so the step they take \
         has no record and the checker cannot replay it:\n{}\n\nUse the recorder's name, or \
         write `// kernel-ok: <reason>` on the line if the unrecorded call is the point.",
        refused.join("\n")
    );
}

}
