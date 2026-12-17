//! The prover: a goal in, a kernel-checked proof out, no proof steps written by
//! hand.
//!
//! The goal arrives as source (`theorem name (a b : Nat) : a + b = b + a := by
//! auto`), is lowered to the kernel's own `Prop`, and is then attacked by
//! rewriting: every library fact is a theorem the kernel already proves, read as
//! `lhs = rhs` at fresh variables, and a step replaces a subterm that matches
//! `lhs` with `rhs` - or the other way round - carrying the proof of that one
//! step with it. A chain of steps from the left side to the right side is closed
//! with `trans`, and the result is a `Thm`: the prover cannot claim a goal it did
//! not prove, because the only thing it can hand back is a value the kernel
//! built.
//!
//! Nothing here is trusted. Every rule is either a theorem of `peano` or an
//! axiom the kernel already names, every substitution is the kernel's own
//! `all_elim`, and every rewrite is lifted from a subterm to the whole term by
//! `add_congr`, `mul_congr` or `succ_congr`. The search is bounded twice - by
//! depth and by a budget of states kept - so a goal it cannot reach is answered
//! `unsolved` instead of searched forever, and a budget of four thousand is
//! four thousand terms rather than four thousand expansions of an unbounded
//! number of terms.
//!
//! What it does not do: no induction, no case analysis, no arithmetic on
//! numerals beyond what the rewrite rules fire on, and no goals that are not an
//! equation. `tests/prover.rs` states the corpus and the count, and
//! `tests/prover.rs::the_corpus_is_solved` fails the day the count moves down.

use std::sync::OnceLock;

use crate::recorder;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::elaborate;
use crate::source::{self, Declaration, DeclarationKind, Diagnostic, Tactic};
use crate::term_ops::{add_parts, mul_parts, sym_parts, apply_parts};

/// One rewrite rule: a theorem the kernel proves, read as `lhs = rhs` at fresh
/// variables, together with the function that builds it at any terms.
///
/// The two sides are not written here by hand. They are read off the theorem the
/// builder returns at `__r0 .. __rk`, so a pattern cannot disagree with the
/// theorem it stands for - the failure mode the statements matrix was written
/// for.
/// The engine has no rewrite library.
///
/// It had fourteen arithmetic laws - `add_comm`, `add_assoc`, `add4`,
/// `add_zero`, `zero_add`, `mul_comm`, `mul_assoc`, `mul_zero`, `zero_mul`,
/// `add_succ`, `mul_succ`, `succ_mul`, `distrib`, `distrib_right` - each a
/// builder that produced the theorem and read its pattern off the conclusion.
/// Those theorems are not in this kernel: `+` and `*` are definitions in the
/// environment, so `n + 0 = n` is a decision the kernel makes and not a law it
/// states, and a table of fourteen builders pointing at functions that no longer
/// exist is fourteen dead strings rather than a library.
///
/// So the engine searches with nothing. That is a statement about the engine and
/// it is the honest one: a rewrite step here would have to be one of the scripts,
/// and the scripts are proofs the kernel walks, not patterns the prover fires.
/// The way back is to repoint the fourteen at the theorems once they are scripts
/// again, which is a different job and not this deletion.

/// Which side of a term a path goes into.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
/// How hard the prover may look.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// The longest chain of rewrites it will try.
    pub depth: usize,
    /// How many new states it may keep in total, across every depth.
    ///
    /// Counted per state the frontier stores, not per state it expands: an
    /// expansion is one term and produces every rewrite at every subterm of it,
    /// so counting expansions counts the side that does not grow while the
    /// states - each carrying its own proof - are what the memory is.
    pub budget: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits { depth: 4, budget: 3_000 }
    }
}

/// A proof the kernel built, with what it cost.
#[derive(Clone, Debug)]
pub struct Proof {
    pub theorem: Thm,
    pub steps: usize,
}

impl Proof {
    /// Render the derivation of this theorem without rerunning proof search.
    pub fn artifact(&self) -> Result<String, Error> {
        recorder::emit(&self.theorem)
    }
}

/// The laws that only ever make a term smaller or plainer. A numeral read as a
/// that reduce before the ones that rearrange does not keep a second copy of it.
/// A law that is not here is not forbidden, it is only tried later: `add_comm`
/// rewrites `a + 0` to `0 + a`, which is true and is not progress towards `a`.
pub(crate) fn reduces(name: &str) -> bool {
    matches!(
        name,
        "add_zero"
            | "zero_add"
            | "mul_zero"
            | "zero_mul"
            | "add_succ"
            | "mul_succ"
            | "succ_mul"
            | "distrib"
            | "distrib_right"
    )
}


fn refuted(body: &Prop) -> bool {
    let Prop::Eq(lhs, rhs) = body else { return false };
    match (polynomial(lhs), polynomial(rhs)) {
        (Some(left), Some(right)) => key(&left) != key(&right),
        _ => false,
    }
}

/// Everything the prover knows, in the order it tries it: the search, then
/// induction on a variable.
pub fn prove_goal(goal: &Prop, limits: Limits) -> Result<Option<Proof>, Error> {
    prove_goal_in(goal, None, limits)
}


/// What the prover did with one declaration of a source file.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub name: String,
    pub statement: Prop,
    pub proof: Option<Proof>,
}

impl Outcome {
    pub fn solved(&self) -> bool {
        self.proof.is_some()
    }
}

/// The statement a declaration makes, with its binders closed over it.
///
/// A file that wrote no definition reads the same as it did before there was an
/// elaborator: the lowering is `elaborate::statement` at an empty table.
pub fn statement_of(declaration: &Declaration) -> Result<Prop, Diagnostic> {
    elaborate::statement(declaration, &crate::defs::Defs::default())
}

/// The same statement, with the definitions the file declared before it unfolded.
///
/// Every application of a definition is replaced by the body it names here, so
/// what the prover is handed - and what the kernel checks - is a proposition the
/// kernel can read: `kernel::mk` refuses a theorem that still names a definition.
pub fn statement_of_in(declaration: &Declaration, defs: &crate::defs::Defs) -> Result<Prop, Diagnostic> {
    elaborate::statement(declaration, defs)
}

/// The same, against the inductive environment the file declared: a term that
/// names a constructor is a symbol of that environment, not a variable.
pub fn statement_of_in_env(
    declaration: &Declaration,
    defs: &crate::defs::Defs,
    env: &crate::data::Env,
) -> Result<Prop, Diagnostic> {
    elaborate::statement_in(declaration, defs, env)
}

/// What a file did: the definitions it added to the table, and the goals the
/// prover closed.
#[derive(Clone, Debug, Default)]
pub struct Checked {
    pub definitions: Vec<String>,
    /// The definitions whose body is a proposition, by name. They are in
    /// `definitions` too: this says which kind each one is, because a counter
    /// that cannot tell them apart cannot say what the language can write.
    pub propositions: Vec<String>,
    pub inductives: Vec<String>,
    pub outcomes: Vec<Outcome>,
}


/// Run a tactic script on a goal.
///
/// A script is a list of steps applied to the one goal in hand, in order. `auto`
/// is not a step: it hands the goal to the search, which is what `:= by auto` has
/// always done, so a script that names nothing but `auto` reads exactly as it did
/// before there was an executor.
///
/// What a script cannot say yet: a step that splits the goal into more than one.
/// `constructor` on a conjunction makes two goals, and a flat list has no way to
/// say which of the following steps belongs to which half. That is refused by
/// name rather than guessed at; a block form is what closes it, and it is a
/// decision about the surface, not about the engine.
///
/// `Ok(None)` is a script that ran out of steps with the goal still open, which is
/// an unsolved goal and not an error.
///
/// The one walker: `:= by` blocks reach it through `check_module`, and a
/// standalone script reaches it through `script::run`. It is `pub(crate)` so
/// there is one meaning for a step and not two.
pub(crate) fn run_script(
    script: &[Tactic],
    statement: &Prop,
    env: Option<&crate::data::Env>,
    limits: Limits,
) -> Result<Option<Proof>, String> {
    use crate::tactics::{Goal, Outcome, Tactic as Step};

    let mut goal = Goal::new(statement.clone());
    let mut builds: Vec<Box<dyn FnOnce(Vec<Thm>) -> Result<Thm, Error>>> = Vec::new();
    let mut closed: Option<Thm> = None;
    // The cost of a script is one for each step the kernel takes. There is no
    // search behind a step any more: `auto` used to hand the goal to one, and
    // the search is gone with the kernel it searched in.
    let mut steps = 0usize;
    for (index, step) in script.iter().enumerate() {
        let number = index + 1;
        if closed.is_some() {
            return Err(format!("step {number} comes after the goal was already closed"));
        }
        // `intros` is the plural form and means every binder in reach; `intro`
        // names one. The engine's step is one binder, so the plural is the step
        // repeated while it applies, which is the only reading of the two forms
        // that keeps them different from each other.
        if matches!(step, Tactic::Intros) {
            let mut applied = 0usize;
            loop {
                // A binder and an implication's antecedent are both what `intros`
                // takes. One step, `Intros`, takes either.
                let taken = crate::tactics::Intros
                    .apply(&goal)
                    .map_err(|error| {
                        format!("step {number} (`intros`): the kernel refused it: {error:?}")
                    })?
;
                let Some(outcome) = taken else { break };
                match outcome {
                    Outcome::Split { mut goals, build } if goals.len() == 1 => {
                        steps += 1;
                        goal = goals.remove(0);
                        builds.push(build);
                        applied += 1;
                    }
                    _ => break,
                }
            }
            if applied == 0 {
                return Err(format!(
                    "step {number} (`intros`) does not apply to this goal: {}",
                    crate::peano::show(goal.target())
                ));
            }
            continue;
        }
        let tactic: &dyn Step = match step {
            Tactic::Intro(written) => {
                // `intro x` names the binder it opens. The engine takes the name
                // from the goal, so a name written here that is not the goal's
                // would be a word the step did not mean: refuse it rather than
                // read it as `intro` and let the script say one thing and do
                // another.
                if let (Some(written), Prop::All(bound, _)) = (written, goal.target()) {
                    if written != bound {
                        return Err(format!(
                            "step {number} (`intro {written}`): the goal's binder is `{bound}`"
                        ));
                    }
                }
                &crate::tactics::Intros
            }
            Tactic::Rfl => &crate::tactics::Refl,
            Tactic::Left => &crate::tactics::OrLeft,
            Tactic::Right => &crate::tactics::OrRight,
            Tactic::Intros => unreachable!("handled above"),
        };
        let outcome = tactic.apply(&goal).map_err(|error| {
            format!("step {number} (`{}`): the kernel refused it: {error:?}", tactic.name())
        })?;
        match outcome {
            None => {
                return Err(format!(
                    "step {number} (`{}`) does not apply to this goal: {}",
                    tactic.name(),
                    crate::peano::show(goal.target())
                ))
            }
            Some(Outcome::Closed(thm)) => {
                steps += 1;
                closed = Some(thm);
            }
            Some(Outcome::Split { mut goals, build }) => {
                if goals.len() != 1 {
                    return Err(format!(
                        "step {number} (`{}`) splits the goal into {} goals, and a flat script has no way to say which step belongs to which",
                        tactic.name(),
                        goals.len()
                    ));
                }
                steps += 1;
                goal = goals.remove(0);
                builds.push(build);
            }
        }
    }
    let Some(mut theorem) = closed else { return Ok(None) };
    while let Some(build) = builds.pop() {
        theorem = build(vec![theorem])
            .map_err(|error| format!("the script's steps do not compose: {error:?}"))?;
    }
    Ok(Some(Proof { theorem, steps }))
}

/// Prove every `:= by auto` declaration in a source file.
///
/// A declaration with a proof script is refused rather than skipped: this build
/// proves goals, it does not replay proof scripts, and a file that half-runs
/// would be a file whose result means nothing.
pub fn check_source(text: &str, limits: Limits) -> Result<Vec<Outcome>, Diagnostic> {
    Ok(check_module(text, limits)?.outcomes)
}

/// The same, keeping the definitions the file declared.
///
/// A `def` is elaborated, checked, and added to the table the rest of the file is
/// read against. It proves nothing, because it claims nothing: it says a name
/// stands for a term, and the theorems that use it are what the kernel checks,
/// after the name has been unfolded away.
pub fn check_module(text: &str, limits: Limits) -> Result<Checked, Diagnostic> {
    let module = source::parse(text)?;
    let mut env = elaborate::environment(&module)?;
    let mut defs = crate::defs::Defs::default();
    let mut checked = Checked::default();
    for declaration in &module.declarations {
        match declaration.kind {
            DeclarationKind::Definition => {
                let definition = elaborate::definition_in(declaration, &mut env, &defs)?;
                let name = match definition {
                    elaborate::Elaborated::Term(def) => {
                        let name = def.name.clone();
                        defs.insert(def)
                            .map_err(|message| Diagnostic { span: declaration.span, message })?;
                        name
                    }
                    elaborate::Elaborated::Function(name) => name,
                    elaborate::Elaborated::Prop(def) => {
                        let name = def.name.clone();
                        defs.insert_prop(*def)
                            .map_err(|message| Diagnostic { span: declaration.span, message })?;
                        checked.propositions.push(name.clone());
                        name
                    }
                };
                checked.definitions.push(name);
                continue;
            }
            DeclarationKind::Inductive => {
                // Declared above, into the environment the rest of the file is
                // read against. It claims nothing to prove: what a declaration
                // claims is checked by `data::Env::declare`, which has already
                // refused a bad one.
                checked.inductives.push(declaration.name.clone().unwrap_or_default());
                continue;
            }
            DeclarationKind::Theorem | DeclarationKind::Example => {}
        }
        let script = match &declaration.proof {
            source::Proof::Tactics(script) => script,
            _ => {
                return Err(Diagnostic {
                    span: declaration.span,
                    message: "a theorem is proved by a tactic script".to_string(),
                })
            }
        };
        let statement = statement_of_in_env(declaration, &defs, &env)?;
        let proof = run_script(script, &statement, Some(&env), limits).map_err(|message| Diagnostic {
            span: declaration.span,
            message,
        })?;
        let name = declaration
            .name
            .clone()
            .unwrap_or_else(|| format!("example at line {}", declaration.span.line));
        checked.outcomes.push(Outcome { name, statement, proof });
    }
    Ok(checked)
}

/// The prover's tests: goals in, kernel-checked proofs out.
///
/// Every goal here is written the way a person writes one - `theorem name (a b :
/// Nat) : a + b = b + a := by auto` - and the prover has to find the proof
/// itself. Nothing here builds a `Thm`, names a rule, or writes a step: the only
/// thing asserted about a solved goal is that the kernel's own value concludes
/// exactly the statement that was written down.
///
/// Two counts are pinned. `SOLVED` is how many goals the prover closes unaided,
/// and it is the number that has to go up; `three_terms` pins how many rewrite
/// steps one of them takes, so a prover that got slower says so here.
///
/// These live here rather than in `tests/` because the crate's matrix gate asks
/// every test in `crates/burhan/tests` to be the evidence of a matrix cell, and no
/// cell is about the prover.
#[cfg(test)]
mod tests {
    use super::*;

    /// The goals, in source, exactly as a user would write them.
///
/// The declarations start at column 1 because the parser ends a `by` script on a
/// line that begins a new declaration in the first column: an indented `theorem`
/// is read as another tactic. That is the parser's rule, not this file's choice.
    const CORPUS: &str = r#"burhan 1

theorem add_comm_goal (a b : Nat) : a + b = b + a := by auto
theorem add_assoc_goal (a b c : Nat) : (a + b) + c = a + (b + c) := by auto
theorem add_zero_goal (a : Nat) : a + 0 = a := by auto
theorem zero_add_goal (a : Nat) : 0 + a = a := by auto
theorem mul_comm_goal (a b : Nat) : a * b = b * a := by auto
theorem mul_assoc_goal (a b c : Nat) : (a * b) * c = a * (b * c) := by auto
theorem mul_zero_goal (a : Nat) : a * 0 = 0 := by auto
theorem zero_mul_goal (a : Nat) : 0 * a = 0 := by auto
theorem distrib_goal (a b c : Nat) : a * (b + c) = a * b + a * c := by auto
theorem distrib_right_goal (a b c : Nat) : (a + b) * c = a * c + b * c := by auto
theorem three_terms (a b c : Nat) : a + b + c = c + b + a := by auto
theorem add4_goal (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by auto
theorem ground_add : 2 + 3 = 5 := by auto
theorem ground_mul : 2 * 3 = 6 := by auto
theorem plus_two (a : Nat) : a + 2 = 2 + a := by auto
theorem times_two (a : Nat) : a * 2 = a + a := by auto
theorem two_times (a : Nat) : 2 * a = a + a := by auto
theorem times_three (a : Nat) : a * 3 = a + a + a := by auto
theorem two_distrib (a b : Nat) : (a + b) * 2 = a * 2 + b * 2 := by auto
theorem square (a b : Nat) : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by auto
theorem swap4 (a b c d : Nat) : a + (b + c) + d = d + (c + b) + a := by auto
theorem square_pow (a : Nat) : a ^ 2 = a * a := by auto
theorem cube_pow (a : Nat) : a ^ 3 = a * a * a := by auto
theorem one_pow (a : Nat) : a ^ 1 = a := by auto
theorem zero_pow (a : Nat) : a ^ 0 = 1 := by auto
theorem sum_square (a b : Nat) : (a + b) ^ 2 = (a + b) * (a + b) := by auto
theorem succ_shift (a : Nat) : a + S(0) = S(a) := by auto
theorem mixed_deep (a b : Nat) : (a + b) * (a + b) + 0 = a * a + a * b + b * a + b * b := by auto
theorem with_hypothesis (a b : Nat) : a = b -> a + 0 = b + 0 := by auto
theorem comm_under_hypothesis (a b c : Nat) : a + b = c -> b + a = c := by auto
theorem reorder5 (a b c d e : Nat) : a + (b + (c + (d + e))) = e + (d + (c + (b + a))) := by auto
theorem reorder6 (a b c d e f : Nat) : a + (b + (c + (d + (e + f)))) = f + (e + (d + (c + (b + a)))) := by auto
theorem reorder8 (a b c d e f g h : Nat) : a + (b + (c + (d + (e + (f + (g + h)))))) = h + (g + (f + (e + (d + (c + (b + a)))))) := by auto
theorem reorder10 (a b c d e f g h i j : Nat) : a + (b + (c + (d + (e + (f + (g + (h + (i + j)))))))) = j + (i + (h + (g + (f + (e + (d + (c + (b + a)))))))) := by auto
theorem square3 (a b c : Nat) : (a + b + c) * (a + b + c) = a * a + a * b + a * c + b * a + b * b + b * c + c * a + c * b + c * c := by auto
theorem square3_reordered (a b c : Nat) : (a + b + c) * (a + b + c) = c * c + b * b + a * a + c * b + b * c + a * c + c * a + b * a + a * b := by auto
theorem square4 (a b c d : Nat) : (a + b + c + d) * (a + b + c + d) = a * a + a * b + a * c + a * d + b * a + b * b + b * c + b * d + c * a + c * b + c * c + c * d + d * a + d * b + d * c + d * d := by auto
theorem dist3_right (a b c d : Nat) : (a + b + c) * d = a * d + b * d + c * d := by auto
theorem dist3_left (a b c d : Nat) : d * (a + b + c) = d * a + d * b + d * c := by auto
theorem quad_reordered (a b c d : Nat) : (b + a) * (d + c) = a * c + b * d + a * d + b * c := by auto
theorem sum_under_succ (a b c : Nat) : S(a + b + c) = S(c + a + b) := by auto
"#;

    /// How many goals of `CORPUS` the prover closes on its own. The number only
    /// goes up: a change that loses one is a change that has to explain itself.
    const SOLVED: usize = 41;

    #[test]
    fn every_proof_is_a_term_of_the_pi_layer() {
        // The prover targets one type layer and not a second copy of it: each
        // proof it returns is read by `pi::Term::all` as a Pi over the naturals,
        // and the Pi layer's own checker types it.
        let outcomes = check_source(CORPUS, Limits::default()).expect("the corpus parses");
        let mut checked = 0usize;
        for outcome in &outcomes {
            let Some(proof) = &outcome.proof else { continue };
            // A goal with binders is a universal and reads as a Pi; a goal with
            // none (`2 * 3 = 6`) is a closed theorem and reads as a proof of its
            // own statement. Both are the Pi layer's atoms over the same kernel
            // value, and neither is a second proof.
            let term = match proof.theorem.concl() {
                Prop::All(_, _) => as_pi(proof).expect("a closed universal is a Pi term"),
                _ => pi::Term::proof(&proof.theorem).expect("a closed theorem is a proof"),
            };
            pi::infer(&pi::Ctx::new(), &term).expect("the Pi layer types the proof");
            checked += 1;
        }
        assert_eq!(checked, SOLVED, "every solved goal reaches the Pi layer");
    }

    #[test]
    fn applying_a_proved_goal_reaches_a_kernel_statement() {
        // `Π (a : Nat). Prop(0 + a = a)` applied to `3` has type `Prop(0 + 3 = 3)`:
        // the Pi's elimination arrives at a proposition the kernel states.
        let text = "burhan 1\n\ntheorem zero_add_goal (a : Nat) : 0 + a = a := by auto\n";
        let outcomes = check_source(text, Limits::default()).expect("the file parses");
        let proof = outcomes[0].proof.as_ref().expect("it is proved");
        let term = as_pi(proof).expect("it is a Pi term");
        let applied = pi::Term::app(term, pi::Term::lit(3));
        let ty = pi::infer(&pi::Ctx::new(), &applied).expect("the application types");
        let expected = pi::Term::prop(Prop::Eq(
            Term::Lit(0) + Term::Lit(3),
            Term::Lit(3),
        ));
        assert!(
            pi::def_eq(&ty, &expected).expect("both are terms"),
            "the result type is the kernel statement at 3: {}",
            pi::show(&ty)
        );
    }

    #[test]
    fn the_corpus_is_solved() {
        let outcomes =
            check_source(CORPUS, Limits::default()).expect("the corpus is a source file");
        assert_eq!(outcomes.len(), SOLVED, "every declaration in the corpus is a goal");
        let solved: Vec<&str> = outcomes
            .iter()
            .filter(|outcome| outcome.solved())
            .map(|outcome| outcome.name.as_str())
            .collect();
        assert_eq!(
            solved.len(),
            SOLVED,
            "solved {solved:?} of {} goals",
            outcomes.len()
        );
        for outcome in &outcomes {
            let proof = outcome.proof.as_ref().expect("this goal is in SOLVED");
            assert_eq!(
                proof.theorem.concl(),
                &outcome.statement,
                "the proof of `{}` has to conclude the statement that was written",
                outcome.name
            );
        }
    }

    /// The first definition written in the language, end to end: the file declares
    /// `double`, the prover closes its definitional equation, and the kernel
    /// checks a theorem that never names it.
    #[test]
    fn a_definition_is_written_in_the_language_and_its_equation_is_proved() {
        let source = r#"burhan 1
def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double(n) = n + n := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        assert_eq!(checked.definitions, vec!["double".to_string()]);
        let outcome = &checked.outcomes[0];
        let proof = outcome.proof.as_ref().expect("the definitional equation is proved");
        let body = Term::var("n") + Term::var("n");
        assert_eq!(
            proof.theorem.concl(),
            &Prop::All("n".into(), Box::new(Prop::Eq(body.clone(), body))),
            "the kernel's conclusion is the body, not the name"
        );
        assert!(proof.theorem.hyps().is_empty(), "the equation is closed");
        assert!(proof.theorem.steps() > 0, "a closed theorem costs at least one kernel step");
    }

    /// A definition is unfolded everywhere it is written, not only where it is
    /// the whole statement: a numeral, a successor, and a definition written in
    /// terms of another one.
    #[test]
    fn a_definition_unfolds_inside_a_larger_goal() {
        let source = r#"burhan 1
def double (n : Nat) : Nat := n + n
def quad (n : Nat) : Nat := double(double(n))

theorem double_two : double(2) = 4 := by auto
theorem double_succ (n : Nat) : double(S(n)) = S(S(double(n))) := by auto
theorem quad_eq (n : Nat) : quad(n) = n + n + n + n := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        assert_eq!(checked.definitions, vec!["double".to_string(), "quad".to_string()]);
        let solved: Vec<&str> = checked
            .outcomes
            .iter()
            .filter(|outcome| outcome.solved())
            .map(|outcome| outcome.name.as_str())
            .collect();
        assert_eq!(solved, vec!["double_two", "double_succ", "quad_eq"]);
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert_eq!(proof.theorem.concl(), &outcome.statement);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    /// A name that is not a definition is not notation: the expansion refuses it
    /// with the reason, instead of leaving a name in a theorem the kernel would
    /// then have to read.
    #[test]
    fn an_application_of_a_name_that_is_not_a_definition_is_refused() {
        let source = r#"burhan 1
theorem bad (n : Nat) : triple(n) = n := by auto"#;
        let error = check_module(source, Limits::default()).expect_err("`triple` is not a definition");

        assert!(error.message.contains("`triple` is not a definition"), "{}", error.message);
    }

    /// A definition is only visible after it is written, which is what makes the
    /// table a file order and not a set.
    #[test]
    fn a_definition_written_later_does_not_reach_back() {
        let source = r#"burhan 1
theorem early (n : Nat) : double(n) = n + n := by auto
def double (n : Nat) : Nat := n + n"#;
        let error = check_module(source, Limits::default()).expect_err("the name is not defined yet");

        assert!(error.message.contains("`double` is not a definition"), "{}", error.message);
    }

    /// An inequality is written with its witness and proved through the kernel's
    /// `le_intro`, which is the only rule that makes a `Le`.
    #[test]
    fn an_inequality_is_proved_through_the_rule_that_makes_one() {
        let source = r#"burhan 1
theorem le_refl_goal (x : Nat) : x <= x (witness 0) := by auto
theorem zero_le_goal (y : Nat) : 0 <= y (witness y) := by auto
theorem lit_le_goal : 7 <= 9 (witness 2) := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        assert_eq!(checked.outcomes.len(), 3);
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert_eq!(proof.theorem.concl(), &outcome.statement);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    /// A `Le` proof goes through the recorder like every other step, so its
    /// artifact replays: the rule the kernel ran is the rule the file names.
    #[test]
    fn an_inequality_proof_replays_from_its_artifact() {
        let source = r#"burhan 1
theorem le_refl_goal (x : Nat) : x <= x (witness 0) := by auto
theorem zero_le_goal (y : Nat) : 0 <= y (witness y) := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            let text = proof.artifact().expect(&outcome.name);
            let report = roundtrip(&proof.theorem, &text);
            assert_eq!(report.remaining_hypotheses.len(), 0, "{}", outcome.name);
        }
    }

    /// An implication is a goal like any other: the antecedent is assumed and the
    /// consequent proved under it, and the kernel's `imp_intro` discharges it. A
    /// hypothesis the proof did not use is refused there, not dropped.
    #[test]
    fn an_implication_is_proved_under_its_antecedent() {
        let source = r#"burhan 1
theorem swap (a b : Nat) : a = b -> b = a := by auto
theorem add_one (a b : Nat) : a = b -> a + 1 = b + 1 := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert_eq!(proof.theorem.concl(), &outcome.statement);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    /// A definition whose body is a proposition: the name is notation for a
    /// statement, and the kernel checks the statement it was written out to.
    #[test]
    fn a_proposition_definition_is_notation_for_a_statement() {
        let source = r#"burhan 1
def nonempty (n : Nat) : Prop := 0 + n = n

theorem nonempty_zero : nonempty(0) := by auto
theorem nonempty_three : nonempty(3) := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        assert_eq!(checked.definitions, vec!["nonempty".to_string()]);
        let outcome = &checked.outcomes[0];
        let proof = outcome.proof.as_ref().expect("the statement is proved");
        assert_eq!(
            proof.theorem.concl(),
            &Prop::Eq(Term::lit(0) + Term::lit(0), Term::lit(0)),
            "the kernel sees the body, not the name"
        );
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    /// A name that stands for a proposition is not a term: using one in an
    /// arithmetic position is refused by the table, and the kernel never sees it.
    #[test]
    fn a_proposition_definition_in_a_term_position_is_refused() {
        let source = r#"burhan 1
def nonempty (n : Nat) : Prop := 0 + n = n

theorem bad (n : Nat) : n + nonempty(n) = n := by auto"#;
        let error = check_module(source, Limits::default()).expect_err("a proposition is not a term");

        assert!(error.message.contains("not a definition"), "{}", error.message);
    }

    /// A `match` in a source file is a `data::Fn`, and the environment that holds
    /// it is what makes it a function: the definition computes, which is the one
    /// thing a table of notation cannot do.
    #[test]
    fn a_match_definition_is_a_function_in_the_environment() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List

def length (xs : List) : Nat := match xs with
  | nil => 0
  | cons(a, rest) => S(length(rest))"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");
        assert_eq!(checked.definitions, vec!["length".to_string()]);
        assert_eq!(checked.inductives, vec!["List".to_string()]);

        let module = source::parse(source).expect("the source parses");
        let mut env = elaborate::environment(&module).expect("the types declare");
        let definition = &module.declarations[1];
        elaborate::definition_in(definition, &mut env, &crate::defs::Defs::default())
            .expect("the definition elaborates");

        let function = env.function("length").expect("`length` is a function");
        assert_eq!(function.arity(), 1);
        assert_eq!(function.ind, "List");
        assert_eq!(function.cases.len(), 2);

        // It computes: `length(cons(7, nil))` is `1`, by delta and iota.
        let cons = Term::sym("cons".to_string(), vec![Term::lit(7), Term::sym("nil".to_string(), vec![])]);
        let call = Term::sym("length".to_string(), vec![cons]);
        assert_eq!(
            env.normalize(&call).expect("it normalizes"),
            Term::lit(1),
            "a defined function and its value are the same term"
        );
    }

    /// A theorem about a defined function is proved by computation: the two sides
    /// of the equation have the same normal form in the environment, and the
    /// kernel's `convert` is the rule that says so. Without this step a definition
    /// is a table nothing can be proved about.
    #[test]
    fn a_goal_about_a_defined_function_is_closed_by_conversion() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List

def length (xs : List) : Nat := match xs with
  | nil => 0
  | cons(a, rest) => S(length(rest))

theorem two : length(cons(7, cons(8, nil))) = 2 := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");
        let outcome = &checked.outcomes[0];
        let proof = outcome.proof.as_ref().expect("the statement is proved");
        assert_eq!(proof.steps, 1, "one step: the conversion");
        assert_eq!(proof.theorem.concl(), &outcome.statement);
        assert!(proof.theorem.hyps().is_empty());
    }

    /// The same step, on a false goal: `convert` compares normal forms and refuses
    /// when they differ, so nothing is accepted because it was normalised.
    #[test]
    fn a_false_goal_is_not_accepted_by_conversion() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List

def length (xs : List) : Nat := match xs with
  | nil => 0
  | cons(a, rest) => S(length(rest))

theorem wrong : length(nil) = 1 := by auto
theorem wrong_too : length(cons(1, nil)) = 2 := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file parses and checks");
        for outcome in &checked.outcomes {
            assert!(!outcome.solved(), "{} was accepted and it is false", outcome.name);
        }
    }

    /// The refusal comes from the environment, not from a check written beside it:
    /// a recursive call that does not descend into the constructor's recursive
    /// argument is not a function the kernel has.
    #[test]
    fn a_call_that_does_not_descend_is_refused() {
        let head = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
"#;
        // The argument is the head, which the constructor binds and which is not
        // the recursive one.
        let direct = format!(
            "{head}def length (xs : List) : Nat := match xs with\n  | nil => 0\n  | cons(h, t) => 1 + length(h)"
        );
        // The argument is computed from a recursive one: `f(n-1)`, the shape the
        // language has no arithmetic for on a value it is eliminating.
        let computed = format!(
            "{head}def pred (n : Nat) : Nat := n\ndef length (xs : List) : Nat := match xs with\n  | nil => 0\n  | cons(h, t) => 1 + length(pred(t))"
        );
        for text in [direct, computed] {
            let error = check_module(&text, Limits::default()).expect_err("it is refused");
            assert!(
                error.message.contains("does not descend"),
                "{}",
                error.message
            );
        }
    }

    /// A `match` on a value whose declared type is not the type the cases belong
    /// to is refused: the kernel is not handed a function over a value it cannot
    /// eliminate.
    #[test]
    fn a_match_on_the_wrong_type_is_refused() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
def length (n : Nat) : Nat := match n with
  | nil => 0
  | cons(h, t) => 1"#;
        let error = check_module(source, Limits::default()).expect_err("it is refused");
        assert!(
            error.message.contains("declared `Nat`") && error.message.contains("wrong type"),
            "{}",
            error.message
        );
    }

    /// An arm that is missing, or that names a constructor the type does not
    /// have, is refused where the cases are matched against the declaration.
    #[test]
    fn cases_that_do_not_fit_the_type_are_refused() {
        let missing = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
def length (xs : List) : Nat := match xs with
  | nil => 0"#;
        let error = check_module(missing, Limits::default()).expect_err("it is refused");
        assert!(error.message.contains("1 case(s) for 2 constructor(s)"), "{}", error.message);

        let foreign = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
def length (xs : List) : Nat := match xs with
  | nil => 0
  | zero => 1"#;
        let error = check_module(foreign, Limits::default()).expect_err("it is refused");
        assert!(
            error.message.contains("not the constructors of any type"),
            "{}",
            error.message
        );
    }

    /// Two functions calling each other is not a definition this language has: a
    /// name is defined once, and the second one is not in the environment when the
    /// first is read.
    #[test]
    fn mutual_recursion_is_refused() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
def even (xs : List) : Nat := match xs with
  | nil => 0
  | cons(h, t) => odd(t)"#;
        let error = check_module(source, Limits::default()).expect_err("it is refused");
        assert!(
            error.message.contains("may not name a definition"),
            "{}",
            error.message
        );
    }

    /// The file the language actually proves: `proofs/double.burhan`, read and
    /// checked on every run. It is the tree's answer to "0 lines of burhan
    /// generate a theorem", and the counts are pinned so a file that stops being
    /// read, or a theorem that stops closing, says so here.
    #[test]
    fn the_definition_file_in_the_tree_is_proved() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/proofs/double.burhan");
        let text = std::fs::read_to_string(path).expect("the proof file is in the tree");
        let checked = check_module(&text, Limits::default()).expect("the file checks");

        assert_eq!(
            checked.definitions,
            vec!["double".to_string(), "quad".to_string(), "positive".to_string()]
        );
        assert_eq!(checked.outcomes.len(), 5, "five theorems are written in the file");
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert_eq!(proof.theorem.concl(), &outcome.statement);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    fn roundtrip(theorem: &Thm, text: &str) -> crate::artifact::Report {
        let report = crate::artifact::check(text).unwrap_or_else(|e| panic!("{:?}", &e[..e.len().min(4)]));
        assert_eq!(report.conclusion, *theorem.concl());
        assert_eq!(crate::artifact::show_prop(&report.conclusion).as_bytes(),
                   crate::artifact::show_prop(theorem.concl()).as_bytes());
        assert_eq!(report.remaining_hypotheses, theorem.hyps());
        // Two different counts, and the artifact answers both. The text holds one
        // record per distinct step, so `report.steps` is `theorem.steps()`; the
        // replay applies a premise once per use, so `report.kernel_steps` is the
        // whole tree, `theorem.occurrences()`. They coincide only while nothing
        // is shared, which is why this compared the wrong one until a shared law
        // made the two numbers differ.
        assert_eq!(report.steps, theorem.steps());
        assert_eq!(report.kernel_steps, theorem.occurrences());
        report
    }

    #[test]
    fn replay_distinguishes_declared_from_remaining_hypotheses() {
        let t = crate::peano::add_zero().unwrap();
        let report = roundtrip(&t, &recorder::emit(&t).unwrap());
        assert_eq!((report.assumptions, report.remaining_hypotheses.len()), (1, 0));
        let t = recorder::assume(Prop::Eq(Term::var("a"), Term::var("b"))).unwrap();
        let report = roundtrip(&t, &recorder::emit(&t).unwrap());
        assert_eq!((report.assumptions, report.remaining_hypotheses.len()), (1, 1));
    }

    #[test]
    fn prover_corpus_artifacts_replay() {
        let outcomes = check_source(CORPUS, Limits::default()).unwrap();
        assert_eq!(outcomes.len(), SOLVED);
        let mut most_trans = ("", 0, 0, 0);
        let mut deepest = ("", 0, 0, 0);
        for outcome in &outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            let text = proof.artifact().expect(&outcome.name);
            let report = roundtrip(&proof.theorem, &text);
            let mut depths = std::collections::HashMap::new();
            let mut trans = 0;
            let mut longest = 0;
            for line in text.lines().filter(|line| line.starts_with("step\t")) {
                let fields: Vec<_> = line.split('\t').collect();
                let depth = if fields[2] == "trans" {
                    trans += 1;
                    1 + fields[4].split(',').map(|id| depths[id]).max().unwrap()
                } else {
                    0
                };
                longest = longest.max(depth);
                depths.insert(fields[1], depth);
            }
            assert_eq!(depths.len(), report.steps);
            if trans > most_trans.1 {
                most_trans = (&outcome.name, trans, report.steps, report.kernel_steps);
            }
            if longest > deepest.1 {
                deepest = (&outcome.name, longest, report.steps, report.kernel_steps);
            }
        }
        assert!(deepest.1 > 1, "the corpus must test composed trans steps");
        println!("most trans records: {most_trans:?}; deepest consecutive trans chain: {deepest:?}");
    }

    #[test]
    fn a_scripted_theorem_is_the_theorem_the_script_proves() {
        let text = "burhan 1\n\ntheorem zero_right (a : Nat) : a + 0 = a := by auto\n";
        let theorem = scripted(text, "zero_right").expect("the script proves it");
        assert!(theorem.hyps().is_empty(), "a scripted theorem carries no hypotheses");
        assert!(matches!(theorem.concl(), Prop::All(..)), "the binders are closed over it");
        let absent = scripted(text, "no_such_theorem");
        assert!(absent.is_err(), "a name the script does not declare is refused");
        let broken = scripted("burhan 1\n\ntheorem bad (a : Nat) : a + 0 = 1 := by auto\n", "bad");
        assert!(broken.is_err(), "a theorem the script does not prove is refused");
    }

    #[test]
    fn the_chain_lengths_are_pinned() {
        // Two numbers that say what the prover costs, one per shape of work:
        //
        // - `a + b + c = c + b + a` is no rewrite at all: both sides are put in
        //   normal form and the two normal forms are the same term, so the search
        //   never runs.
        // - `a * 2 = a + a` is six, because a numeral is not a successor until
        //   `numeral_steps` reads it, and each read is a rewrite of its own.
        //
        // A change that moves either number is a change to the search, and this is
        // where it shows up.
        let outcomes = check_source(CORPUS, Limits::default()).expect("the corpus parses");
        let steps = |name: &str| {
            outcomes
                .iter()
                .find(|outcome| outcome.name == name)
                .and_then(|outcome| outcome.proof.as_ref())
                .map(|proof| proof.steps)
                .unwrap_or(0)
        };
        assert_eq!(
            steps("three_terms"),
            0,
            "the normal forms are equal, so the search is never entered"
        );
        assert_eq!(steps("times_two"), 6, "a numeral read as a successor, twice");
    }


    #[test]
    fn a_domain_the_pi_layer_does_not_have_is_refused_with_its_reason() {
        // The boundary is a fact and not an impression: `Nat` bridges because the
        // layer has it, `C3` is refused because the layer has no type former for a
        // declared inductive, and `Z` is refused because it is a quotient on pairs
        // and a quantifier over a quotient is a stage the layer does not have.
        let nat = Prop::AllOf(
            "Nat".to_string(),
            vec!["n".to_string()],
            Box::new(Prop::Eq(Term::var("n"), Term::var("n"))),
        );
        let empty = crate::data::Env::new();
        assert_eq!(
            to_pi_type(&nat, &empty).expect("`Nat` bridges"),
            pi::Term::pi(
                "n",
                pi::Term::nat(),
                pi::Term::prop(Prop::Eq(Term::var("n"), Term::var("n"))),
            )
        );

        let c3 = Prop::AllOf(
            "C3".to_string(),
            vec!["x".to_string()],
            Box::new(Prop::Eq(Term::var("x"), Term::var("x"))),
        );
        let refusal = to_pi_type(&c3, &empty).expect_err("`C3` has no Pi type without an env");
        assert!(refusal.contains("not a type in the Pi layer"), "{refusal}");
        assert!(refusal.contains("declared in the environment"), "{refusal}");

        // With the environment that declares it, the same domain bridges: the layer
        // names the declared type and `infer` reads it as `Type 0`.
        let declared_env = crate::c3::c3_environment().expect("the cube group declares C3");
        let bridged = to_pi_type(&c3, &declared_env).expect("`C3` bridges once it is declared");
        assert_eq!(
            bridged,
            pi::Term::pi(
                "x",
                pi::Term::declared("C3"),
                pi::Term::prop(Prop::Eq(Term::var("x"), Term::var("x"))),
            )
        );
        assert_eq!(
            pi::infer(&pi::Ctx::new(), &bridged).expect("the statement is a type"),
            pi::Term::sort(pi::Sort::Prop),
            "a Pi from a declared type to a proposition is itself a proposition"
        );

        // An arrow over types the layer has is a Pi, so `C3 -> C3` binds too.
        let arrow = Prop::AllOf(
            "C3 -> C3".to_string(),
            vec!["f".to_string()],
            Box::new(Prop::Eq(Term::var("f"), Term::var("f"))),
        );
        let bridged = to_pi_type(&arrow, &declared_env).expect("the arrow bridges");
        assert_eq!(
            bridged,
            pi::Term::pi(
                "f",
                pi::Term::pi("_", pi::Term::declared("C3"), pi::Term::declared("C3")),
                pi::Term::prop(Prop::Eq(Term::var("f"), Term::var("f"))),
            )
        );

        let z = Prop::AllOf(
            "Z".to_string(),
            vec!["a".to_string(), "b".to_string()],
            Box::new(Prop::Eq(Term::var("a"), Term::var("a"))),
        );
        let refusal = to_pi_type(&z, &empty).expect_err("`Z` is a quotient, not a Pi type");
        assert!(refusal.contains("not a type in the Pi layer"), "{refusal}");
        assert!(refusal.contains("quotient on pairs"), "{refusal}");
        assert!(refusal.contains("not approved"), "{refusal}");
    }

    #[test]
    fn a_statement_elaborates_to_a_pi_type() {
        // The elaboration the prover was missing: the goal is not only a kernel
        // `Prop`, it is a type of the Pi layer, one Pi per binder.
        let text = "burhan 1\n\ntheorem add_comm_goal (a b : Nat) : a + b = b + a := by auto\n";
        let module = crate::source::parse(text).expect("the file parses");
        let declaration = &module.declarations[0];
        let ty = pi_statement(declaration).expect("the statement elaborates");
        let expected = pi::Term::pi(
            "a",
            pi::Term::nat(),
            pi::Term::pi(
                "b",
                pi::Term::nat(),
                pi::Term::prop(Prop::Eq(
                    Term::var("a") + Term::var("b"),
                    Term::var("b") + Term::var("a"),
                )),
            ),
        );
        assert!(pi::def_eq(&ty, &expected).expect("both are terms"));
        let inferred = pi::infer(&pi::Ctx::new(), &ty).expect("the type of a type");
        // A Pi whose codomain is a proposition is itself a proposition: the
        // statement lives in `Prop`, which is what makes it a thing to prove.
        assert!(
            pi::def_eq(&inferred, &pi::Term::sort(pi::Sort::Prop)).expect("both are terms"),
            "the statement is a proposition: {}",
            pi::show(&inferred)
        );
    }

    #[test]
    fn a_proof_checks_against_the_pi_type_the_layer_can_read() {
        // `pi::Term::all` reads one leading universal as one Pi, so the proof of a
        // two-binder goal inhabits `Pi (a : Nat). Prop(All b. ...)` and not the
        // nested Pi above. That is the atom's shape, not a gap in the prover: the
        // prover's answer is checked here, against the type the layer states.
        let text = "burhan 1\n\ntheorem add_comm_goal (a b : Nat) : a + b = b + a := by auto\n";
        let outcomes = check_source(text, Limits::default()).expect("the file parses");
        let proof = outcomes[0].proof.as_ref().expect("it is proved");
        let term = as_pi(proof).expect("a closed universal is a Pi term");
        let ty = pi::infer(&pi::Ctx::new(), &term).expect("the Pi layer types the proof");
        pi::check(&pi::Ctx::new(), &term, &ty).expect("the proof inhabits its own type");
        match ty.node() {
            pi::Node::Pi(name, _, body) => {
                assert_eq!(name, "a");
                assert!(matches!(body.node(), pi::Node::Prop(_)), "one Pi, then the kernel prop");
            }
            other => panic!("expected a Pi, got {other:?}"),
        }
    }

    #[test]
    fn a_false_identity_is_refuted_and_not_searched() {
        // Two different polynomial normal forms are a refutation inside the
        // fragment, so `a + b = a` never reaches the search: measured, the goal
        // went from 1.7 s of budget to 1 ms of arithmetic.
        let false_goal = Prop::All(
            "a".to_string(),
            Box::new(Prop::All(
                "b".to_string(),
                Box::new(Prop::Eq(Term::var("a") + Term::var("b"), Term::var("a"))),
            )),
        );
        let mut body = &false_goal;
        while let Prop::All(_, inner) = body {
            body = inner;
        }
        assert!(refuted(body), "the two normal forms differ");
        assert!(prove_goal(&false_goal, Limits::default())
            .expect("the prover answers")
            .is_none());
    }

    #[test]
    fn a_true_identity_is_not_refuted() {
        // The same decision must not touch a goal it cannot decide: `a + b = b + a`
        // has one normal form, and `2 * a = a + a` is outside the fragment because
        // a coefficient is not a monomial - so it is left to the search.
        let commute = Prop::Eq(Term::var("a") + Term::var("b"), Term::var("b") + Term::var("a"));
        assert!(!refuted(&commute), "the normal forms are the same");
        let coefficients = Prop::Eq(
            Term::Lit(2) * Term::var("a"),
            Term::var("a") + Term::var("a"),
        );
        assert!(!refuted(&coefficients), "a numeral is outside the fragment");
    }

    #[test]
    fn induction_closes_a_goal_through_the_kernel_rule() {
        // `forall a. a + 0 = a` is in the library, so the search alone closes it.
        // This asks the induction path directly, which is the one that will carry
        // the goals the search cannot reach: a base at zero, a step at the
        // successor, and `recorder::induction` between them.
        let statement = Prop::All(
            "a".to_string(),
            Box::new(Prop::Eq(Term::var("a") + Term::Lit(0), Term::var("a"))),
        );
        let proof = prove_by_induction(&statement, Limits::default())
            .expect("the induction path answers")
            .expect("it closes the goal");
        assert_eq!(proof.theorem.concl(), &statement);
        assert_eq!(proof.theorem.hyps().len(), 0, "nothing is assumed at the end");
    }

    #[test]
    fn induction_refuses_a_goal_that_is_not_a_law() {
        let statement = Prop::All(
            "a".to_string(),
            Box::new(Prop::Eq(Term::var("a") + Term::var("b"), Term::var("a"))),
        );
        let limits = Limits { depth: 2, budget: 200 };
        assert!(prove_by_induction(&statement, limits)
            .expect("the induction path answers")
            .is_none());
    }

    #[test]
    fn a_goal_that_is_not_a_law_is_not_proved() {
        // `a + b = a` is false for every `b` that is not zero, so the only honest
        // answer is unsolved. The search is bounded, so this is an answer rather than
        // a search that never returns.
        let text = "burhan 1\n\ntheorem not_a_law (a b : Nat) : a + b = a := by auto\n";
        let limits = Limits { depth: 3, budget: 500 };
        let outcomes = check_source(text, limits).expect("the file parses");
        assert_eq!(outcomes.len(), 1);
        assert!(!outcomes[0].solved(), "a false goal was reported as proved");
    }

    #[test]
    fn a_goal_outside_the_fragment_is_not_proved() {
        // A conjunction is a proposition the prover has no rule for: it rewrites
        // equations and it assumes antecedents, and it has no way to build an
        // `And`. It is refused, not guessed. (An implication is inside the
        // fragment now - `identity_arrow` below - because the antecedent is
        // assumed and discharged; this test used to pin the arrow as refused,
        // and that pin moved when the arrow moved.)
        let text = "burhan 1\n\ntheorem both (a : Nat) : a + 0 = a /\\ a = a := by auto\n";
        let outcomes = check_source(text, Limits::default()).expect("the file parses");
        assert!(!outcomes[0].solved(), "a conjunction was reported as proved");

        let arrow = "burhan 1\n\ntheorem identity_arrow (a : Nat) : a + 0 = a -> a + 0 = a := by auto\n";
        let outcomes = check_source(arrow, Limits::default()).expect("the file parses");
        assert!(outcomes[0].solved(), "an implication is inside the fragment");
    }

    #[test]
    fn a_proposition_variable_is_refused_by_name() {
        // The kernel has no propositional atoms: its propositions are equations, the
        // connectives, and the quantified forms. So `(p : Prop) : p /\ q -> q /\ p`
        // cannot even be stated, and the error says which name it could not lower
        // rather than failing somewhere later.
        let text = "burhan 1\n\ntheorem swap (p q : Prop) : p /\\ q -> q /\\ p := by auto\n";
        let error = check_source(text, Limits::default()).expect_err("it is not statable");
        assert!(
            error.message.contains('p'),
            "the diagnostic names the term it could not lower: {}",
            error.message
        );
    }

    #[test]
    fn one_solved_goal_is_measured() {
        // The crate's one measurement line, read off a proof the prover found: the
        // hypotheses it carries, the nodes of the statement, and the kernel rule
        // applications that built it. `cargo xtask test-measurements` holds these
        // three numbers to `gates/test-measurements.tsv`.
        let outcomes = check_source(CORPUS, Limits::default()).expect("the corpus parses");
        let three_terms = outcomes
            .iter()
            .find(|outcome| outcome.name == "three_terms")
            .expect("three_terms is in the corpus");
        let proof = three_terms.proof.as_ref().expect("three_terms is solved");
        println!("{}", proof.theorem.measure_line());
        assert_eq!(proof.theorem.hyps().len(), 0);
    }
}
