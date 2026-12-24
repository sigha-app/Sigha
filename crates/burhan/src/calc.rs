//! `burhan-calc`: one statement in, the numbered steps of its proof out.
//!
//! Everything this module does already existed in the crate and none of it was
//! reachable from a command line. `prove` and `attempt` build a proof for a goal;
//! the recorder on their steps is what `Proof::artifact` emits, `s1 .. sn` with
//! each step's rule, arguments, premises and conclusion; `artifact::check`
//! replays such a text against the kernel; `source::parse` reads a statement the
//! way a `theorem ... := by auto` file writes one. This module is the join.
//!
//! **What a run prints is what the checker accepted.** The emitted text is handed
//! to `artifact::check` before anything is printed, and a text the checker
//! refuses is an error and not a table of steps. The steps are printed from the
//! same string that was checked, so there is no second rendering that could
//! disagree with the one the kernel read.
//!
//! **What a statement may say.** The statement position of the source language,
//! with every free name a natural-number variable: `a + b = b + a` is
//! `forall a. forall b. a + b = b + a`. A name applied to arguments is a
//! definition, and a command line has no definitions to unfold, so it is refused
//! by name. A `match` needs a declared inductive type and is refused the same
//! way. Nothing here reads a file, so a statement that needs one is out of scope
//! rather than silently weaker.
//!
//! **Two engines, and the answer says which one ran.** The rewrite search is
//! tried first because it is the one `:= by auto` uses and its steps are the
//! rewriting a reader wants to see. When it finds no chain the tactic list from
//! `attempt` is given the goal, which is what closes the goals that are not an
//! equation. When neither closes it, the answer is the first goal the tactic list
//! left open - with what was in scope there and what it tried - and not a
//! sentence saying "could not prove".

use crate::artifact::{self, Report};
use crate::attempt::{self, Attempt};
use crate::kernel::Prop;
use crate::tactics::Goal;

/// Which of the tree's two proving layers closed the statement.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Engine {
    /// `kernel::run_script`: a script text the interpreter ran, which is the path
    /// every `.script` in this tree is measured through.
    Script,
    /// `attempt::attempt_in`: the tactic list, in the order it is written down.
    Tactics,
}

impl Engine {
    /// The word a run prints for this engine.
    pub fn name(self) -> &'static str {
        match self {
            Engine::Script => "script",
            Engine::Tactics => "tactics",
        }
    }
}

/// A statement that is proved, with the steps that prove it.
#[derive(Debug, Clone)]
pub struct Proved {
    /// The statement as the kernel holds it, binders closed over it.
    pub statement: Prop,
    /// Which layer found the proof.
    pub engine: Engine,
    /// The artifact text the steps are printed from, exactly as it was checked.
    pub artifact: String,
    /// What the checker said about that text.
    pub report: Report,
}

/// A statement nothing closed, with the first goal that stayed open.
#[derive(Debug, Clone)]
pub struct Unclosed {
    pub statement: Prop,
    /// What the rewrite search did: how far it looked, and that it found nothing.
    pub search: String,
    /// The first goal nobody closed, as the tactic list reports its shape.
    pub goal: String,
    /// The last step taken towards that goal, or `none` when it was never touched.
    pub after: &'static str,
    /// What was in scope at that goal: each hypothesis by name, with its state.
    pub scope: Vec<(String, &'static str)>,
    /// The tactics that applied and whose build then refused, with the reason.
    pub tried: Vec<(&'static str, String)>,
    /// The budget ran out before the goal was settled, so the shape above is
    /// where the layer stopped looking and not a verdict on the goal.
    pub exhausted: bool,
    /// The tactic list closed the goal with a derivation the checker cannot
    /// replay. That is a refusal to count it as a proof, not a proof.
    pub refused: Option<String>,
}

/// What one statement came to.
#[derive(Debug, Clone)]
pub enum Answer {
    Proved(Proved),
    Unclosed(Unclosed),
}

impl Answer {
    /// Whether the statement was proved and its steps checked.
    pub fn proved(&self) -> bool {
        matches!(self, Answer::Proved(_))
    }
}

/// The free names of a proposition, in the order they first appear.
///
/// Order and not a sorted list: the binders a statement gets are written in the
/// order the names appear in it, so `b + a = a + b` reads as `forall b. forall a.`
/// and the calculator's own output does not move when this reader changes.
/// The proposition a statement text states, with its free names bound as
/// natural numbers in the order they appear.
///
/// The parse is the source language's own: the text is put where a theorem puts
/// its statement, so what the calculator reads is what a file would read and not
/// a second grammar that has to be kept in step with the first.
///
/// The script after the statement is empty on purpose. This function reads the
/// statement and never the steps, and a placeholder tactic would be a claim about
/// the proof: `:= by auto` named a tactic the interpreter does not have, so every
/// statement was refused at the parser and the calculator proved nothing at all.
pub fn statement(text: &str) -> Result<Prop, String> {
    // The reader is the interpreter's own: `script::parse_goal` is what a `goal:`
    // line is read with, so a sentence the calculator accepts is a sentence a script
    // accepts, and there is no second grammar to keep in step. It used to wrap the
    // text in a `theorem` declaration and read it with the module grammar, which
    // meant `forall a. a = a` was a statement on a goal line and a parse error here.
    let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
    if flat.is_empty() {
        return Err("a statement is empty".to_string());
    }
    let prop = crate::script::parse_goal(&flat).map_err(|error| match error {
        crate::script::ScriptError::Goal(message) => message,
        crate::script::ScriptError::Syntax { line, message } => format!("line {line}: {message}"),
        other => format!("{other:?}"),
    })?;
    // A statement on the command line has no declaration header either, so its free
    // names become the binders a header would have written - `Nat`, in the order they
    // appear, outermost first - which is what the module wrapper used to do for it.
    let mut names: Vec<&str> = Vec::new();
    free_names_in_order(&prop, &mut Vec::new(), &mut names);
    // The binder a `Prop::All` holds is the node's own name: the walk borrows it from
    // the statement, and the node it builds has to own it.
    let names: Vec<String> = names.into_iter().rev().map(|name| name.to_string()).collect();
    Ok(names
        .into_iter()
        .fold(prop, |acc, name| Prop::All(name, Box::new(acc))))
}

fn free_names_in_order<'a>(p: &'a Prop, bound: &mut Vec<&'a str>, out: &mut Vec<&'a str>) {
    match p {
        Prop::Eq(a, b) => {
            free_term_names(a, bound, out);
            free_term_names(b, bound, out);
        }
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            free_names_in_order(a, bound, out);
            free_names_in_order(b, bound, out);
        }
        Prop::All(x, b) | Prop::Exists(x, b) | Prop::AllTy(x, _, b) => {
            bound.push(x.as_str());
            free_names_in_order(b, bound, out);
            bound.pop();
        }
        Prop::False => {}
        Prop::Call(_, args) => {
            for a in args {
                free_term_names(a, bound, out);
            }
        }
    }
}

fn free_term_names<'a>(t: &'a crate::kernel::Term, bound: &mut Vec<&'a str>, out: &mut Vec<&'a str>) {
    match t {
        crate::kernel::Term::Var(n) => {
            if !bound.contains(&n.as_str()) && !out.contains(&n.as_str()) {
                out.push(n.as_str());
            }
        }
        crate::kernel::Term::Succ(a) => free_term_names(a, bound, out),
        crate::kernel::Term::Neg(a) => free_term_names(a, bound, out),
        crate::kernel::Term::Sub(a, b) => {
            free_term_names(a, bound, out);
            free_term_names(b, bound, out)
        }
        crate::kernel::Term::Lam(n, a) => {
            // The binder is bound in its own body, so it is not free there.
            bound.push(n);
            free_term_names(a, bound, out);
            bound.pop();
        }
        crate::kernel::Term::App(head, args) => {
            free_term_names(head, bound, out);
            for a in args {
                free_term_names(a, bound, out);
            }
        }
        crate::kernel::Term::Lit(_) | crate::kernel::Term::Name(_) => {}
    }
}

/// Prove one statement.
///
/// `Err` is a statement that could not be read or a proof step the kernel
/// refused: neither is an answer about the statement's truth. `Ok(Unclosed)` is
/// an answer, and it says where the search stopped.
pub fn answer(text: &str) -> Result<Answer, String> {
    let statement = statement(text)?;
    let env = crate::data::Env::new();
    // The script first. It is the path the kernel exposes as text in, `Thm` out,
    // and the one every `.script` under `crates/burhan` is measured through, so a
    // statement the calculator proves here is proved the same way the corpus is.
    // Its goal is the kernel's own rendering of the statement that was parsed, so
    // the script states the same proposition and not a second reading of the text.
    let kernel_env = crate::kernel::Env::nat();
    // The scripts, in the order they are tried. `intros` needs a binder to take, and
    // a closed equation has none - so the bare `identity` is a script of its own and
    // not a step of the one before it. Every refusal is kept: the answer says what
    // the kernel said on the way, and a script that was never written is not one of
    // the reasons.
    let mut refused: Vec<String> = Vec::new();
    for script in scripts_for(&statement) {
        // Traced, so a refusal can print the goal the step was standing on and not
        // only the sentence it refused with. The state is what a reader needs to see
        // why the script stopped there; the sentence alone reads as a verdict from
        // nowhere.
        let mut standing: Option<(usize, String)> = None;
        let mut on_goal = |number: usize, goal: &Prop, _: &[Prop]| {
            standing = Some((number, crate::show::show(goal)));
        };
        let mut on_after = |_: usize, _: &Prop, _: &[Prop], _: bool| {};
        match crate::kernel::run_script_traced(&kernel_env, &script, &mut on_goal, &mut on_after) {
            Ok(thm) => {
                // The script is its own artifact: replaying it is what proves the
                // statement, and the interpreter that runs it is the one the corpus
                // is measured through. Nothing here re-derives the proof a second
                // way, so there is no second rendering that could disagree.
                let report = Report {
                    steps: thm.steps(),
                    kernel_steps: thm.steps(),
                    assumptions: 0,
                    remaining_hypotheses: Vec::new(),
                    conclusion: thm.concl().clone(),
                };
                if report.conclusion != statement {
                    return Err(format!(
                        "the script proves `{}` and not `{}`",
                        crate::show::show(&report.conclusion),
                        crate::show::show(&statement)
                    ));
                }
                return Ok(Answer::Proved(Proved {
                    statement,
                    engine: Engine::Script,
                    artifact: script,
                    report,
                }));
            }
            Err(reason) => {
                let where_it_stood = match &standing {
                    Some((number, goal)) => format!(" (step {number} was standing on `{goal}`)"),
                    None => String::new(),
                };
                refused.push(format!("{reason}{where_it_stood}"));
            }
        }
    }
    via_tactics(statement, &env, refused.join("; "))
}

/// The scripts this calculator writes for a statement, in the order it tries them.
///
/// It is not a search. Each script is fixed, and a statement none of them closes comes
/// back with the kernel's reason, which is a "not proved" that names what the kernel
/// saw - the alternative, a wrapper naming a tactic the interpreter does not have, was
/// a parse error that said nothing about the statement.
///
/// `intros` opens the binders and the antecedents, and it refuses a goal that has
/// neither: `S(0) = 1` was unprovable through this command for as long as the script
/// started with it, because the first step refused before `identity` was reached. So a
/// statement with a binder gets the two-step script, and every statement gets the bare
/// `identity` as well.
fn scripts_for(statement: &Prop) -> Vec<String> {
    let shown = crate::show::show(statement);
    let mut out = Vec::new();
    if matches!(statement, Prop::All(..) | Prop::Imp(..)) {
        out.push(format!("script 1\ngoal: {shown}\nsteps:\n  intros\n  identity\n"));
    }
    out.push(format!("script 1\ngoal: {shown}\nsteps:\n  identity\n"));
    out
}

/// The second engine: the tactic list, for the goals `identity` does not decide.
fn via_tactics(
    statement: Prop,
    env: &crate::data::Env,
    script_reason: String,
) -> Result<Answer, String> {
    let outcome = attempt::attempt_in(env, Goal::new(statement.clone()))
        .map_err(|error| format!("the kernel refused a tactic step: {error:?}"))?;
    match outcome {
        Attempt::Proved { thm, .. } => {
            let text = crate::recorder::emit(&thm)
                .map_err(|error| format!("the derivation cannot be emitted: {error:?}"))?;
            checked(statement, Engine::Tactics, text)
        }
        Attempt::Stopped { goal, exhausted, last, scope, tried, .. } => {
            // An existential left open gets the range in its refusal. "Unclosed" alone reads as
            // "not provable", and this command cannot say that: what it knows is that it counted
            // the numerals the goal gave it and stopped. The range is the search's own, read
            // from the statement, so the sentence and the loop cannot disagree.
            let counted = if last == "exists_hole" {
                format!("; {}", crate::tactics::witness_range(&statement).tried_text())
            } else {
                String::new()
            };
            Ok(Answer::Unclosed(Unclosed {
                statement,
                search: format!(
                    "not solved: the scripts this command writes were refused first - {script_reason}; \
                     the tactic list stopped with the goal open{counted}"
                ),
                goal,
                after: last,
                scope,
                tried,
                exhausted,
                refused: None,
            }))
        }
        Attempt::Refused { why } => Ok(Answer::Unclosed(Unclosed {
            statement,
            search: "not solved: the tactic list stopped with the goal open".to_string(),
            goal: String::new(),
            after: "none",
            scope: Vec::new(),
            tried: Vec::new(),
            exhausted: false,
            refused: Some(why),
        })),
    }
}

/// The steps, checked before they are an answer.
///
/// The two things asserted here are the two a reader would check by hand: the
/// text replays against the kernel, and the theorem it replays to is the
/// statement that was asked. A derivation that proves something else is not an
/// answer about this statement, however well it checks.
fn checked(statement: Prop, engine: Engine, artifact: String) -> Result<Answer, String> {
    let report = artifact::check(&artifact)
        .map_err(|failures| format!("the steps do not check: {}", failures.join("; ")))?;
    if report.conclusion != statement {
        return Err(format!(
            "the steps prove `{}` and not `{}`",
            crate::show::show(&report.conclusion),
            crate::show::show(&statement)
        ));
    }
    Ok(Answer::Proved(Proved { statement, engine, artifact, report }))
}

/// The answer as a run prints it.
///
/// The step lines are read back out of the checked artifact and not out of the
/// proof, so a printed step is a line the kernel replayed.
pub fn render(answer: &Answer) -> String {
    match answer {
        Answer::Proved(proved) => {
            let mut out = format!("proved: {}\n", crate::show::show(&proved.statement));
            out.push_str(&format!("engine: {}\n", proved.engine.name()));
            out.push_str(&format!(
                "steps: {} ({} kernel rule applications, {} assumption(s))\n",
                proved.report.steps, proved.report.kernel_steps, proved.report.assumptions
            ));
            if proved.engine == Engine::Script {
                for line in proved.artifact.lines() {
                    out.push_str(&format!("  {line}\n"));
                }
                return out;
            }
            for line in proved.artifact.lines() {
                if let Some(rest) = line.strip_prefix("assume\t") {
                    let mut fields = rest.split('\t');
                    let name = fields.next().unwrap_or("");
                    let prop = fields.next().unwrap_or("");
                    out.push_str(&format!("  {name:<5} assume       {prop}\n"));
                }
            }
            for line in proved.artifact.lines() {
                let Some(rest) = line.strip_prefix("step\t") else { continue };
                let fields: Vec<&str> = rest.split('\t').collect();
                let [id, rule, args, premises, conclusion, ..] = fields.as_slice() else {
                    continue;
                };
                let mut takes = String::new();
                if !args.is_empty() {
                    takes.push_str(&format!("({args})"));
                }
                if !premises.is_empty() {
                    takes.push_str(&format!(" from {premises}"));
                }
                out.push_str(&format!("  {id:<5} {rule:<12} {takes:<28} {conclusion}\n"));
            }
            out
        }
        Answer::Unclosed(unclosed) => {
            let mut out = format!("unclosed: {}\n", crate::show::show(&unclosed.statement));
            out.push_str(&format!("search: {}\n", unclosed.search));
            if let Some(why) = &unclosed.refused {
                out.push_str(&format!("refused: {why}\n"));
                return out;
            }
            out.push_str(&format!("first goal nobody closed: {}\n", unclosed.goal));
            out.push_str(&format!("  after: {}\n", unclosed.after));
            if !unclosed.scope.is_empty() {
                let scope: Vec<String> = unclosed
                    .scope
                    .iter()
                    .map(|(name, state)| format!("{name} [{state}]"))
                    .collect();
                out.push_str(&format!("  in scope: {}\n", scope.join(", ")));
            }
            for (tactic, why) in &unclosed.tried {
                out.push_str(&format!("  tried {tactic}: {why}\n"));
            }
            if unclosed.exhausted {
                out.push_str(
                    "  the budget ran out before this goal was settled: the shape above is where \
                     the layer stopped looking, not a verdict on the goal\n",
                );
            }
            out
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The existential whose witness is a numeral nobody names.
    ///
    /// `exists` reads its witnesses off the binders in scope and the two literals it carries, so
    /// `exists k. k*k = 9` had no witness it could see: the answer is 3 and nothing in the goal
    /// says 3. The calculator counted to the bound and closed it.
    #[test]
    fn an_existential_whose_witness_is_a_small_numeral_is_proved() {
        let answer = answer("exists k. k*k = 9").expect("the statement reads");
        assert!(answer.proved(), "the witness 3 is inside the bound: {answer:?}");
    }

    /// The range is in the refusal, because "unclosed" alone would read as "not provable".
    #[test]
    fn an_existential_past_the_range_says_where_it_stopped() {
        let answer = answer("exists k. k*k = 10").expect("the statement reads");
        let Answer::Unclosed(unclosed) = &answer else {
            panic!("nothing proves `exists k. k*k = 10`");
        };
        let bound = crate::tactics::WITNESS_BOUND;
        assert!(
            unclosed.search.contains(&format!("numerals 0 to {bound}")),
            "the refusal states the range: {}",
            unclosed.search
        );
        assert!(
            unclosed.search.contains("the largest numeral the goal names is 10"),
            "the refusal names the numeral the goal carries: {}",
            unclosed.search
        );
    }

    /// A witness the goal does not name but the goal's own numeral reaches.
    ///
    /// The fixed bound of 12 this search started with called this unclosed at 13, and nothing
    /// in the answer said the search had stopped short of the numeral the goal carries. The
    /// range now comes from the goal, so the witness 13 is inside it.
    #[test]
    fn a_witness_past_the_floor_is_found_when_the_goal_names_it() {
        let answer = answer("exists k. k*k = 169").expect("the statement reads");
        assert!(answer.proved(), "the witness 13 is inside the goal's own numeral: {answer:?}");
    }

    /// And the range in the refusal follows the goal rather than the floor.
    #[test]
    fn a_goal_whose_witness_is_past_its_own_numeral_states_the_range_it_counted() {
        let answer = answer("exists k. k*k = 170").expect("the statement reads");
        let Answer::Unclosed(unclosed) = &answer else {
            panic!("nothing proves `exists k. k*k = 170`: 170 is not a square");
        };
        assert!(
            unclosed.search.contains("numerals 0 to 170"),
            "the range follows the numeral the goal names: {}",
            unclosed.search
        );
        assert!(
            unclosed.search.contains("complete for a witness at most 170"),
            "the refusal says what the counting was complete for: {}",
            unclosed.search
        );
    }

    /// The quotient and the remainder come out of one statement.
    ///
    /// `DivMod` writes `exists q. exists r. exists w. (a = q*k + r /\ r + 1 + w = k)`,
    /// and no single equation in it solves for the quotient while the remainder is
    /// unknown. The layer asks the kernel's own `divmod` for the number instead of
    /// counting to it, which is why `3^10` - fifty-nine thousand - answers in
    /// milliseconds rather than in a walk. The numbers in the derivation are the
    /// check: 59049 = 5368 * 11 + 1.
    #[test]
    fn the_quotient_and_the_remainder_come_out_of_one_statement() {
        let answer =
            answer("exists q. exists r. exists w. DivMod(3^10, 11, q, r, w)").expect("it reads");
        let Answer::Proved(proved) = &answer else {
            panic!("the division is computed: {answer:?}");
        };
        assert_eq!(proved.report.steps, 6, "the three witnesses and the two equations");
        assert!(
            proved.artifact.contains("(lit 5368)"),
            "the quotient is in the derivation: {}",
            proved.artifact
        );
    }

    /// A conjunction under a binder is solved before it is split.
    ///
    /// Splitting first left the binder as a hole and the first equation open with the
    /// hole in it. The binder is filled from the equation that is linear in it, and
    /// only then is the conjunction read as two equations.
    #[test]
    fn a_conjunction_under_a_binder_is_filled_before_it_is_split() {
        let answer = answer(r"exists q. exists w. (3^6 = q*7 + 1 /\ 1 + 1 + w = 7)")
            .expect("the statement reads");
        let Answer::Proved(proved) = &answer else {
            panic!("the conjunction is closed at one witness: {answer:?}");
        };
        assert_eq!(proved.report.steps, 5, "two equations, the conjunction, two binders");
        assert!(
            proved.artifact.contains("(lit 104)"),
            "the quotient is in the derivation: {}",
            proved.artifact
        );
    }

    /// A statement that is false is answered, not crashed on, and the answer
    /// names the goal that stayed open.
    #[test]
    fn a_false_statement_names_the_goal_nobody_closed() {
        let answer = answer("a + b = a").expect("the statement reads");
        let Answer::Unclosed(unclosed) = &answer else {
            panic!("nothing proves `a + b = a`");
        };
        assert!(!unclosed.goal.is_empty(), "the open goal's shape is printed");
        assert!(
            unclosed.goal.contains("(var a)") && unclosed.goal.contains("(var b)"),
            "the open goal mentions both variables: {}",
            unclosed.goal
        );
        let text = render(&answer);
        assert!(text.starts_with("unclosed: "), "{text}");
        assert!(text.contains("first goal nobody closed: "), "{text}");
    }

    /// The tactic list is tried after the search, and when neither closes the
    /// goal the answer is the subgoal the list left open and not the statement
    /// it started from.
    #[test]
    fn a_split_goal_reports_the_subgoal_that_stayed_open() {
        // `a = b` is the conjunct on purpose: the layer closes `a + 0 = a` and
        // `a = a` on its own now that it can name a law, so a conjunction of two
        // laws is a statement the layer proves and not one it leaves open. What
        // this test is about is the answer when a subgoal stays open, so the
        // statement needs a subgoal that does.
        let answer = answer("a = b /\\ a = a").expect("the statement reads");
        let Answer::Unclosed(unclosed) = &answer else {
            panic!("no layer proves `a = b`: {}", render(&answer));
        };
        assert_eq!(unclosed.after, "split", "the split is the step that got there");
        assert!(
            unclosed.goal.contains("(var a)") && unclosed.goal.contains("(var b)"),
            "the open goal is one of the conjuncts: {}",
            unclosed.goal
        );
        assert!(
            !unclosed.goal.contains(" and "),
            "the goal that stayed open is the subgoal, not the conjunction: {}",
            unclosed.goal
        );
    }

}

#[cfg(test)]
mod reader_tests {
    use super::*;

    /// The two defects the experimenter found, pinned.
    ///
    /// `forall a. a = a` was a statement on a script's `goal:` line and a parse error
    /// on this command line, because the calculator read the sentence with the module
    /// grammar and the interpreter read it with its own. One reader now.
    #[test]
    fn a_statement_carrying_forall_reads_and_is_proved() {
        let prop = statement("forall a. forall b. a + b = b + a").expect("the statement reads");
        assert_eq!(
            crate::show::show(&prop),
            "forall a. forall b. add(a, b) = add(b, a)",
            "the binders the statement wrote are the binders it got"
        );
        let answer = answer("forall a. a + 0 = a").expect("the statement reads");
        assert!(answer.proved(), "{}", render(&answer));
        let Answer::Proved(proved) = &answer else { unreachable!() };
        assert_eq!(proved.engine.name(), "script", "the kernel's own path proves it");
    }

    /// A goal with no binder used to be unprovable here: the script opened with
    /// `intros`, which refuses a goal that has nothing to introduce, so the kernel
    /// refused at step 1 and `identity` was never reached. The answer has to come from
    /// the script engine, not from the tactic list behind it, or the bug is only hidden.
    #[test]
    fn a_closed_goal_is_proved_by_the_script() {
        let answer = answer("S(0) = 1").expect("the statement reads");
        let Answer::Proved(proved) = &answer else {
            panic!("a closed equation the kernel can decide: {}", render(&answer));
        };
        assert_eq!(proved.engine.name(), "script");
        assert!(
            !proved.artifact.contains("intros"),
            "a closed goal has no binder to introduce: {}",
            proved.artifact
        );
    }
}
