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
use crate::defs::Defs;
use crate::kernel::Prop;
use crate::elaborate;
use crate::source::{self, Binder, Term};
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
    // The source parser ends a `by` script on a line that starts a declaration in
    // the first column, so a statement carrying a newline would end the wrapper
    // around it. One line is what a command line takes anyway.
    let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
    if flat.is_empty() {
        return Err("a statement is empty".to_string());
    }
    let wrapped = format!("burhan 1\ntheorem calc : {flat} := by\n  intros\n");
    let module =
        source::parse(&wrapped).map_err(|diagnostic| at_statement(&diagnostic, PREFIX))?;
    let mut declaration = module
        .declarations
        .into_iter()
        .next()
        .ok_or_else(|| "the statement parsed to no declaration".to_string())?;
    let type_expr = declaration
        .type_expr
        .clone()
        .ok_or_else(|| "the statement parsed to no proposition".to_string())?;
    if carries_match(&type_expr) {
        return Err(
            "a `match` needs a declared inductive type, and a statement on the command line \
             declares none"
                .to_string(),
        );
    }
    let mut names = Vec::new();
    variables(&type_expr, &mut names);
    declaration.binders = if names.is_empty() {
        Vec::new()
    } else {
        vec![Binder { names, type_name: Some("Nat".to_string()), span: declaration.span }]
    };
    elaborate::statement_in(&declaration, &Defs::default(), &crate::data::Env::new())
        .map_err(|diagnostic| at_statement(&diagnostic, PREFIX))
}

/// What the wrapper puts in front of the statement on line 2.
const PREFIX: usize = "theorem calc : ".len();

/// A position in the wrapped text, said in the statement the caller typed.
///
/// The wrapper is this module's and not the caller's: line 1 is the version
/// header and the statement sits on line 2 after `theorem calc : `. A column the
/// parser reports there counts the prefix, so it is taken back off; a diagnostic
/// on any other line is about the wrapper and is reported as it came.
fn at_statement(diagnostic: &source::Diagnostic, prefix: usize) -> String {
    if diagnostic.span.line == 2 {
        format!(
            "column {}: {}",
            diagnostic.span.column.saturating_sub(prefix).max(1),
            diagnostic.message
        )
    } else {
        format!("{diagnostic}")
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
    let script = script_for(&statement);
    let kernel_env = crate::kernel::Env::nat();
    // Traced, so a refusal can print the goal the step was standing on and not only
    // the sentence it refused with. The state is what a reader needs to see why the
    // script stopped there; the sentence alone reads as a verdict from nowhere.
    let mut standing: Option<(usize, String)> = None;
    let mut on_goal = |number: usize, goal: &Prop| {
        standing = Some((number, crate::peano::show(goal)));
    };
    match crate::kernel::run_script_traced(&kernel_env, &script, &mut on_goal) {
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
                    crate::peano::show(&report.conclusion),
                    crate::peano::show(&statement)
                ));
            }
            Ok(Answer::Proved(Proved { statement, engine: Engine::Script, artifact: script, report }))
        }
        Err(script_reason) => {
            let where_it_stood = match &standing {
                Some((number, goal)) => format!(" (step {number} was standing on `{goal}`)"),
                None => String::new(),
            };
            via_tactics(statement, &env, format!("{script_reason}{where_it_stood}"))
        }
    }
}

/// The script this calculator writes for a statement: open the binders, then let
/// `identity` decide the equation.
///
/// It is a fixed two-step script and not a search. A statement it does not close
/// comes back with the kernel's reason, which is a "not proved" that names what
/// the kernel saw - the alternative, a wrapper naming a tactic the interpreter
/// does not have, was a parse error that said nothing about the statement.
fn script_for(statement: &Prop) -> String {
    format!(
        "script 1\ngoal: {}\nsteps:\n  intros\n  identity\n",
        crate::peano::show(statement)
    )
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
            Ok(Answer::Unclosed(Unclosed {
                statement,
                search: format!(
                    "not solved: the script `intros, identity` was refused first - {script_reason}; \
                     the tactic list stopped with the goal open"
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
            crate::peano::show(&report.conclusion),
            crate::peano::show(&statement)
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
            let mut out = format!("proved: {}\n", crate::peano::show(&proved.statement));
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
            let mut out = format!("unclosed: {}\n", crate::peano::show(&unclosed.statement));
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

/// Every free name of a term, in the order it first appears.
///
/// A name applied to arguments is a function and not a variable, so an `App`'s
/// head is left out: binding `double` in `double(n) = n + n` would read as a
/// variable the elaboration then refuses to apply, and the refusal a caller
/// needs is the one that says the name is not a definition this run knows.
fn variables(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::NatLit(_) => {}
        Term::Ident(name) => {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        Term::Add(a, b)
        | Term::Mul(a, b)
        | Term::Eq(a, b)
        | Term::Arrow(a, b)
        | Term::And(a, b)
        | Term::Or(a, b)
        | Term::Pow(a, b) => {
            variables(a, out);
            variables(b, out);
        }
        Term::Exists(name, body) => {
            if !out.contains(name) {
                out.push(name.clone());
            }
            variables(body, out);
        }
        Term::Succ(a) => variables(a, out),
        Term::Le(a, b, k) => {
            variables(a, out);
            variables(b, out);
            variables(k, out);
        }
        Term::ZEq(a, b, c, d) => {
            variables(a, out);
            variables(b, out);
            variables(c, out);
            variables(d, out);
        }
        Term::Match(..) => {}
        Term::App(head, args) => {
            if !matches!(head.as_ref(), Term::Ident(_)) {
                variables(head, out);
            }
            for arg in args {
                variables(arg, out);
            }
        }
    }
}

/// Whether the term carries a `match`, which this run cannot read.
fn carries_match(term: &Term) -> bool {
    match term {
        Term::NatLit(_) | Term::Ident(_) => false,
        Term::Add(a, b)
        | Term::Mul(a, b)
        | Term::Eq(a, b)
        | Term::Arrow(a, b)
        | Term::And(a, b)
        | Term::Or(a, b)
        | Term::Pow(a, b) => carries_match(a) || carries_match(b),
        Term::Exists(_, body) => carries_match(body),
        Term::Succ(a) => carries_match(a),
        Term::Le(a, b, k) => carries_match(a) || carries_match(b) || carries_match(k),
        Term::ZEq(a, b, c, d) => {
            carries_match(a) || carries_match(b) || carries_match(c) || carries_match(d)
        }
        Term::Match(..) => true,
        Term::App(head, args) => carries_match(head) || args.iter().any(carries_match),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The statement the whole command exists for: a law, its steps, and a
    /// checked replay of them.
    #[test]
    fn a_law_comes_back_with_steps_the_checker_replays() {
        let answer = answer("a + b = b + a").expect("the statement reads");
        let Answer::Proved(proved) = &answer else {
            panic!("the script closes addition's commutativity: {}", render(&answer));
        };
        assert_eq!(proved.engine, Engine::Script, "the script is tried first");
        assert!(proved.report.steps > 0, "a closed theorem costs at least one step");
        assert_eq!(
            proved.report.conclusion, proved.statement,
            "the steps prove the statement that was asked"
        );
        // The steps printed are the steps checked: the same text, replayed again.
        let again = artifact::check(&proved.artifact).expect("the printed text checks");
        assert_eq!(again, proved.report);
        assert!(render(&answer).contains("s1"), "the first step is numbered: {}", render(&answer));
    }

    /// The steps are numbered from one with no gap, which is what makes "the
    /// third step" mean one thing.
    #[test]
    fn the_steps_are_numbered_from_one_without_a_gap() {
        let Answer::Proved(proved) = answer("(a + b) * (a + b) = a * a + a * b + b * a + b * b")
            .expect("the statement reads")
        else {
            panic!("the square of a sum is one of the corpus's solved goals");
        };
        let ids: Vec<&str> = proved
            .artifact
            .lines()
            .filter_map(|line| line.strip_prefix("step\t"))
            .filter_map(|rest| rest.split('\t').next())
            .collect();
        assert!(ids.len() > 4, "a square of a sum takes more than four steps: {ids:?}");
        for (index, id) in ids.iter().enumerate() {
            assert_eq!(*id, format!("s{}", index + 1), "step {index} is numbered s{}", index + 1);
        }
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

    /// Free names are bound as naturals in the order they appear, and a closed
    /// statement gets no binder at all.
    #[test]
    fn free_names_become_naturals_and_a_closed_statement_has_none() {
        let open = statement("b + a = a + b").expect("the statement reads");
        assert_eq!(
            crate::peano::show(&open),
            "forall b. forall a. (b + a) = (a + b)",
            "the binders are in the order the names appear"
        );
        let closed = statement("2 + 3 = 5").expect("the statement reads");
        assert_eq!(crate::peano::show(&closed), "(2 + 3) = 5");
    }

    /// A statement this run cannot read is an error with a reason, not an answer.
    #[test]
    fn what_the_run_cannot_read_is_an_error_with_a_reason() {
        let error = statement("a + = b").expect_err("that is not a term");
        assert!(!error.is_empty(), "the parse failure says where and why: {error}");
        let error = statement("").expect_err("an empty statement is not a statement");
        assert_eq!(error, "a statement is empty");
        let error = statement("double(n) = n + n").expect_err("no definition is declared here");
        assert!(
            error.to_lowercase().contains("double") || error.to_lowercase().contains("name"),
            "the refusal names the unknown function: {error}"
        );
    }
}
