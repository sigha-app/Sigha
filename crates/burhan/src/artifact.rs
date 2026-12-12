//! A proof artifact: a kernel derivation written down, replayed by the kernel.
//!
//! An artifact is not a proof search and not a source file. It is the derivation
//! itself: one line per kernel step, in dependency order, each naming the rule it
//! used, the terms the rule was applied at, the steps it took as premises, and the
//! conclusion it produced. Nothing here decides whether a step is allowed; the
//! kernel does, because `apply` calls the kernel's own rule function and compares
//! what came back with what the artifact claimed. A checker that re-implements the
//! rules would be a second implementation that can disagree with the first.
//!
//! Terms and propositions are written as S-expressions - `(+ a b)`, `(<= a b k)`,
//! `(all x (= x x))` - so the encoding is canonical, prefix, and needs no
//! precedence: one artifact has one spelling, and a term printed by `show_term`
//! parses back to the same term.
//!
//! Two limits are written down here rather than hidden:
//!
//! - **stopgap: a `use`-scan can be evaded; the crate boundary is the fix.** The
//!   checker must not depend on anything that builds a proof for a program, and
//!   the test at the bottom of this module scans this file's `use` lines for
//!   `prove` and `tactics`. A path written in full, or a re-export, walks past
//!   that scan. The real boundary is a `burhan-kernel` crate that the checker
//!   depends on and the prover does not, and that split is a separate item.
//! - the artifact declares its **assumptions**: the axioms and rules the proof
//!   rests on are named in the header with their statements, and a step that uses
//!   an assumption the header does not declare is refused, as is a declared
//!   assumption no step uses. "Valid" and "valid if you accept these" are
//!   different sentences and only the second one is true.

use crate::kernel::{self, Error, Expr, Op, Prop, Thm};

/// One kernel rule as an artifact names it: the name, how many term-or-prop
/// arguments it takes, and how many premises.
pub struct Rule {
    pub name: &'static str,
    pub args: usize,
    /// `usize::MAX` when the rule takes as many premises as the term it
    /// eliminates needs, which is what an induction over an inductive type does.
    pub premises: usize,
    /// The rule reads the inductive environment, so an artifact that carries no
    /// environment cannot state a step for it. The checker says so instead of
    /// pretending the rule is not there.
    pub needs_env: bool,
}

/// The 45 rules of the kernel, by the names `kernel.rs` gives them.
///
/// This is the coverage claim as a table: `RULES.len()` is 45, every name in it is
/// a `pub fn` in `kernel.rs`, and `apply` has an arm for each. The test at the
/// bottom applies every one of them and fails if any arm is missing.
pub const RULES: &[Rule] = &[
    Rule { name: "assume", args: 1, premises: 0, needs_env: false },
    Rule { name: "refl", args: 1, premises: 0, needs_env: false },
    Rule { name: "sym", args: 0, premises: 1, needs_env: false },
    Rule { name: "trans", args: 0, premises: 2, needs_env: false },
    Rule { name: "add_congr", args: 0, premises: 2, needs_env: false },
    Rule { name: "mul_congr", args: 0, premises: 2, needs_env: false },
    Rule { name: "all_elim", args: 1, premises: 1, needs_env: false },
    Rule { name: "all_intro", args: 1, premises: 1, needs_env: false },
    Rule { name: "induction", args: 2, premises: 2, needs_env: false },
    Rule { name: "imp_intro", args: 1, premises: 1, needs_env: false },
    Rule { name: "imp_elim", args: 0, premises: 2, needs_env: false },
    Rule { name: "or_intro_left", args: 1, premises: 1, needs_env: false },
    Rule { name: "or_intro_right", args: 1, premises: 1, needs_env: false },
    Rule { name: "or_elim", args: 0, premises: 3, needs_env: false },
    Rule { name: "and_intro", args: 0, premises: 2, needs_env: false },
    Rule { name: "and_elim_left", args: 0, premises: 1, needs_env: false },
    Rule { name: "and_elim_right", args: 0, premises: 1, needs_env: false },
    Rule { name: "false_elim", args: 1, premises: 1, needs_env: false },
    Rule { name: "exists_intro", args: 3, premises: 1, needs_env: false },
    Rule { name: "exists_elim", args: 1, premises: 2, needs_env: false },
    Rule { name: "zero_add_ax", args: 1, premises: 0, needs_env: false },
    Rule { name: "succ_add_ax", args: 2, premises: 0, needs_env: false },
    Rule { name: "zero_mul_ax", args: 1, premises: 0, needs_env: false },
    Rule { name: "succ_mul_ax", args: 2, premises: 0, needs_env: false },
    Rule { name: "succ_congr", args: 0, premises: 1, needs_env: false },
    Rule { name: "succ_lit", args: 1, premises: 0, needs_env: false },
    Rule { name: "succ_inj", args: 0, premises: 1, needs_env: false },
    Rule { name: "succ_ne_zero", args: 0, premises: 1, needs_env: false },
    Rule { name: "lit_ne", args: 0, premises: 1, needs_env: false },
    Rule { name: "pow_zero", args: 1, premises: 0, needs_env: false },
    Rule { name: "pow_succ", args: 0, premises: 2, needs_env: false },
    Rule { name: "pow_zero_inv", args: 0, premises: 1, needs_env: false },
    Rule { name: "pow_succ_inv", args: 0, premises: 1, needs_env: false },
    Rule { name: "pow_congr", args: 0, premises: 2, needs_env: false },
    Rule { name: "le_intro", args: 3, premises: 1, needs_env: false },
    Rule { name: "le_elim", args: 0, premises: 1, needs_env: false },
    Rule { name: "divmod_intro", args: 5, premises: 2, needs_env: false },
    Rule { name: "divmod_eq", args: 0, premises: 1, needs_env: false },
    Rule { name: "divmod_lt", args: 0, premises: 1, needs_env: false },
    Rule { name: "ceil_intro", args: 4, premises: 3, needs_env: false },
    Rule { name: "ceil_up", args: 0, premises: 1, needs_env: false },
    Rule { name: "ceil_down", args: 0, premises: 1, needs_env: false },
    Rule { name: "z_intro", args: 4, premises: 1, needs_env: false },
    Rule { name: "z_elim", args: 0, premises: 1, needs_env: false },
    Rule { name: "eval_lit", args: 3, premises: 0, needs_env: false },
    // The two rules the inductive types added. `convert` takes the two terms it
    // says are equal; `induction_on` takes the inductive's name, the variable it
    // inducts on, the proposition, and one premise per constructor - as many as
    // the type has, which is why its premise count is open.
    Rule { name: "convert", args: 2, premises: 0, needs_env: true },
    Rule { name: "induction_on", args: 3, premises: usize::MAX, needs_env: true },
];

/// The rule of `RULES` with this name, if there is one.
pub fn rule_named(name: &str) -> Option<&'static Rule> {
    RULES.iter().find(|r| r.name == name)
}

/// One step of an artifact: the rule, the arguments it was applied at, and the
/// premises it took.
///
/// The conclusion is not an input. It is what the kernel returns, and the caller
/// compares it with what the artifact claims; a rule that silently produced
/// something else would be a rule the artifact lied about.
pub fn apply(rule: &str, args: &[String], premises: &[Thm]) -> Result<Thm, String> {
    let spec = match rule_named(rule) {
        Some(spec) => spec,
        None => {
            return Err(format!(
                "artifact: `{rule}` is not a rule of the kernel"
            ))
        }
    };
    if spec.needs_env {
        return Err(format!(
            "artifact: `{rule}` reads the inductive environment, and an artifact that carries no environment cannot state a step for it"
        ));
    }
    if args.len() != spec.args {
        return Err(format!(
            "artifact: `{rule}` takes {} argument(s) and the step gives {}",
            spec.args,
            args.len()
        ));
    }
    if spec.premises != usize::MAX && premises.len() != spec.premises {
        return Err(format!(
            "artifact: `{rule}` takes {} premise(s) and the step gives {}",
            spec.premises,
            premises.len()
        ));
    }
    // A kernel refusal is not a shape problem in the artifact; it is the kernel
    // saying this step is not that rule's step. Both are reported with the step.
    fn refused(e: Error) -> String {
        format!("the kernel refused the step: {e:?}")
    }
    let term = |i: usize| parse_term(&args[i]);
    let prop = |i: usize| parse_prop(&args[i]);
    let name = |i: usize| -> Result<String, String> { Ok(args[i].clone()) };
    let num = |i: usize| {
        args[i]
            .parse::<u128>()
            .map_err(|_| format!("artifact: `{}` is not a numeral", args[i]))
    };
    match rule {
        "assume" => kernel::assume(prop(0)?).map_err(refused),
        "refl" => kernel::refl(&term(0)?).map_err(refused),
        "sym" => kernel::sym(&premises[0]).map_err(refused),
        "trans" => kernel::trans(&premises[0], &premises[1]).map_err(refused),
        "add_congr" => kernel::add_congr(&premises[0], &premises[1]).map_err(refused),
        "mul_congr" => kernel::mul_congr(&premises[0], &premises[1]).map_err(refused),
        "all_elim" => kernel::all_elim(&premises[0], &term(0)?).map_err(refused),
        "all_intro" => kernel::all_intro(&name(0)?, &premises[0]).map_err(refused),
        "induction" => kernel::induction(&name(0)?, &prop(1)?, &premises[0], &premises[1]).map_err(refused),
        "imp_intro" => kernel::imp_intro(&prop(0)?, &premises[0]).map_err(refused),
        "imp_elim" => kernel::imp_elim(&premises[0], &premises[1]).map_err(refused),
        "or_intro_left" => kernel::or_intro_left(&premises[0], &prop(0)?).map_err(refused),
        "or_intro_right" => kernel::or_intro_right(&prop(0)?, &premises[0]).map_err(refused),
        "or_elim" => kernel::or_elim(&premises[0], &premises[1], &premises[2]).map_err(refused),
        "and_intro" => kernel::and_intro(&premises[0], &premises[1]).map_err(refused),
        "and_elim_left" => kernel::and_elim_left(&premises[0]).map_err(refused),
        "and_elim_right" => kernel::and_elim_right(&premises[0]).map_err(refused),
        "false_elim" => kernel::false_elim(&premises[0], &prop(0)?).map_err(refused),
        "exists_intro" => kernel::exists_intro(&prop(0)?, &name(1)?, &term(2)?, &premises[0]).map_err(refused),
        "exists_elim" => kernel::exists_elim(&premises[0], &name(0)?, &premises[1]).map_err(refused),
        "zero_add_ax" => kernel::zero_add_ax(&term(0)?).map_err(refused),
        "succ_add_ax" => kernel::succ_add_ax(&term(0)?, &term(1)?).map_err(refused),
        "zero_mul_ax" => kernel::zero_mul_ax(&term(0)?).map_err(refused),
        "succ_mul_ax" => kernel::succ_mul_ax(&term(0)?, &term(1)?).map_err(refused),
        "succ_congr" => kernel::succ_congr(&premises[0]).map_err(refused),
        "succ_lit" => kernel::succ_lit(num(0)?).map_err(refused),
        "succ_inj" => kernel::succ_inj(&premises[0]).map_err(refused),
        "succ_ne_zero" => kernel::succ_ne_zero(&premises[0]).map_err(refused),
        "lit_ne" => kernel::lit_ne(&premises[0]).map_err(refused),
        "pow_zero" => kernel::pow_zero(&term(0)?).map_err(refused),
        "pow_succ" => kernel::pow_succ(&premises[0], &premises[1]).map_err(refused),
        "pow_zero_inv" => kernel::pow_zero_inv(&premises[0]).map_err(refused),
        "pow_succ_inv" => kernel::pow_succ_inv(&premises[0]).map_err(refused),
        "pow_congr" => kernel::pow_congr(&premises[0], &premises[1]).map_err(refused),
        "le_intro" => kernel::le_intro(&term(0)?, &term(1)?, &term(2)?, &premises[0]).map_err(refused),
        "le_elim" => kernel::le_elim(&premises[0]).map_err(refused),
        "divmod_intro" => kernel::divmod_intro(
            &term(0)?, &term(1)?, &term(2)?, &term(3)?, &term(4)?, &premises[0], &premises[1],
        )
        .map_err(refused),
        "divmod_eq" => kernel::divmod_eq(&premises[0]).map_err(refused),
        "divmod_lt" => kernel::divmod_lt(&premises[0]).map_err(refused),
        "ceil_intro" => kernel::ceil_intro(
            &term(0)?, &term(1)?, &term(2)?, &term(3)?, &premises[0], &premises[1], &premises[2],
        )
        .map_err(refused),
        "ceil_up" => kernel::ceil_up(&premises[0]).map_err(refused),
        "ceil_down" => kernel::ceil_down(&premises[0]).map_err(refused),
        "z_intro" => kernel::z_intro(&term(0)?, &term(1)?, &term(2)?, &term(3)?, &premises[0]).map_err(refused),
        "z_elim" => kernel::z_elim(&premises[0]).map_err(refused),
        "eval_lit" => {
            let op = match args[0].as_str() {
                "add" => Op::Add,
                "mul" => Op::Mul,
                other => {
                    return Err(format!(
                        "artifact: `{other}` is not an operation, and the two are add and mul"
                    ))
                }
            };
            kernel::eval_lit(op, num(1)?, num(2)?).map_err(refused)
        }
        other => Err(format!("artifact: `{other}` has no arm")),
    }
}

/// The one version line an artifact starts with.
pub const VERSION: &str = "burhan-artifact 1";

/// What a checked artifact says: how many steps, how many assumptions it declared,
/// and the proposition it proved.
#[derive(Debug, Clone, PartialEq)]
pub struct Report {
    pub steps: usize,
    pub assumptions: usize,
    pub conclusion: Prop,
}

/// The text of an artifact, one line per item, tab-separated:
///
/// ```text
/// burhan-artifact 1
/// assume<TAB>h<TAB>(= (var a) (var b))
/// step<TAB>s1<TAB>refl<TAB>(var a)<TAB><TAB>(= (var a) (var a))
/// theorem<TAB>s1<TAB>(= (var a) (var a))
/// ```
///
/// A `step` line is `step`, its id, the rule, the rule's arguments separated by
/// `;`, the ids of its premises separated by `,`, and the conclusion it claims.
/// The conclusion is a claim and not an input: the kernel produces the real one
/// and the two have to be the same.
///
/// Nine things are refused, and each of them has a test that breaks it:
///
/// 1. a header that is not the version line;
/// 2. a rule name that is not one of the 45;
/// 3. the wrong number of arguments or premises for the rule;
/// 4. a conclusion the kernel did not produce;
/// 5. a premise that names no earlier step (missing, forward, or itself);
/// 6. the same premise twice;
/// 7. a step nothing uses;
/// 8. a theorem whose statement is not the conclusion it names;
/// 9. an assumption a step uses but the header does not declare, and a declared
///    assumption no step uses.
pub fn check(text: &str) -> Result<Report, Vec<String>> {
    let mut failures: Vec<String> = Vec::new();
    let mut assumptions: Vec<(String, Prop)> = Vec::new();
    let mut steps: Vec<(String, Thm)> = Vec::new();
    let mut used_assumptions: Vec<String> = Vec::new();
    let mut used_steps: Vec<String> = Vec::new();
    let mut theorem: Option<(String, Prop)> = None;
    let mut seen_header = false;

    for (index, raw) in text.lines().enumerate() {
        let line = index + 1;
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        if !seen_header {
            if trimmed == VERSION {
                seen_header = true;
            } else {
                failures.push(format!(
                    "line {line}: the first line is `{VERSION}` and this one is `{trimmed}`"
                ));
                seen_header = true;
            }
            continue;
        }
        let fields: Vec<&str> = trimmed.split('\t').collect();
        match fields[0] {
            "assume" => {
                if fields.len() != 3 {
                    failures.push(format!(
                        "line {line}: an assumption is `assume<TAB>name<TAB>statement` and this line has {} field(s)",
                        fields.len()
                    ));
                    continue;
                }
                let name = fields[1].to_string();
                if assumptions.iter().any(|(other, _)| *other == name) {
                    failures.push(format!("line {line}: the assumption `{name}` is declared twice"));
                    continue;
                }
                match parse_prop(fields[2]) {
                    Ok(prop) => assumptions.push((name, prop)),
                    Err(e) => failures.push(format!("line {line}: {e}")),
                }
            }
            "step" => {
                if fields.len() != 6 {
                    failures.push(format!(
                        "line {line}: a step is `step<TAB>id<TAB>rule<TAB>args<TAB>premises<TAB>conclusion` and this line has {} field(s)",
                        fields.len()
                    ));
                    continue;
                }
                let id = fields[1].to_string();
                if steps.iter().any(|(other, _)| *other == id) {
                    failures.push(format!("line {line}: the step id `{id}` is used twice"));
                    continue;
                }
                if theorem.is_some() {
                    failures.push(format!("line {line}: a step comes after the theorem line"));
                    continue;
                }
                let rule = fields[2];
                let args: Vec<String> = if fields[3].is_empty() {
                    Vec::new()
                } else {
                    fields[3].split(';').map(|a| a.to_string()).collect()
                };
                let premise_ids: Vec<String> = if fields[4].is_empty() {
                    Vec::new()
                } else {
                    fields[4].split(',').map(|a| a.to_string()).collect()
                };
                let mut premises: Vec<Thm> = Vec::new();
                let mut ok = true;
                for (position, premise) in premise_ids.iter().enumerate() {
                    if premise_ids[..position].contains(premise) {
                        failures.push(format!(
                            "line {line}: the step `{id}` takes `{premise}` as a premise twice"
                        ));
                        ok = false;
                        continue;
                    }
                    match steps.iter().rev().find(|(other, _)| other == premise) {
                        Some((_, thm)) => premises.push(thm.clone()),
                        None => {
                            failures.push(format!(
                                "line {line}: the step `{id}` takes `{premise}` as a premise and no earlier step has that id"
                            ));
                            ok = false;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                if rule == "assume" {
                    let name = match args.first() {
                        Some(name) => name.clone(),
                        None => {
                            failures.push(format!(
                                "line {line}: an `assume` step names the assumption it uses and this one names none"
                            ));
                            continue;
                        }
                    };
                    match assumptions.iter().find(|(other, _)| *other == name) {
                        Some((_, prop)) => {
                            let thm = match kernel::assume(prop.clone()) {
                                Ok(thm) => thm,
                                Err(e) => {
                                    failures.push(format!(
                                        "line {line}: the kernel refused the step: {e:?}"
                                    ));
                                    continue;
                                }
                            };
                            match parse_prop(fields[5]) {
                                Ok(claimed) if claimed == *prop => {
                                    used_assumptions.push(name);
                                    steps.push((id, thm));
                                }
                                Ok(claimed) => failures.push(format!(
                                    "line {line}: the step `{id}` assumes `{}` and the header declares `{}` for `{name}`",
                                    show_prop(&claimed),
                                    show_prop(prop)
                                )),
                                Err(e) => failures.push(format!("line {line}: {e}")),
                            }
                        }
                        None => failures.push(format!(
                            "line {line}: the step `{id}` uses the assumption `{name}` and the header does not declare it"
                        )),
                    }
                    continue;
                }
                let produced = match apply(rule, &args, &premises) {
                    Ok(thm) => thm,
                    Err(e) => {
                        failures.push(format!("line {line}: the step `{id}`: {e}"));
                        continue;
                    }
                };
                let claimed = match parse_prop(fields[5]) {
                    Ok(prop) => prop,
                    Err(e) => {
                        failures.push(format!("line {line}: {e}"));
                        continue;
                    }
                };
                if *produced.concl() != claimed {
                    failures.push(format!(
                        "line {line}: the step `{id}` claims `{}` and the kernel produced `{}`",
                        show_prop(&claimed),
                        show_prop(produced.concl())
                    ));
                    continue;
                }
                for premise in &premise_ids {
                    if !used_steps.contains(premise) {
                        used_steps.push(premise.clone());
                    }
                }
                steps.push((id, produced));
            }
            "theorem" => {
                if fields.len() != 3 {
                    failures.push(format!(
                        "line {line}: a theorem is `theorem<TAB>id<TAB>statement` and this line has {} field(s)",
                        fields.len()
                    ));
                    continue;
                }
                if theorem.is_some() {
                    failures.push(format!("line {line}: the artifact declares a second theorem"));
                    continue;
                }
                match parse_prop(fields[2]) {
                    Ok(prop) => theorem = Some((fields[1].to_string(), prop)),
                    Err(e) => failures.push(format!("line {line}: {e}")),
                }
            }
            other => failures.push(format!(
                "line {line}: `{other}` is not `assume`, `step` or `theorem`"
            )),
        }
    }

    if !seen_header && failures.is_empty() {
        failures.push("the artifact is empty and there is nothing to check".to_string());
    }

    let conclusion = match &theorem {
        Some((id, statement)) => match steps.iter().find(|(other, _)| other == id) {
            Some((_, thm)) if thm.concl() == statement => {
                used_steps.push(id.clone());
                statement.clone()
            }
            Some((_, thm)) => {
                failures.push(format!(
                    "the theorem `{id}` is stated `{}` and the step concludes `{}`",
                    show_prop(statement),
                    show_prop(thm.concl())
                ));
                statement.clone()
            }
            None => {
                failures.push(format!(
                    "the theorem names the step `{id}` and no step has that id"
                ));
                statement.clone()
            }
        },
        None => {
            failures.push("the artifact declares no theorem, so it proves nothing".to_string());
            Prop::False
        }
    };

    for (id, _) in &steps {
        if !used_steps.contains(id) {
            failures.push(format!(
                "the step `{id}` is used by nothing: a step no later step and no theorem takes is a step the artifact did not need"
            ));
        }
    }
    for (name, _) in &assumptions {
        if !used_assumptions.contains(name) {
            failures.push(format!(
                "the assumption `{name}` is declared and no step uses it: a declaration nothing rests on asks the reader to accept a rule the proof did not need"
            ));
        }
    }

    if failures.is_empty() {
        Ok(Report {
            steps: steps.len(),
            assumptions: assumptions.len(),
            conclusion,
        })
    } else {
        Err(failures)
    }
}

/// A parsed S-expression: an atom, or a list of them.
#[derive(Debug, Clone, PartialEq)]
enum Node {
    Atom(String),
    List(Vec<Node>),
}

fn parse_node(text: &str) -> Result<Node, String> {
    let mut stack: Vec<Vec<Node>> = vec![Vec::new()];
    let mut atom = String::new();
    fn flush(atom: &mut String, stack: &mut Vec<Vec<Node>>) {
        if !atom.is_empty() {
            let done = std::mem::take(atom);
            if let Some(top) = stack.last_mut() {
                top.push(Node::Atom(done));
            }
        }
    }
    for ch in text.chars() {
        match ch {
            '(' => {
                flush(&mut atom, &mut stack);
                stack.push(Vec::new());
            }
            ')' => {
                flush(&mut atom, &mut stack);
                let done = stack
                    .pop()
                    .ok_or_else(|| "artifact: unbalanced `)`".to_string())?;
                match stack.last_mut() {
                    Some(top) => top.push(Node::List(done)),
                    None => return Err("artifact: a term closes too often".to_string()),
                }
            }
            c if c.is_whitespace() => flush(&mut atom, &mut stack),
            c => atom.push(c),
        }
    }
    flush(&mut atom, &mut stack);
    if stack.len() != 1 {
        return Err("artifact: a term does not close".to_string());
    }
    let mut top = stack.pop().expect("the stack has a root");
    if top.len() != 1 {
        return Err(format!(
            "artifact: `{text}` is {} expressions and a field is one",
            top.len()
        ));
    }
    Ok(top.pop().expect("one node"))
}

/// `(var a)`, `(lit 5)`, `(s x)`, `(+ a b)`, `(* a b)`, `(app f a b)`.
fn as_term(node: &Node) -> Result<Expr, String> {
    let list = match node {
        Node::List(items) => items,
        Node::Atom(a) => {
            return Err(format!(
                "artifact: `{a}` is a bare atom and a term is a list"
            ))
        }
    };
    let head = match list.first() {
        Some(Node::Atom(h)) => h.clone(),
        _ => return Err("artifact: a term has no head".to_string()),
    };
    let rest = &list[1..];
    match (head.as_str(), rest.len()) {
        ("var", 1) => match &rest[0] {
            Node::Atom(name) => Ok(Expr::Var(name.clone())),
            _ => Err("artifact: a variable name is an atom".to_string()),
        },
        ("lit", 1) => match &rest[0] {
            Node::Atom(n) => Ok(Expr::lit(
                n.parse::<u128>()
                    .map_err(|_| format!("artifact: `{n}` is not a numeral"))?,
            )),
            _ => Err("artifact: a literal is an atom".to_string()),
        },
        ("s", 1) => Ok(Expr::Succ(Box::new(as_term(&rest[0])?))),
        ("+", 2) => Ok(as_term(&rest[0])? + as_term(&rest[1])?),
        ("*", 2) => Ok(as_term(&rest[0])? * as_term(&rest[1])?),
        ("sym", n) if n >= 1 => {
            let name = match &rest[0] {
                Node::Atom(name) => name.clone(),
                _ => return Err("artifact: a constructor is named by an atom".to_string()),
            };
            let mut args = Vec::new();
            for item in &rest[1..] {
                args.push(as_term(item)?);
            }
            Ok(Expr::Sym(name, args))
        }
        ("app", n) if n >= 1 => {
            let name = match &rest[0] {
                Node::Atom(name) => name.clone(),
                _ => {
                    return Err("artifact: an application names a definition".to_string())
                }
            };
            let mut args = Vec::new();
            for item in &rest[1..] {
                args.push(as_term(item)?);
            }
            Ok(Expr::App(name, args))
        }
        _ => Err(format!(
            "artifact: `{head}` with {} argument(s) is not a term",
            rest.len()
        )),
    }
}

/// The propositions, as S-expressions: `(= a b)`, `(<= a b k)`, `(divmod a k q r w)`,
/// `(ceil a k c e u d)`, `(zeq a b c d)`, `(pow a b c)`, `(imp p q)`, `(or p q)`,
/// `(and p q)`, `(all x p)`, `(exists x p)`, `false`.
fn as_prop(node: &Node) -> Result<Prop, String> {
    let list = match node {
        Node::List(items) => items,
        Node::Atom(a) if a == "false" => return Ok(Prop::False),
        Node::Atom(a) => {
            return Err(format!(
                "artifact: `{a}` is a bare atom and a proposition is a list"
            ))
        }
    };
    let head = match list.first() {
        Some(Node::Atom(h)) => h.clone(),
        _ => return Err("artifact: a proposition has no head".to_string()),
    };
    let rest = &list[1..];
    match (head.as_str(), rest.len()) {
        ("=", 2) => Ok(Prop::Eq(as_term(&rest[0])?, as_term(&rest[1])?)),
        ("<=", 3) => Ok(Prop::Le(
            as_term(&rest[0])?,
            as_term(&rest[1])?,
            as_term(&rest[2])?,
        )),
        ("divmod", 5) => Ok(Prop::DivMod(
            as_term(&rest[0])?,
            as_term(&rest[1])?,
            as_term(&rest[2])?,
            as_term(&rest[3])?,
            as_term(&rest[4])?,
        )),
        ("ceil", 6) => Ok(Prop::Ceil(
            as_term(&rest[0])?,
            as_term(&rest[1])?,
            as_term(&rest[2])?,
            as_term(&rest[3])?,
            as_term(&rest[4])?,
            as_term(&rest[5])?,
        )),
        ("zeq", 4) => Ok(Prop::ZEq(
            as_term(&rest[0])?,
            as_term(&rest[1])?,
            as_term(&rest[2])?,
            as_term(&rest[3])?,
        )),
        ("pow", 3) => Ok(Prop::Pow(
            as_term(&rest[0])?,
            as_term(&rest[1])?,
            as_term(&rest[2])?,
        )),
        ("imp", 2) => Ok(Prop::Imp(
            Box::new(as_prop(&rest[0])?),
            Box::new(as_prop(&rest[1])?),
        )),
        ("or", 2) => Ok(Prop::Or(
            Box::new(as_prop(&rest[0])?),
            Box::new(as_prop(&rest[1])?),
        )),
        ("and", 2) => Ok(Prop::And(
            Box::new(as_prop(&rest[0])?),
            Box::new(as_prop(&rest[1])?),
        )),
        ("all", 2) | ("exists", 2) => {
            let name = match &rest[0] {
                Node::Atom(name) => name.clone(),
                _ => return Err("artifact: a binder names an atom".to_string()),
            };
            let body = Box::new(as_prop(&rest[1])?);
            Ok(if head == "all" {
                Prop::All(name, body)
            } else {
                Prop::Exists(name, body)
            })
        }
        _ => Err(format!(
            "artifact: `{head}` with {} argument(s) is not a proposition",
            rest.len()
        )),
    }
}

/// A term, as the one S-expression an artifact writes.
pub fn show_term(e: &Expr) -> String {
    match e {
        Expr::Var(name) => format!("(var {name})"),
        Expr::Lit(n) => format!("(lit {n})"),
        Expr::Succ(inner) => format!("(s {})", show_term(inner)),
        Expr::Add(a, b) => format!("(+ {} {})", show_term(a), show_term(b)),
        Expr::Mul(a, b) => format!("(* {} {})", show_term(a), show_term(b)),
        Expr::Sym(name, args) => {
            let mut out = format!("(sym {name}");
            for a in args {
                out.push(' ');
                out.push_str(&show_term(a));
            }
            out.push(')');
            out
        }
        Expr::App(name, args) => {
            let mut out = format!("(app {name}");
            for a in args {
                out.push(' ');
                out.push_str(&show_term(a));
            }
            out.push(')');
            out
        }
    }
}

/// A proposition, as the one S-expression an artifact writes.
pub fn show_prop(p: &Prop) -> String {
    match p {
        Prop::Eq(a, b) => format!("(= {} {})", show_term(a), show_term(b)),
        Prop::Le(a, b, k) => format!("(<= {} {} {})", show_term(a), show_term(b), show_term(k)),
        Prop::DivMod(a, k, q, r, w) => format!(
            "(divmod {} {} {} {} {})",
            show_term(a),
            show_term(k),
            show_term(q),
            show_term(r),
            show_term(w)
        ),
        Prop::Ceil(a, k, c, e, u, d) => format!(
            "(ceil {} {} {} {} {} {})",
            show_term(a),
            show_term(k),
            show_term(c),
            show_term(e),
            show_term(u),
            show_term(d)
        ),
        Prop::ZEq(a, b, c, d) => format!(
            "(zeq {} {} {} {})",
            show_term(a),
            show_term(b),
            show_term(c),
            show_term(d)
        ),
        Prop::Pow(a, b, c) => format!("(pow {} {} {})", show_term(a), show_term(b), show_term(c)),
        Prop::Imp(p, q) => format!("(imp {} {})", show_prop(p), show_prop(q)),
        Prop::Or(p, q) => format!("(or {} {})", show_prop(p), show_prop(q)),
        Prop::And(p, q) => format!("(and {} {})", show_prop(p), show_prop(q)),
        Prop::All(name, body) => format!("(all {name} {})", show_prop(body)),
        Prop::Exists(name, body) => format!("(exists {name} {})", show_prop(body)),
        Prop::False => "false".to_string(),
    }
}

/// The term a field names, or an error naming the field.
pub fn parse_term(text: &str) -> Result<Expr, String> {
    as_term(&parse_node(text)?)
}

/// The proposition a field names, or an error naming the field.
pub fn parse_prop(text: &str) -> Result<Prop, String> {
    as_prop(&parse_node(text)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A one-step artifact and a two-step one, so a refusal is shown by breaking
    /// exactly one thing in a file that otherwise checks.
    const ONE_STEP: &str = "burhan-artifact 1\n\
step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\n\
theorem\ts1\t(= (var a) (var a))\n";

    const TWO_STEPS: &str = "burhan-artifact 1\n\
step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\n\
step\ts2\tsym\t\ts1\t(= (var a) (var a))\n\
theorem\ts2\t(= (var a) (var a))\n";

    /// The positive case first: a file that checks says what it proved, so the
    /// refusals below are refusals and not a checker that refuses everything.
    #[test]
    fn an_artifact_that_checks_says_what_it_proved() {
        let report = check(ONE_STEP).expect("one step checks");
        assert_eq!(report.steps, 1);
        assert_eq!(report.assumptions, 0);
        assert_eq!(report.conclusion, Prop::Eq(Expr::var("a"), Expr::var("a")));
        let two = check(TWO_STEPS).expect("two steps check");
        assert_eq!(two.steps, 2, "both steps are used");
    }

    /// 1. A header that is not the version line.
    #[test]
    fn a_wrong_header_is_refused() {
        let text = ONE_STEP.replace("burhan-artifact 1", "burhan-artifact 2");
        let failures = check(&text).expect_err("a version this reader does not know is refused");
        assert!(
            failures[0].contains("burhan-artifact 1"),
            "the refusal names the version it wants: {failures:?}"
        );
    }

    /// 2. A rule name that is not one of the 45.
    #[test]
    fn an_unknown_rule_is_refused() {
        let text = ONE_STEP.replace("\trefl\t", "\tnot_a_rule\t");
        let failures = check(&text).expect_err("an unknown rule is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("is not a rule of the kernel") && f.contains("s1")),
            "the refusal names the step and the rule: {failures:?}"
        );
    }

    /// 3. The wrong number of arguments for the rule.
    #[test]
    fn a_wrong_arity_is_refused() {
        let text = ONE_STEP.replace("\trefl\t(var a)", "\trefl\t(var a);(var a)");
        let failures = check(&text).expect_err("an extra argument is refused");
        assert!(
            failures.iter().any(|f| f.contains("takes 1 argument")),
            "the refusal says what the rule takes: {failures:?}"
        );
    }

    /// 4. A conclusion the kernel did not produce.
    #[test]
    fn a_conclusion_the_kernel_did_not_produce_is_refused() {
        let text = ONE_STEP.replace("(= (var a) (var a))\n", "(= (var a) (var b))\n");
        let failures = check(&text).expect_err("a claimed conclusion is checked");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("the kernel produced") && f.contains("(var b)")),
            "the refusal shows both statements: {failures:?}"
        );
    }

    /// 5. A premise that names no earlier step.
    #[test]
    fn a_missing_premise_is_refused() {
        let text = TWO_STEPS.replace("\ts1\t(= (var a) (var a))\ntheorem", "\ts9\t(= (var a) (var a))\ntheorem");
        let failures = check(&text).expect_err("a premise that is not there is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("no earlier step has that id")),
            "the refusal says the premise is missing: {failures:?}"
        );
    }

    /// 6. The same premise twice.
    #[test]
    fn a_premise_taken_twice_is_refused() {
        let text = ONE_STEP
            .replace(
                "step\ts1\trefl\t(var a)\t\t(= (var a) (var a))",
                "step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\nstep\ts2\tsym\t\ts1,s1\t(= (var a) (var a))",
            )
            .replace("theorem\ts1", "theorem\ts2");
        let failures = check(&text).expect_err("a premise taken twice is refused");
        assert!(
            failures.iter().any(|f| f.contains("as a premise twice")),
            "the refusal names the doubled premise: {failures:?}"
        );
    }

    /// 7. A step nothing uses.
    #[test]
    fn a_step_nothing_uses_is_refused() {
        let text = ONE_STEP.replace(
            "theorem\ts1",
            "step\ts2\trefl\t(var b)\t\t(= (var b) (var b))\ntheorem\ts1",
        );
        let failures = check(&text).expect_err("a step nothing uses is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("used by nothing") && f.contains("s2")),
            "the refusal names the step: {failures:?}"
        );
    }

    /// 8. A theorem whose statement is not the conclusion it names.
    #[test]
    fn a_theorem_that_is_not_the_step_is_refused() {
        let text = ONE_STEP.replace(
            "theorem\ts1\t(= (var a) (var a))",
            "theorem\ts1\t(= (var a) (var b))",
        );
        let failures = check(&text).expect_err("a theorem that overstates is refused");
        assert!(
            failures.iter().any(|f| f.contains("the theorem `s1` is stated")),
            "the refusal names the theorem: {failures:?}"
        );
    }

    /// 9a. An assumption a step uses and the header does not declare.
    #[test]
    fn an_undeclared_assumption_is_refused() {
        let text = "burhan-artifact 1\n\
step\ts1\tassume\th\t\t(= (var a) (var b))\n\
theorem\ts1\t(= (var a) (var b))\n";
        let failures = check(text).expect_err("an undeclared assumption is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("the header does not declare it")),
            "the refusal says the header is missing it: {failures:?}"
        );
    }

    /// 9b. A declared assumption no step uses.
    #[test]
    fn a_declared_assumption_no_step_uses_is_refused() {
        let text = "burhan-artifact 1\nassume\th\t(= (var a) (var b))\n\
step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\n\
theorem\ts1\t(= (var a) (var a))\n";
        let failures = check(text).expect_err("an unused declaration is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("declared and no step uses it")),
            "the refusal names the declaration: {failures:?}"
        );
    }

    /// And a declared assumption a step does use is accepted, so 9a and 9b are
    /// about the declaration and not about refusing every artifact that has one.
    #[test]
    fn a_declared_assumption_a_step_uses_is_accepted() {
        let text = "burhan-artifact 1\n\
assume\th\t(= (var a) (var b))\n\
step\ts1\tassume\th\t\t(= (var a) (var b))\n\
step\ts2\tsym\t\ts1\t(= (var b) (var a))\n\
theorem\ts2\t(= (var b) (var a))\n";
        let report = check(text).expect("a declared assumption that a step uses checks");
        assert_eq!(report.assumptions, 1);
        assert_eq!(report.steps, 2);
    }

    /// The kernel's own rule names, read from `kernel.rs`.
    ///
    /// The count is never written down here: it is what the kernel declares, and a
    /// kernel that grows a rule moves it. The scan fails when it cannot find a
    /// list, so a reshaped kernel is a loud failure and not a quiet pass over
    /// nothing.
    fn declared_rules() -> Vec<String> {
        let source = include_str!("kernel.rs");
        let mut declared: Vec<String> = Vec::new();
        for list in ["ARITHMETIC", "LOGIC", "NUMERAL"] {
            let head = format!("const {list}: &[&str]");
            let at = source.find(&head).unwrap_or_else(|| {
                panic!("`{list}` is not in kernel.rs, so this scan read nothing")
            });
            let open = at + source[at..].find('[').expect("the list opens");
            let close = open + source[open..].find("];").expect("the list closes");
            for piece in source[open..close].split('"').skip(1).step_by(2) {
                declared.push(piece.to_string());
            }
        }
        assert!(
            !declared.is_empty(),
            "the kernel declares no rule and this scan read nothing"
        );
        declared
    }

    /// The table and the kernel name the same rules, in both directions and with
    /// no number written down here. A rule the kernel declares and the table does
    /// not name is a rule no artifact can express; a name in the table the kernel
    /// does not declare is a rule the checker would accept and the kernel would
    /// not.
    #[test]
    fn the_table_and_the_kernel_name_the_same_rules() {
        let declared = declared_rules();
        for name in &declared {
            assert!(
                rule_named(name).is_some(),
                "the kernel declares `{name}` and the artifact's table does not name it"
            );
        }
        for rule in RULES {
            assert!(
                declared.iter().any(|name| name == rule.name),
                "the artifact's table names `{}` and the kernel does not declare it",
                rule.name
            );
        }
        assert_eq!(RULES.len(), declared.len(), "the two lists are the same length");
    }

    /// Every rule in the table reaches an arm of `apply`. Called with no
    /// arguments and no premises, a rule cannot succeed; what this measures is
    /// that the error is about the shape and not "no arm".
    #[test]
    fn every_rule_in_the_table_has_an_arm() {
        for rule in RULES {
            let out = apply(rule.name, &[], &[]);
            match out {
                Err(message) => {
                    let unnamed = message.contains("has no arm")
                        || message.contains("is not a rule of the kernel");
                    assert!(!unnamed, "`{}` reached no arm: {message}", rule.name);
                    if rule.needs_env {
                        assert!(
                            message.contains("reads the inductive environment"),
                            "`{}` reads the environment and the refusal has to say so: {message}",
                            rule.name
                        );
                    }
                }
                other => panic!("`{}` with no arguments returned {other:?}", rule.name),
            }
        }
        assert!(
            apply("not_a_rule", &[], &[]).is_err(),
            "a name that is not a rule is refused"
        );
    }

    /// One spelling per term: printing and parsing are inverses on the shapes the
    /// language has.
    #[test]
    fn a_term_round_trips_through_its_one_spelling() {
        let a = Expr::var("a");
        let terms = vec![
            a.clone(),
            Expr::lit(7),
            Expr::Succ(Box::new(a.clone())),
            a.clone() + Expr::lit(1),
            a.clone() * (a.clone() + Expr::lit(2)),
            Expr::App("f".to_string(), vec![a.clone(), Expr::lit(3)]),
            // A constructor application, which the inductive types added: the
            // archive spelling is `(sym NAME arg ...)`, the same shape as
            // `(app f a b)` and `(var name)`.
            Expr::Sym("succ".to_string(), vec![a.clone(), Expr::lit(2)]),
        ];
        for term in terms {
            let text = show_term(&term);
            assert_eq!(parse_term(&text).expect("parses"), term, "round trip of {text}");
        }
    }

    /// The same for propositions, binders included.
    #[test]
    fn a_proposition_round_trips_through_its_one_spelling() {
        let (a, b) = (Expr::var("a"), Expr::var("b"));
        let props = vec![
            Prop::Eq(a.clone(), b.clone()),
            Prop::Le(a.clone(), b.clone(), Expr::lit(0)),
            Prop::DivMod(a.clone(), b.clone(), a.clone(), b.clone(), Expr::lit(1)),
            Prop::Pow(Expr::lit(2), a.clone(), b.clone()),
            Prop::Imp(
                Box::new(Prop::All(
                    "x".to_string(),
                    Box::new(Prop::Eq(Expr::var("x"), a.clone())),
                )),
                Box::new(Prop::False),
            ),
            Prop::And(
                Box::new(Prop::Or(
                    Box::new(Prop::Eq(a.clone(), b.clone())),
                    Box::new(Prop::False),
                )),
                Box::new(Prop::Exists(
                    "y".to_string(),
                    Box::new(Prop::Eq(Expr::var("y"), b.clone())),
                )),
            ),
            Prop::ZEq(a.clone(), b.clone(), b.clone(), a.clone()),
        ];
        for prop in props {
            let text = show_prop(&prop);
            assert_eq!(parse_prop(&text).expect("parses"), prop, "round trip of {text}");
        }
    }

    /// A step the kernel accepts comes back with the conclusion it produced, so a
    /// caller can compare it with what the artifact claimed.
    #[test]
    fn a_step_returns_what_the_kernel_produced() {
        let t = apply("zero_add_ax", &["(var n)".to_string()], &[]).expect("the rule applies");
        assert_eq!(
            *t.concl(),
            Prop::Eq(Expr::lit(0) + Expr::var("n"), Expr::var("n"))
        );
        let shown = show_prop(t.concl());
        assert_eq!(parse_prop(&shown).expect("parses"), *t.concl());
    }

    /// stopgap: a `use`-scan can be evaded; the crate boundary is the fix.
    ///
    /// This module must not depend on anything that builds a proof for a program.
    /// The scan below reads this file's `use` lines and refuses a mention of
    /// `prove` or `tactics`. A full path or a re-export walks past it, which is
    /// why the crate boundary is the real fix and this is a stopgap.
    #[test]
    fn the_checker_does_not_depend_on_the_prover() {
        let source = include_str!("artifact.rs");
        for line in source.lines() {
            let trimmed = line.trim();
            if !trimmed.starts_with("use ") {
                continue;
            }
            for banned in ["prove", "tactics"] {
                assert!(
                    !trimmed.contains(banned),
                    "artifact.rs depends on `{banned}`: {trimmed}"
                );
            }
        }
    }
}
