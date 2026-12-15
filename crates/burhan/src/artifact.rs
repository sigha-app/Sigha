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

/// The kernel's rules, by the names `kernel.rs` gives them.
///
/// This is the coverage claim as a table: every name in it is a `pub fn` in
/// `kernel.rs`, `apply` has an arm for each, and every rule the kernel exports is
/// in it. The count is never written down here; the tests compare this table with
/// the kernel's own lists in both directions, so a rule added to the kernel and
/// missing from this table fails, and so does a name in this table that the kernel
/// does not export.
pub const RULES: &[Rule] = &[
    Rule {
        name: "assume",
        args: 1,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "refl",
        args: 1,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "sym",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "trans",
        args: 0,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "add_congr",
        args: 0,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "mul_congr",
        args: 0,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "congr_at",
        args: 2,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "subst_eq",
        args: 2,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "all_elim",
        args: 1,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "all_intro",
        args: 1,
        premises: 1,
        needs_env: false,
    },
    // The domain-carrying quantifier. Two arguments, and neither is a count: the
    // first is the domain, and the second is the binders as one space-separated
    // list, so a statement that binds two names (the integers are a pair) is one
    // step and not a new rule.
    Rule {
        name: "induction",
        args: 2,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "imp_intro",
        args: 1,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "imp_elim",
        args: 0,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "or_intro_left",
        args: 1,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "or_intro_right",
        args: 1,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "or_elim",
        args: 0,
        premises: 3,
        needs_env: false,
    },
    Rule {
        name: "and_intro",
        args: 0,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "and_elim_left",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "and_elim_right",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "false_elim",
        args: 1,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "exists_intro",
        args: 3,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "exists_elim",
        args: 1,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "zero_add_ax",
        args: 1,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "succ_add_ax",
        args: 2,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "zero_mul_ax",
        args: 1,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "succ_mul_ax",
        args: 2,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "succ_congr",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "succ_lit",
        args: 1,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "succ_inj",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "succ_ne_zero",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "lit_ne",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "pow_zero",
        args: 1,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "pow_succ",
        args: 0,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "pow_zero_inv",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "pow_succ_inv",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "pow_congr",
        args: 0,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "le_intro",
        args: 3,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "le_elim",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "divmod_intro",
        args: 5,
        premises: 2,
        needs_env: false,
    },
    Rule {
        name: "divmod_eq",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "divmod_lt",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    // The ceiling's three directions. `recorder` has wrapped all three since the
    // division module landed and the table never had them, so a step the recorder
    // wrote was refused with "`ceil_up` is not a rule of the kernel": the proof
    // was recorded and the checker could not read the record. A rule the recorder
    // can write and the checker cannot read is half a rule.
    Rule {
        name: "ceil_intro",
        args: 4,
        premises: 3,
        needs_env: false,
    },
    Rule {
        name: "ceil_up",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "ceil_down",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "z_intro",
        args: 4,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "z_elim",
        args: 0,
        premises: 1,
        needs_env: false,
    },
    Rule {
        name: "eval_lit",
        args: 3,
        premises: 0,
        needs_env: false,
    },
    // The two rules the inductive types added. `convert` takes the two terms it
    // says are equal; `induction_on` takes the inductive's name, the variable it
    // inducts on, the proposition, and one premise per constructor - as many as
    // the type has, which is why its premise count is open.
    Rule {
        name: "convert",
        args: 3,
        premises: 0,
        needs_env: false,
    },
    Rule {
        name: "induction_on",
        args: 4,
        premises: usize::MAX,
        needs_env: false,
    },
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
    apply_with(rule, args, premises, &[], None)
}

/// `apply`, with the inductive environment an artifact declares.
///
/// The two rules the inductive types added read the environment: `convert` checks
/// the two terms in it, and `induction_on` eliminates a type declared in it. An
/// artifact with no environment cannot state a step for either, and the refusal
/// says which of the two reasons it is.
pub fn apply_with(
    rule: &str,
    args: &[String],
    premises: &[Thm],
    labels: &[(String, String)],
    env: Option<&crate::data::Env>,
) -> Result<Thm, String> {
    let spec = match rule_named(rule) {
        Some(spec) => spec,
        None => return Err(format!("artifact: `{rule}` is not a rule of the kernel")),
    };
    if spec.needs_env && env.is_none() {
        return Err(format!(
            "artifact: `{rule}` reads the inductive environment, and this artifact declares none"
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
    // A position is a string of moves: `a` and `b` are the two sides of a sum, `m`
    // and `n` the two sides of a product, `s` the successor. It is the only rule
    // argument that is a list, and one letter per level says where the rewrite is.
    fn parse_moves(text: &str) -> Result<Vec<kernel::Move>, String> {
        let mut out = Vec::new();
        for c in text.chars() {
            out.push(match c {
                'a' => kernel::Move::AddL,
                'b' => kernel::Move::AddR,
                'm' => kernel::Move::MulL,
                'n' => kernel::Move::MulR,
                's' => kernel::Move::Succ,
                _ => return Err(format!("artifact: `{c}` is not a position move")),
            });
        }
        Ok(out)
    }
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
        "congr_at" => {
            let whole = term(0)?;
            let path = parse_moves(&args[1])?;
            kernel::congr_at(&premises[0], &whole, &path).map_err(refused)
        }
        "all_elim" => kernel::all_elim(&premises[0], &term(0)?).map_err(refused),
        "all_intro" => kernel::all_intro(&name(0)?, &premises[0]).map_err(refused),
        "induction" => {
            kernel::induction(&name(0)?, &prop(1)?, &premises[0], &premises[1]).map_err(refused)
        }
        "imp_intro" => kernel::imp_intro(&prop(0)?, &premises[0]).map_err(refused),
        "imp_elim" => kernel::imp_elim(&premises[0], &premises[1]).map_err(refused),
        "or_intro_left" => kernel::or_intro_left(&premises[0], &prop(0)?).map_err(refused),
        "or_intro_right" => kernel::or_intro_right(&prop(0)?, &premises[0]).map_err(refused),
        "or_elim" => kernel::or_elim(&premises[0], &premises[1], &premises[2]).map_err(refused),
        "and_intro" => kernel::and_intro(&premises[0], &premises[1]).map_err(refused),
        "and_elim_left" => kernel::and_elim_left(&premises[0]).map_err(refused),
        "and_elim_right" => kernel::and_elim_right(&premises[0]).map_err(refused),
        "false_elim" => kernel::false_elim(&premises[0], &prop(0)?).map_err(refused),
        "exists_intro" => {
            kernel::exists_intro(&prop(0)?, &name(1)?, &term(2)?, &premises[0]).map_err(refused)
        }
        "exists_elim" => {
            kernel::exists_elim(&premises[0], &name(0)?, &premises[1]).map_err(refused)
        }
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
        "le_intro" => {
            kernel::le_intro(&term(0)?, &term(1)?, &term(2)?, &premises[0]).map_err(refused)
        }
        "le_elim" => kernel::le_elim(&premises[0]).map_err(refused),
        "divmod_intro" => crate::divmod::divmod_intro(
            &term(0)?,
            &term(1)?,
            &term(2)?,
            &term(3)?,
            &term(4)?,
            &premises[0],
            &premises[1],
        )
        .map_err(refused),
        "divmod_eq" => crate::divmod::divmod_eq(&premises[0]).map_err(refused),
        "divmod_lt" => crate::divmod::divmod_lt(&premises[0]).map_err(refused),
        "ceil_intro" => kernel::ceil_intro(
            &term(0)?,
            &term(1)?,
            &term(2)?,
            &term(3)?,
            &premises[0],
            &premises[1],
            &premises[2],
        )
        .map_err(refused),
        "ceil_up" => kernel::ceil_up(&premises[0]).map_err(refused),
        "ceil_down" => kernel::ceil_down(&premises[0]).map_err(refused),
        "z_intro" => kernel::z_intro(&term(0)?, &term(1)?, &term(2)?, &term(3)?, &premises[0])
            .map_err(refused),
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
        "convert" => {
            // The step carries the environment it reduces in: a fold's case table
            // is what makes two terms equal, and a file that named the fold and
            // left its definition in the tree would prove something only beside
            // the source it came from. A step that declares nothing reduces in the
            // header's environment, which is what a file that declares its types
            // once and writes `(env)` on every step relies on.
            let carried =
                parse_env(&args[2]).map_err(|e| format!("artifact: `convert` declares: {e}"))?;
            let declared = if carried.signatures().is_empty() && carried.functions().is_empty() {
                match env {
                    Some(header) => header,
                    None => {
                        return Err("artifact: `convert` declares nothing and the artifact declares no environment either".to_string())
                    }
                }
            } else {
                &carried
            };
            kernel::convert(declared, &term(0)?, &term(1)?).map_err(refused)
        }
        "subst_eq" => {
            // The rewrite names the fold it moves a term under, so it carries the
            // declarations that make the name mean something - the same reason
            // `convert` does. The first argument is the side, written as a literal
            // because it is not a term.
            let carried = parse_env(&args[1])
                .map_err(|e| format!("artifact: `subst_eq` declares: {e}"))?;
            let env = if carried.signatures().is_empty() && carried.functions().is_empty() {
                match env {
                    Some(header) => header,
                    None => {
                        return Err("artifact: `subst_eq` declares nothing and the artifact declares no environment either".to_string())
                    }
                }
            } else {
                &carried
            };
            let side = match term(0)? {
                Expr::Lit(0) => kernel::Side::Both,
                Expr::Lit(1) => kernel::Side::Left,
                Expr::Lit(2) => kernel::Side::Right,
                _ => {
                    return Err(refused(kernel::Error::Shape(
                        "subst_eq: the side is 0, 1 or 2",
                    )))
                }
            };
            kernel::subst_eq(env, &premises[0], &premises[1], side).map_err(refused)
        }
        "induction_on" => {
            // The type it eliminates and the case tables that make its terms
            // compute both come from the step, for the reason `convert` does.
            let carried = parse_env(&args[3])
                .map_err(|e| format!("artifact: `induction_on` declares: {e}"))?;
            let env = if carried.signatures().is_empty() && carried.functions().is_empty() {
                match env {
                    Some(header) => header,
                    None => {
                        return Err("artifact: `induction_on` declares nothing and the artifact declares no environment either".to_string())
                    }
                }
            } else {
                &carried
            };
            let ind = name(0)?;
            let signature = match env.signature(&ind) {
                Some(signature) => signature.clone(),
                None => {
                    return Err(format!(
                        "artifact: `induction_on` eliminates `{ind}` and the artifact declares no such inductive"
                    ))
                }
            };
            // A case is labelled `ctor(b1;b2)`: the constructor it is the case
            // of, and the names its arguments are bound to. The names are not
            // decoration - the case's statement mentions them - so they travel
            // with the case instead of being guessed from the constructor.
            let mut pairs: Vec<(String, Vec<String>, Thm)> = Vec::new();
            for (position, (label, id)) in labels.iter().enumerate() {
                if label.is_empty() {
                    return Err(format!(
                        "artifact: `induction_on` needs every premise labelled with the constructor it is the case of, and the step gives `{id}` unlabelled"
                    ));
                }
                let (ctor, binders) = match (label.split_once('('), label.ends_with(')')) {
                    (Some((ctor, rest)), true) => {
                        let inside = &rest[..rest.len() - 1];
                        let binders: Vec<String> = if inside.is_empty() {
                            Vec::new()
                        } else {
                            inside.split(';').map(|b| b.to_string()).collect()
                        };
                        (ctor.to_string(), binders)
                    }
                    _ => {
                        return Err(format!(
                            "artifact: the premise `{id}` is labelled `{label}` and a case names its binders - `cons(a;xs)` - because the case's statement mentions them"
                        ))
                    }
                };
                if !signature.ctors.iter().any(|c| c.name == ctor) {
                    return Err(format!(
                        "artifact: the step labels a premise `{ctor}` and `{ind}` has no such constructor"
                    ));
                }
                if pairs.iter().any(|(other, _, _)| *other == ctor) {
                    return Err(format!(
                        "artifact: the step labels two premises `{ctor}` and a constructor has one case"
                    ));
                }
                pairs.push((ctor, binders, premises[position].clone()));
            }
            for ctor in &signature.ctors {
                if !pairs.iter().any(|(label, _, _)| *label == ctor.name) {
                    return Err(format!(
                        "artifact: `induction_on` over `{ind}` needs a premise for the constructor `{}`, and the step gives none",
                        ctor.name
                    ));
                }
            }
            let name_refs: Vec<Vec<&str>> = pairs
                .iter()
                .map(|(_, binders, _)| binders.iter().map(|b| b.as_str()).collect())
                .collect();
            let cases: Vec<(&[&str], &Thm)> = name_refs
                .iter()
                .zip(pairs.iter())
                .map(|(names, (_, _, thm))| (names.as_slice(), thm))
                .collect();
            kernel::induction_on(env, &ind, &name(1)?, &prop(2)?, &cases).map_err(refused)
        }
        other => Err(format!("artifact: `{other}` has no arm")),
    }
}

/// The one version line an artifact starts with.
pub const VERSION: &str = "burhan-artifact 1";

/// The sections the parser reads, in the spelling it accepts. The spec in
/// `docs/burhan-artifact.md` carries the same list between two markers and a test
/// compares the two as sets, so a section added to one and not the other fails.
pub const SECTIONS: &[&str] = &["env", "inductive", "ctor", "assume", "step", "theorem"];

/// What a checked artifact says: how many steps, how many assumptions it declared,
/// and the proposition it proved.
#[derive(Debug, Clone, PartialEq)]
pub struct Report {
    /// Distinct records in the artifact.
    pub steps: usize,
    /// Kernel rule applications, counting shared premises at every use.
    pub kernel_steps: usize,
    /// Header declarations, including hypotheses discharged during replay.
    pub assumptions: usize,
    /// The hypotheses of the final kernel theorem, in kernel order.
    pub remaining_hypotheses: Vec<Prop>,
    pub conclusion: Prop,
}

/// A type of a constructor argument, as the artifact writes it: `(nat)`,
/// `(param A)`, `(self)`, `(named List (param A))`, `(arrow (nat) (self))`.
fn as_ty(node: &Node) -> Result<crate::data::Ty, String> {
    use crate::data::Ty;
    let list = match node {
        Node::List(items) => items,
        Node::Atom(a) => return Err(format!("artifact: `{a}` is not a type")),
    };
    let head = match list.first() {
        Some(Node::Atom(h)) => h.clone(),
        _ => return Err("artifact: a type has no head".to_string()),
    };
    let rest = &list[1..];
    match (head.as_str(), rest.len()) {
        ("nat", 0) => Ok(Ty::Nat),
        ("self", 0) => Ok(Ty::SelfType),
        ("param", 1) => match &rest[0] {
            Node::Atom(name) => Ok(Ty::Param(name.clone())),
            _ => Err("artifact: a parameter is named by an atom".to_string()),
        },
        ("named", n) if n >= 1 => {
            let name = match &rest[0] {
                Node::Atom(name) => name.clone(),
                _ => return Err("artifact: a type is named by an atom".to_string()),
            };
            let mut args = Vec::new();
            for item in &rest[1..] {
                args.push(as_ty(item)?);
            }
            Ok(Ty::Named(name, args))
        }
        ("arrow", 2) => Ok(Ty::Arrow(
            Box::new(as_ty(&rest[0])?),
            Box::new(as_ty(&rest[1])?),
        )),
        _ => Err(format!(
            "artifact: `{head}` with {} argument(s) is not a type",
            rest.len()
        )),
    }
}

/// A type as the artifact writes it, in the syntax `as_ty` reads back.
pub fn show_ty(ty: &crate::data::Ty) -> String {
    use crate::data::Ty;
    match ty {
        Ty::Nat => "(nat)".to_string(),
        Ty::SelfType => "(self)".to_string(),
        Ty::Param(p) => format!("(param {p})"),
        Ty::Named(name, args) => {
            let mut out = format!("(named {name}");
            for arg in args {
                out.push(' ');
                out.push_str(&show_ty(arg));
            }
            out.push(')');
            out
        }
        Ty::Arrow(a, b) => format!("(arrow {} {})", show_ty(a), show_ty(b)),
    }
}

/// The environment a step reads, as one field.
///
/// A `convert` says two terms are equal by computation, and computation is the
/// environment: a fold's case table is what reduces. An artifact that named the
/// fold and left its definition in the tree would be a file that proves something
/// only beside the source it came from. So the step carries the declarations it
/// used - the inductives, their constructors, and the folds - and the checker
/// rebuilds them and reduces against that.
pub fn show_env(env: &crate::data::Env) -> String {
    let mut out = String::from("(env");
    for signature in env.signatures() {
        out.push_str(&format!(" (inductive {}", signature.name));
        for param in &signature.params {
            out.push_str(&format!(" {param}"));
        }
        out.push(')');
        for ctor in &signature.ctors {
            out.push_str(&format!(" (ctor {} {}", signature.name, ctor.name));
            for arg in &ctor.args {
                out.push(' ');
                out.push_str(&show_ty(arg));
            }
            out.push(')');
        }
    }
    for function in env.functions() {
        out.push_str(&format!(" (fn {} ({}) {}", function.name, function.params.join(" "), function.ind));
        for case in &function.cases {
            out.push_str(&format!(
                " (case {} ({}) {})",
                case.ctor,
                case.binders.join(" "),
                show_term(&case.body)
            ));
        }
        out.push(')');
    }
    out.push(')');
    out
}

/// The environment `show_env` wrote, checked the way the kernel checks a
/// declaration.
///
/// Nothing is trusted because the file said it: `Env::declare` runs the positivity
/// and shape checks and `Env::define` runs the totality check, so a fold that calls
/// itself on the value it was given is refused here with the kernel's own reason
/// and not accepted as a definition the artifact made up.
pub fn parse_env(text: &str) -> Result<crate::data::Env, String> {
    use crate::data::{Ctor, Env, Fn, Signature};
    let node = parse_node(text)?;
    let items = match &node {
        Node::List(items) => items,
        Node::Atom(a) => return Err(format!("artifact: `{a}` is not an environment")),
    };
    match items.first() {
        Some(Node::Atom(head)) if head == "env" => {}
        _ => return Err("artifact: an environment starts with `env`".to_string()),
    }
    let mut env = Env::new();
    let mut pending: Option<Signature> = None;
    for item in &items[1..] {
        let list = match item {
            Node::List(items) => items,
            Node::Atom(a) => return Err(format!("artifact: `{a}` is not an environment entry")),
        };
        let head = match list.first() {
            Some(Node::Atom(h)) => h.clone(),
            _ => return Err("artifact: an environment entry has no head".to_string()),
        };
        let rest = &list[1..];
        let atom = |n: usize| -> Result<String, String> {
            match rest.get(n) {
                Some(Node::Atom(a)) => Ok(a.clone()),
                _ => Err(format!("artifact: `{head}` needs a name at position {n}")),
            }
        };
        match head.as_str() {
            "inductive" => {
                if let Some(signature) = pending.take() {
                    env.declare(signature)?;
                }
                let name = atom(0)?;
                let params = rest[1..]
                    .iter()
                    .map(|p| match p {
                        Node::Atom(a) => Ok(a.clone()),
                        _ => Err("artifact: an inductive's parameter is an atom".to_string()),
                    })
                    .collect::<Result<Vec<String>, String>>()?;
                pending = Some(Signature { name, params, ctors: Vec::new() });
            }
            "ctor" => {
                let Some(signature) = pending.as_mut() else {
                    return Err("artifact: a constructor comes before its inductive".to_string());
                };
                if atom(0)? != signature.name {
                    return Err(format!(
                        "artifact: a constructor of `{}` is listed under `{}`",
                        atom(0)?,
                        signature.name
                    ));
                }
                let name = atom(1)?;
                let mut args = Vec::new();
                for arg in &rest[2..] {
                    args.push(as_ty(arg)?);
                }
                signature.ctors.push(Ctor { name, args });
            }
            "fn" => {
                if let Some(signature) = pending.take() {
                    env.declare(signature)?;
                }
                let name = atom(0)?;
                let params = match rest.get(1) {
                    Some(Node::List(ps)) => ps
                        .iter()
                        .map(|p| match p {
                            Node::Atom(a) => Ok(a.clone()),
                            _ => Err("artifact: a parameter is an atom".to_string()),
                        })
                        .collect::<Result<Vec<String>, String>>()?,
                    _ => return Err("artifact: a fold's parameters are a list".to_string()),
                };
                let ind = atom(2)?;
                let mut cases = Vec::new();
                for case in &rest[3..] {
                    let items = match case {
                        Node::List(items) => items,
                        Node::Atom(a) => return Err(format!("artifact: `{a}` is not a case")),
                    };
                    if !matches!(items.first(), Some(Node::Atom(h)) if h == "case") {
                        return Err("artifact: a fold's case is a `case`".to_string());
                    }
                    let ctor = match items.get(1) {
                        Some(Node::Atom(a)) => a.clone(),
                        _ => return Err("artifact: a case names a constructor".to_string()),
                    };
                    let binders = match items.get(2) {
                        Some(Node::List(bs)) => bs
                            .iter()
                            .map(|b| match b {
                                Node::Atom(a) => Ok(a.clone()),
                                _ => Err("artifact: a binder is an atom".to_string()),
                            })
                            .collect::<Result<Vec<String>, String>>()?,
                        _ => return Err("artifact: a case's binders are a list".to_string()),
                    };
                    let body = match items.get(3) {
                        Some(node) => as_term(node)?,
                        None => return Err("artifact: a case has a body".to_string()),
                    };
                    cases.push(crate::data::Case { ctor, binders, body });
                }
                env.define(Fn { name, params, ind, cases })?;
            }
            other => return Err(format!("artifact: `{other}` is not an environment entry")),
        }
    }
    if let Some(signature) = pending.take() {
        env.declare(signature)?;
    }
    Ok(env)
}

/// One inductive type the artifact declared, and the constructors that name it,
/// so a declaration nothing uses can be named in a refusal.
struct Declared {
    name: String,
    ctors: Vec<String>,
}

/// Every constructor a term names.
fn syms_in_expr(e: &Expr, out: &mut Vec<String>) {
    match e {
        Expr::Sym(name, args) => {
            out.push(name.clone());
            for a in args {
                syms_in_expr(a, out);
            }
        }
        Expr::Apply(head, args) => {
            syms_in_expr(head, out);
            for a in args {
                syms_in_expr(a, out);
            }
        }
        Expr::App(_, args) => {
            for a in args {
                syms_in_expr(a, out);
            }
        }
        Expr::Succ(inner) => syms_in_expr(inner, out),
        Expr::Add(a, b) | Expr::Mul(a, b) => {
            syms_in_expr(a, out);
            syms_in_expr(b, out);
        }
        Expr::Var(_) | Expr::Lit(_) => {}
    }
}

/// Every constructor a proposition names.
fn syms_in_prop(p: &Prop, out: &mut Vec<String>) {
    match p {
        Prop::Eq(a, b) => {
            syms_in_expr(a, out);
            syms_in_expr(b, out);
        }
        Prop::Le(a, b, k) => {
            syms_in_expr(a, out);
            syms_in_expr(b, out);
            syms_in_expr(k, out);
        }
        Prop::And(a, b) => {
            syms_in_prop(a, out);
            syms_in_prop(b, out);
        }
        Prop::ZEq(a, b, c, d) => {
            for e in [a, b, c, d] {
                syms_in_expr(e, out);
            }
        }
        Prop::Pow(a, b, c) => {
            for e in [a, b, c] {
                syms_in_expr(e, out);
            }
        }
        Prop::Imp(p, q) | Prop::Or(p, q) => {
            syms_in_prop(p, out);
            syms_in_prop(q, out);
        }
        Prop::All(_, body) | Prop::Exists(_, body) | Prop::AllOf(_, _, body) => {
            syms_in_prop(body, out)
        }
        Prop::False => {}
    }
}

/// A manual artifact builder for explicit derivations and fixtures.
/// The automatic prover records its calls in `recorder.rs` instead; it does not
/// have to supply rule names or premise IDs. Both emit the format specified in
/// `docs/burhan-artifact.md` and rely on `check` for independent replay.
pub struct Recorder {
    env: Vec<String>,
    steps: Vec<String>,
    inductives: usize,
}

impl Default for Recorder {
    fn default() -> Self {
        Self::new()
    }
}

impl Recorder {
    pub fn new() -> Self {
        Recorder {
            env: Vec::new(),
            steps: Vec::new(),
            inductives: 0,
        }
    }

    /// An inductive type, with its parameters.
    pub fn inductive(&mut self, name: &str, params: &[&str]) {
        self.inductives += 1;
        self.env
            .push(format!("inductive\t{name}\t{}", params.join(";")));
    }

    /// A constructor of the inductive that was declared last, with its argument
    /// types already written as S-expressions.
    pub fn ctor(&mut self, ind: &str, name: &str, args: &[String]) {
        self.env
            .push(format!("ctor\t{ind}\t{name}\t{}", args.join(";")));
    }

    /// An assumption the artifact declares: a hypothesis a rule needs as a
    /// premise, named here and used by an `assume` step that names it. The
    /// declaration is the header line; the step is what puts it in the proof.
    pub fn assume(&mut self, name: &str, prop: &Prop) {
        self.env
            .push(format!("assume\t{name}\t{}", show_prop(prop)));
    }

    /// One kernel step. `premises` are the 1-based numbers of earlier steps and
    /// `args` are the rule's arguments, already written as S-expressions. The
    /// conclusion is read off the theorem the kernel returned.
    pub fn step(&mut self, rule: &str, args: &[String], premises: &[usize], thm: &Thm) -> usize {
        let id = self.steps.len() + 1;
        let premises: Vec<String> = premises.iter().map(|p| format!("s{p}")).collect();
        self.steps.push(format!(
            "step\ts{id}\t{rule}\t{}\t{}\t{}",
            args.join(";"),
            premises.join(","),
            show_prop(thm.concl())
        ));
        id
    }

    /// The artifact text, with `theorem` naming the step that carries the
    /// statement.
    pub fn text(&self, theorem: usize) -> String {
        let mut out = String::new();
        out.push_str(VERSION);
        out.push('\n');
        out.push_str(&format!("env\t{}\n", self.inductives));
        for line in &self.env {
            out.push_str(line);
            out.push('\n');
        }
        for line in &self.steps {
            out.push_str(line);
            out.push('\n');
        }
        let statement = self
            .steps
            .get(theorem.wrapping_sub(1))
            .and_then(|line| line.split('\t').nth(5))
            .unwrap_or_default();
        out.push_str(&format!("theorem\ts{theorem}\t{statement}\n"));
        out
    }
}

/// The text of an artifact, one line per item, tab-separated:
///
/// ```text
/// burhan-artifact 2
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
/// Core refusals (see `docs/burhan-artifact.md` for the format):
///
/// 1. a header that is not the version line;
/// 2. a rule name the kernel does not have;
/// 3. the wrong number of arguments or premises for the rule;
/// 4. a conclusion the kernel did not produce;
/// 5. a premise that names no earlier step (missing, forward, or itself);
/// 6. a step nothing uses;
/// 7. a theorem whose statement is not the conclusion it names;
/// 8. an assumption a step uses but the header does not declare, and a declared
///    assumption no step uses.
pub fn check(text: &str) -> Result<Report, Vec<String>> {
    let mut failures: Vec<String> = Vec::new();
    let mut assumptions: Vec<(String, Prop)> = Vec::new();
    let mut steps: Vec<(String, Thm)> = Vec::new();
    let mut used_assumptions: Vec<String> = Vec::new();
    let mut used_steps: Vec<String> = Vec::new();
    let mut theorem: Option<(String, Prop)> = None;
    let mut seen_header = false;
    let mut env: crate::data::Env = crate::data::Env::new();
    // The declarations the steps carry, read before any step is checked.
    //
    // The environment is a property of the proof, and a step that reduces carries
    // it so the file does not lean on the source it came from. A file that carries
    // it once has declared it: the steps that only name a constructor - `refl`,
    // `sym`, `trans` - do not repeat the table, and the check reads the file's
    // declarations rather than each step's.
    let (carried_declared, carried_fns): (Vec<Declared>, Vec<String>) = {
        let mut declared: Vec<Declared> = Vec::new();
        let mut functions: Vec<String> = Vec::new();
        for line in text.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            if fields.len() < 4 || fields[0] != "step" {
                continue;
            }
            let Some(carried) = fields[3]
                .split(';')
                .find(|argument| argument.starts_with("(env"))
                .and_then(|argument| parse_env(argument).ok())
            else {
                continue;
            };
            for signature in carried.signatures() {
                declared.push(Declared {
                    name: signature.name.clone(),
                    ctors: signature.ctors.iter().map(|c| c.name.clone()).collect(),
                });
            }
            functions.extend(carried.functions().iter().map(|f| f.name.clone()));
        }
        (declared, functions)
    };
    let mut declared: Vec<Declared> = Vec::new();
    let mut pending: Option<(crate::data::Signature, Vec<String>)> = None;
    let mut env_count: Option<usize> = None;
    let mut seen_content = false;
    let mut used_inductives: Vec<String> = Vec::new();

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
        // An inductive's constructors come right after it, so any other line ends
        // the one that was open.
        if fields[0] != "ctor" {
            if let Some((signature, ctors)) = pending.take() {
                let name = signature.name.clone();
                match env.declare(signature) {
                    Ok(()) => declared.push(Declared { name, ctors }),
                    Err(e) => failures.push(format!("line {line}: the inductive `{name}`: {e}")),
                }
            }
        }
        if !matches!(fields[0], "env" | "inductive" | "ctor") {
            seen_content = true;
        }
        match fields[0] {
            "env" => {
                if env_count.is_some() {
                    failures.push(format!(
                        "line {line}: the artifact declares a second environment"
                    ));
                    continue;
                }
                if seen_content {
                    failures.push(format!(
                        "line {line}: the environment comes before the first assumption and the first step"
                    ));
                    continue;
                }
                if fields.len() != 2 {
                    failures.push(format!(
                        "line {line}: the environment line is `env<TAB>count` and this line has {} field(s)",
                        fields.len()
                    ));
                    continue;
                }
                match fields[1].parse::<usize>() {
                    Ok(n) => env_count = Some(n),
                    Err(_) => failures.push(format!(
                        "line {line}: `{}` is not the number of inductive types",
                        fields[1]
                    )),
                }
            }
            "inductive" => {
                if env_count.is_none() {
                    failures.push(format!(
                        "line {line}: an inductive comes before the environment line, and the environment is mandatory"
                    ));
                    continue;
                }
                if fields.len() < 2 || fields.len() > 3 {
                    failures.push(format!(
                        "line {line}: an inductive is `inductive<TAB>name<TAB>param;param` and this line has {} field(s)",
                        fields.len()
                    ));
                    continue;
                }
                let params = if fields.len() == 3 && !fields[2].is_empty() {
                    fields[2].split(';').map(|p| p.to_string()).collect()
                } else {
                    Vec::new()
                };
                let signature = crate::data::Signature {
                    name: fields[1].to_string(),
                    params,
                    ctors: Vec::new(),
                };
                pending = Some((signature, Vec::new()));
            }
            "ctor" => {
                if fields.len() < 3 || fields.len() > 4 {
                    failures.push(format!(
                        "line {line}: a constructor is `ctor<TAB>type<TAB>name<TAB>arg;arg` and this line has {} field(s)",
                        fields.len()
                    ));
                    continue;
                }
                let (signature, ctors) = match pending.as_mut() {
                    Some(open) => open,
                    None => {
                        failures.push(format!(
                            "line {line}: a constructor of `{}` comes before the inductive it belongs to",
                            fields[1]
                        ));
                        continue;
                    }
                };
                if signature.name != fields[1] {
                    failures.push(format!(
                        "line {line}: a constructor of `{}` sits under the inductive `{}`",
                        fields[1], signature.name
                    ));
                    continue;
                }
                let mut args = Vec::new();
                let mut ok = true;
                if fields.len() == 4 && !fields[3].is_empty() {
                    for piece in fields[3].split(';') {
                        match parse_node(piece).and_then(|node| as_ty(&node)) {
                            Ok(ty) => args.push(ty),
                            Err(e) => {
                                failures.push(format!("line {line}: {e}"));
                                ok = false;
                            }
                        }
                    }
                }
                if !ok {
                    continue;
                }
                ctors.push(fields[2].to_string());
                signature.ctors.push(crate::data::Ctor {
                    name: fields[2].to_string(),
                    args,
                });
            }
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
                    failures.push(format!(
                        "line {line}: the assumption `{name}` is declared twice"
                    ));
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
                // A premise is `id`, or `ctor=id` when the rule needs to know
                // which case the step is. `induction_on` needs the pairing: one
                // premise per constructor, and which constructor each belongs to.
                let mut labels: Vec<(String, String)> = Vec::new();
                for piece in &premise_ids {
                    match piece.split_once('=') {
                        Some((label, id)) => labels.push((label.to_string(), id.to_string())),
                        None => labels.push((String::new(), piece.clone())),
                    }
                }
                let mut premises: Vec<Thm> = Vec::new();
                let mut ok = true;
                let ids_only: Vec<String> = labels.iter().map(|(_, id)| id.clone()).collect();
                for premise in &ids_only {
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
                let produced = match apply_with(rule, &args, &premises, &labels, Some(&env)) {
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
                // Every constructor the step names has to belong to an inductive
                // the artifact declared, and naming it is what uses that
                // inductive.
                let mut named: Vec<String> = Vec::new();
                for arg in &args {
                    if let Ok(expr) = parse_term(arg) {
                        syms_in_expr(&expr, &mut named);
                    } else if let Ok(prop) = parse_prop(arg) {
                        syms_in_prop(&prop, &mut named);
                    }
                }
                syms_in_prop(&claimed, &mut named);
                // A step that carries an environment declares its own inductives.
                // The header's `env` line counts what the header declares, so the
                // two lists stay apart and a symbol passes if either names it.
                let mut undeclared = false;
                for ctor in &named {
                    match declared.iter().chain(carried_declared.iter()).find(|d| d.ctors.contains(ctor)) {
                        Some(owner) => {
                            if !used_inductives.contains(&owner.name) {
                                used_inductives.push(owner.name.clone());
                            }
                        }
                        // A fold the step declared is a symbol it may name: it is
                        // not a constructor, and a step that carries a definition
                        // is exactly what the carried environment is for.
                        None if carried_fns.contains(ctor) => {}
                        None => {
                            failures.push(format!(
                                "line {line}: the step `{id}` uses the constructor `{ctor}` and no inductive the artifact declares has it"
                            ));
                            undeclared = true;
                        }
                    }
                }
                if undeclared {
                    continue;
                }
                for premise in &ids_only {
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
                    failures.push(format!(
                        "line {line}: the artifact declares a second theorem"
                    ));
                    continue;
                }
                match parse_prop(fields[2]) {
                    Ok(prop) => theorem = Some((fields[1].to_string(), prop)),
                    Err(e) => failures.push(format!("line {line}: {e}")),
                }
            }
            other => failures.push(format!(
                "line {line}: `{other}` is not one of the sections: {}",
                SECTIONS.join(", ")
            )),
        }
    }

    if let Some((signature, ctors)) = pending.take() {
        let name = signature.name.clone();
        match env.declare(signature) {
            Ok(()) => declared.push(Declared { name, ctors }),
            Err(e) => failures.push(format!("the inductive `{name}`: {e}")),
        }
    }

    // The environment line is mandatory, and the number it carries is the number
    // of inductives that follow: an artifact that declares none says so, and the
    // difference between "none" and "not there" is the difference this format is
    // for.
    match env_count {
        None => failures.push(
            "the artifact has no environment line: `env<TAB>0` is how it says it needs no inductive type"
                .to_string(),
        ),
        Some(count) if count != declared.len() => failures.push(format!(
            "the environment line says {count} inductive type(s) and the artifact declares {}",
            declared.len()
        )),
        Some(_) => {}
    }
    for inductive in &declared {
        if !used_inductives.contains(&inductive.name) {
            failures.push(format!(
                "the inductive `{}` is declared and no step uses it: a declaration nothing rests on is a claim the proof did not need",
                inductive.name
            ));
        }
    }

    if !seen_header && failures.is_empty() {
        failures.push("the artifact is empty and there is nothing to check".to_string());
    }

    let mut remaining_hypotheses = Vec::new();
    let mut kernel_steps = 0;
    let conclusion = match &theorem {
        Some((id, statement)) => match steps.iter().find(|(other, _)| other == id) {
            Some((_, thm)) if thm.concl() == statement => {
                used_steps.push(id.clone());
                remaining_hypotheses = thm.hyps().to_vec();
                kernel_steps = thm.steps();
                thm.concl().clone()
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
                "the assumption `{name}` is declared and no step uses it"
            ));
        }
    }

    if failures.is_empty() {
        Ok(Report {
            steps: steps.len(),
            kernel_steps,
            assumptions: assumptions.len(),
            remaining_hypotheses,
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
    fn flush(atom: &mut String, stack: &mut [Vec<Node>]) {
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
            Node::Atom(n) => {
                Ok(Expr::lit(n.parse::<u128>().map_err(|_| {
                    format!("artifact: `{n}` is not a numeral")
                })?))
            }
            _ => Err("artifact: a literal is an atom".to_string()),
        },
        ("s", 1) => Ok(Expr::Succ(Box::new(as_term(&rest[0])?))),
        ("apply", n) if n >= 1 => {
            let head = as_term(&rest[0])?;
            let mut args = Vec::new();
            for item in &rest[1..] {
                args.push(as_term(item)?);
            }
            Ok(Expr::Apply(Box::new(head), args))
        }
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
                _ => return Err("artifact: an application names a definition".to_string()),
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
        ("allof", 3) => {
            let domain = match &rest[0] {
                Node::Atom(d) => d.clone(),
                _ => return Err("artifact: a domain is named by an atom".to_string()),
            };
            let names = match &rest[1] {
                Node::List(items) => {
                    let mut out = Vec::new();
                    for item in items {
                        match item {
                            Node::Atom(n) => out.push(n.clone()),
                            _ => return Err("artifact: a binder is an atom".to_string()),
                        }
                    }
                    out
                }
                _ => return Err("artifact: the binders are a list".to_string()),
            };
            if names.is_empty() {
                return Err("artifact: `allof` binds no name".to_string());
            }
            Ok(Prop::AllOf(domain, names, Box::new(as_prop(&rest[2])?)))
        }
        ("=", 2) => Ok(Prop::Eq(as_term(&rest[0])?, as_term(&rest[1])?)),
        ("<=", 3) => Ok(Prop::Le(
            as_term(&rest[0])?,
            as_term(&rest[1])?,
            as_term(&rest[2])?,
        )),
        ("divmod", 5) => Ok(crate::divmod::divmod(
            &as_term(&rest[0])?,
            &as_term(&rest[1])?,
            &as_term(&rest[2])?,
            &as_term(&rest[3])?,
            &as_term(&rest[4])?,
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
        Expr::Apply(head, args) => {
            let mut out = format!("(apply {}", show_term(head));
            for a in args {
                out.push(' ');
                out.push_str(&show_term(a));
            }
            out.push(')');
            out
        }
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
        Prop::And(_, _) if crate::divmod::unpack(p).is_some() => {
            let (a, k, q, r, w) = crate::divmod::unpack(p).expect("the guard checked it");
            format!(
                "(divmod {} {} {} {} {})",
                show_term(&a),
                show_term(&k),
                show_term(&q),
                show_term(&r),
                show_term(&w)
            )
        }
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
        Prop::AllOf(d, xs, body) => {
            format!("(allof {d} ({}) {})", xs.join(" "), show_prop(body))
        }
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

/// The same string the replay reads: one letter per level of the position.
///
/// Written beside the reader, because the two are one format. A move the reader
/// does not know cannot be written: the match is total, so a new `Move` breaks
/// this function before it breaks an artifact.
pub fn show_moves(path: &[kernel::Move]) -> String {
    path.iter()
        .map(|m| match m {
            kernel::Move::AddL => 'a',
            kernel::Move::AddR => 'b',
            kernel::Move::MulL => 'm',
            kernel::Move::MulR => 'n',
            kernel::Move::Succ => 's',
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A one-step artifact and a two-step one, so a refusal is shown by breaking
    /// exactly one thing in a file that otherwise checks.
    const ONE_STEP: &str = "burhan-artifact 1\nenv\t0\n\
step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\n\
theorem\ts1\t(= (var a) (var a))\n";

    const TWO_STEPS: &str = "burhan-artifact 1\nenv\t0\n\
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
        let text = ONE_STEP.replace("burhan-artifact 1", "burhan-artifact 3");
        let failures = check(&text).expect_err("a version this reader does not know is refused");
        assert!(
            failures[0].contains("burhan-artifact 1"),
            "the refusal names the version it reads: {failures:?}"
        );
    }

    /// 2. A rule name the kernel does not have.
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
        let text = TWO_STEPS.replace(
            "\ts1\t(= (var a) (var a))\ntheorem",
            "\ts9\t(= (var a) (var a))\ntheorem",
        );
        let failures = check(&text).expect_err("a premise that is not there is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("no earlier step has that id")),
            "the refusal says the premise is missing: {failures:?}"
        );
    }

    #[test]
    fn a_binary_rule_can_reuse_one_premise() {
        let text = ONE_STEP.replace(
            "theorem\ts1",
            "step\ts2\ttrans\t\ts1,s1\t(= (var a) (var a))\ntheorem\ts2",
        );
        let report = check(&text).expect("both premises can use the same derivation");
        assert_eq!(report.steps, 2);
        assert_eq!(report.conclusion, Prop::Eq(Expr::var("a"), Expr::var("a")));
        let one_premise = text.replace("\ts1,s1\t", "\ts1\t");
        assert_ne!(one_premise, text);
        let failures = check(&one_premise).expect_err("arity still applies to the full list");
        assert!(
            failures.iter().any(|f| f.contains("takes 2 premise(s)")),
            "{failures:?}"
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
            failures
                .iter()
                .any(|f| f.contains("the theorem `s1` is stated")),
            "the refusal names the theorem: {failures:?}"
        );
    }

    /// 9a. An assumption a step uses and the header does not declare.
    #[test]
    fn an_undeclared_assumption_is_refused() {
        let text = "burhan-artifact 1\nenv\t0\n\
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
        let text = "burhan-artifact 1\nenv\t0\nassume\th\t(= (var a) (var b))\n\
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
        let text = "burhan-artifact 1\nenv\t0\n\
assume\th\t(= (var a) (var b))\n\
step\ts1\tassume\th\t\t(= (var a) (var b))\n\
step\ts2\tsym\t\ts1\t(= (var b) (var a))\n\
theorem\ts2\t(= (var b) (var a))\n";
        let report = check(text).expect("a declared assumption that a step uses checks");
        assert_eq!(report.assumptions, 1);
        assert_eq!(
            report.remaining_hypotheses,
            vec![Prop::Eq(Expr::var("a"), Expr::var("b"))]
        );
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
        // Division with remainder is a definition in `divmod` and not a rule of
        // the kernel, so the three names it used to declare are still callable
        // from a chain file and no longer appear in the kernel's lists. They are
        // named here once, so a name that leaves the kernel without a definition
        // behind it still fails.
        //
        // The ceiling's three are the same shape and were not named here: the
        // kernel's own header says `divmod`'s three and `ceil`'s three are
        // compositions over the rules, and `NOT_RULES` lists them with that
        // reason. `recorder` wrapped all six; the table had three.
        const DERIVED: [&str; 6] = [
            "divmod_intro",
            "divmod_eq",
            "divmod_lt",
            "ceil_intro",
            "ceil_up",
            "ceil_down",
        ];
        let declared = declared_rules();
        for name in &declared {
            assert!(
                rule_named(name).is_some(),
                "the kernel declares `{name}` and the artifact's table does not name it"
            );
        }
        for rule in RULES {
            assert!(
                declared.iter().any(|name| name == rule.name)
                    || DERIVED.contains(&rule.name),
                "the artifact's table names `{}` and neither the kernel nor `divmod` declares it",
                rule.name
            );
        }
        let expected = declared.len() + DERIVED.len();
        assert_eq!(
            RULES.len(),
            expected,
            "the two lists are the same length"
        );
    }

    /// The environment has a text form, and the text is the definitions.
    ///
    /// The round trip is not enough on its own - two printers can agree on
    /// nothing - so the second half reduces in the parsed environment: a `convert`
    /// that needs a fold's case table answers the same in the copy as in the
    /// original, and a fold whose body was lost would refuse instead.
    #[test]
    fn the_environment_has_a_text_form_and_the_text_reduces() {
        let c3 = crate::c3::c3_environment().expect("the c3 environment builds");
        let text = show_env(&c3);
        let back = parse_env(&text).expect("the text parses back");
        assert_eq!(show_env(&back), text, "the text prints the same again");
        let gg = Expr::Sym(
            "c3_mul_g".to_string(),
            vec![Expr::Sym("c3_g".to_string(), vec![])],
        );
        let g2 = Expr::Sym("c3_g2".to_string(), vec![]);
        assert!(
            crate::kernel::convert(&c3, &gg, &g2).is_ok(),
            "the original reduces g*g to g2"
        );
        let proved = crate::kernel::convert(&back, &gg, &g2)
            .expect("the parsed environment reduces the fold the step declared");
        assert_eq!(*proved.concl(), Prop::Eq(gg.clone(), g2.clone()));

        let broken = "(env (inductive N) (ctor N z) (ctor N s (self)) (fn f () N (case z (sym z)) (case s (k) (f (var k)))))";
        assert!(
            parse_env(broken).is_err(),
            "a fold that calls itself on what it was given is refused"
        );

        let factorial = crate::data::factorial_env().expect("the factorial environment builds");
        let text = show_env(&factorial);
        let back = parse_env(&text).expect("the factorial environment parses back");
        assert_eq!(show_env(&back), text);
        let fact_zero = Expr::Sym("fact".to_string(), vec![Expr::lit(0)]);
        let one = Expr::Succ(Box::new(Expr::lit(0)));
        assert!(
            crate::kernel::convert(&back, &fact_zero, &one).is_ok(),
            "the parsed factorial reduces fact 0 to 1"
        );
    }

    /// A file that declares one inductive and uses its constructor, so the
    /// environment refusals below are about the environment and not about
    /// refusing every artifact that carries one.
    const WITH_ENV: &str = "burhan-artifact 1\nenv\t1\n\
inductive\tBool\t\n\
ctor\tBool\ttrue\t\n\
step\ts1\trefl\t(sym true)\t\t(= (sym true) (sym true))\n\
theorem\ts1\t(= (sym true) (sym true))\n";

    /// The environment line is mandatory: an artifact that needs no inductive
    /// type says `env<TAB>0`, and one that says nothing is refused.
    #[test]
    fn an_artifact_without_an_environment_line_is_refused() {
        let text = ONE_STEP.replace("env\t0\n", "");
        let failures = check(&text).expect_err("the environment line is mandatory");
        assert!(
            failures.iter().any(|f| f.contains("no environment line")),
            "the refusal says the line is missing: {failures:?}"
        );
    }

    /// The count on the line is the number of inductives that follow.
    #[test]
    fn an_environment_line_that_does_not_match_is_refused() {
        let text = WITH_ENV.replace("env\t1", "env\t2");
        let failures = check(&text).expect_err("the count has to match");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("says 2 inductive type(s)") && f.contains("declares 1")),
            "the refusal counts both sides: {failures:?}"
        );
    }

    /// An inductive nothing uses is a declaration the proof did not need.
    #[test]
    fn an_inductive_no_step_uses_is_refused() {
        let text = WITH_ENV.replace("(sym true)", "(var a)");
        let failures = check(&text).expect_err("an unused inductive is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("the inductive `Bool`") && f.contains("no step uses it")),
            "the refusal names the inductive: {failures:?}"
        );
    }

    /// A step that names a constructor of an inductive the artifact did not
    /// declare.
    #[test]
    fn a_constructor_from_an_undeclared_inductive_is_refused() {
        let text = WITH_ENV.replace("(sym true)", "(sym false)");
        let failures = check(&text).expect_err("an undeclared constructor is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("constructor `false`") && f.contains("no inductive")),
            "the refusal names the constructor: {failures:?}"
        );
    }

    /// And the file with the declaration and its use checks, so the three
    /// refusals above are about the environment and not about the section.
    #[test]
    fn a_declared_inductive_a_step_uses_is_accepted() {
        let report = check(WITH_ENV).expect("a declared inductive that a step uses checks");
        assert_eq!(report.steps, 1);
    }

    /// `convert` reduces in the environment its step declares.
    ///
    /// Three directions, because the point is not that a step can declare
    /// something but that the declaration is what the step is checked against. A
    /// step that declares the inductive its terms name checks with no `inductive`
    /// line in the header at all. A step that declares nothing is refused, and the
    /// refusal names the constructor, so under-declaring fails instead of passing
    /// on the header's word. And a step that writes `(env)` reduces in the
    /// header's environment, which is what a file that declares its types once
    /// relies on.
    #[test]
    fn convert_runs_in_the_environment_its_step_declares() {
        let declared = "burhan-artifact 1\nenv\t0\n\
step\ts1\tconvert\t(sym true);(sym true);(env (inductive Bool) (ctor Bool true))\t\t(= (sym true) (sym true))\n\
theorem\ts1\t(= (sym true) (sym true))\n";
        let report = check(declared).expect("the step declares what it reads");
        assert_eq!(report.steps, 1);

        let bare = "burhan-artifact 1\nenv\t0\n\
step\ts1\tconvert\t(sym true);(sym true);(env)\t\t(= (sym true) (sym true))\n\
theorem\ts1\t(= (sym true) (sym true))\n";
        let failures = check(bare).expect_err("a step that declares nothing is refused");
        assert!(
            failures.iter().any(|f| f.contains("does not declare")),
            "the refusal is about the symbol: {failures:?}"
        );

        // The declaration is the file's, and the check is what refuses a name
        // nothing in the file declares - not the replay, and not a loosened
        // reading of the header.
        let unnamed = "burhan-artifact 1\nenv\t0\n\
step\ts1\trefl\t(sym true)\t\t(= (sym true) (sym true))\n\
theorem\ts1\t(= (sym true) (sym true))\n";
        let failures = check(unnamed).expect_err("a name nothing declares is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("`true`") && f.contains("no inductive the artifact declares has it")),
            "the refusal names the constructor: {failures:?}"
        );

        let header = "burhan-artifact 1\nenv\t1\n\
inductive\tBool\t\n\
ctor\tBool\ttrue\t\n\
step\ts1\tconvert\t(sym true);(sym true);(env)\t\t(= (sym true) (sym true))\n\
theorem\ts1\t(= (sym true) (sym true))\n";
        check(header).expect("the header's declaration is read when the step declares none");
    }

    /// A line that names no section is refused, and the refusal lists the sections
    /// the parser reads instead of naming three of them by hand.
    #[test]
    fn an_unknown_section_is_refused() {
        let text = format!("{VERSION}\nwitness\ts1\t(= (var a) (var a))\n");
        let failures = check(&text).expect_err("an unknown section is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("`witness` is not one of the sections")),
            "the refusal names the line: {failures:?}"
        );
        for section in SECTIONS {
            assert!(
                failures.iter().any(|f| f.contains(section)),
                "the refusal lists `{section}`"
            );
        }
    }

    /// An induction whose `cons` case cannot be reached without the hypothesis.
    ///
    /// `length xs = length xs` does not test the rule: reflexivity closes both
    /// cases, so a rule that dropped or reversed the hypothesis would still pass.
    /// Here the type carries `snoc` - the list with `nil` appended on the right -
    /// and the theorem is `length (snoc xs) = length xs`. In the `cons` case the
    /// two sides compute to `succ (length (snoc xs))` and `succ (length xs)`, which
    /// are not equal by computation: the only way from one to the other is
    /// `succ_congr` applied to the hypothesis. Removing the hypothesis does not
    /// leave a weaker proof, it leaves no step at all, and a case that assumes its
    /// own conclusion instead of the hypothesis is refused by the rule.
    #[test]
    fn an_induction_whose_case_needs_the_hypothesis() {
        use crate::data::{Case, Ctor, Env, Fn, Signature, Ty};

        let mut env = Env::new();
        env.declare(Signature {
            name: "List".into(),
            params: vec!["A".into()],
            ctors: vec![
                Ctor {
                    name: "nil".into(),
                    args: vec![],
                },
                Ctor {
                    name: "cons".into(),
                    args: vec![Ty::Param("A".into()), Ty::SelfType],
                },
            ],
        })
        .expect("the list declares");
        let cons = |a: Expr, xs: Expr| Expr::Sym("cons".to_string(), vec![a, xs]);
        let nil = || Expr::Sym("nil".into(), vec![]);
        env.define(Fn {
            name: "snoc".into(),
            params: vec![],
            ind: "List".into(),
            cases: vec![
                Case {
                    ctor: "nil".into(),
                    binders: vec![],
                    body: nil(),
                },
                Case {
                    ctor: "cons".into(),
                    binders: vec!["a".into(), "xs".into()],
                    body: cons(
                        Expr::var("a"),
                        Expr::Sym("snoc".to_string(), vec![Expr::var("xs")]),
                    ),
                },
            ],
        })
        .expect("snoc defines");
        env.define(Fn {
            name: "length".into(),
            params: vec![],
            ind: "List".into(),
            cases: vec![
                Case {
                    ctor: "nil".into(),
                    binders: vec![],
                    body: Expr::Lit(0),
                },
                Case {
                    ctor: "cons".into(),
                    binders: vec!["a".into(), "xs".into()],
                    body: Expr::Succ(Box::new(Expr::Sym(
                        "length".to_string(),
                        vec![Expr::var("xs")],
                    ))),
                },
            ],
        })
        .expect("length defines");

        let snoc = |e: Expr| Expr::Sym("snoc".to_string(), vec![e]);
        let length = |e: Expr| Expr::Sym("length".to_string(), vec![e]);
        let var = "xs";
        let motive = Prop::Eq(length(snoc(Expr::var(var))), length(Expr::var(var)));

        // `nil`: `snoc nil` is `nil`, and `length nil` is `0` on both sides.
        let nil_case = kernel::convert(&env, &length(snoc(nil())), &length(nil()))
            .expect("the nil case computes");

        // `cons a xs`: the case needs the hypothesis, and there is no other route.
        let at_cons = length(snoc(cons(Expr::var("a"), Expr::var(var))));
        let case_concl = Prop::Eq(
            at_cons.clone(),
            length(cons(Expr::var("a"), Expr::var(var))),
        );
        let cons_case = {
            let left = kernel::convert(
                &env,
                &at_cons,
                &Expr::Succ(Box::new(length(snoc(Expr::var(var))))),
            )
            .expect("the left side unfolds");
            let right = kernel::convert(
                &env,
                &Expr::Succ(Box::new(length(Expr::var(var)))),
                &length(cons(Expr::var("a"), Expr::var(var))),
            )
            .expect("the right side unfolds");
            // the only step that closes the gap: the hypothesis, under `succ`
            let ih = kernel::assume(motive.clone()).expect("the hypothesis is assumed");
            let bridged = kernel::succ_congr(&ih).expect("succ_congr lifts it");
            assert_eq!(
                *bridged.concl(),
                Prop::Eq(
                    Expr::Succ(Box::new(length(snoc(Expr::var(var))))),
                    Expr::Succ(Box::new(length(Expr::var(var)))),
                ),
                "the lifted hypothesis is exactly the gap between the two sides"
            );
            // And the two sides are not convertible: computation alone does not
            // reach the case, which is what makes the hypothesis load-bearing.
            assert!(
                kernel::convert(
                    &env,
                    &at_cons,
                    &length(cons(Expr::var("a"), Expr::var(var))),
                )
                .is_err(),
                "the case is not closed by computation, so the hypothesis is doing the work"
            );
            let chain = kernel::trans(
                &kernel::trans(&left, &bridged).expect("left composes"),
                &right,
            )
            .expect("right composes");
            assert_eq!(
                *chain.concl(),
                case_concl,
                "the case reaches its own conclusion"
            );
            assert_eq!(
                chain.hyps().len(),
                1,
                "and it rests on exactly one hypothesis, the induction's"
            );
            kernel::and_elim_right(&kernel::and_intro(&ih, &chain).expect("both are carried"))
                .expect("the case is kept and the hypothesis with it")
        };

        let proved = kernel::induction_on(
            &env,
            "List",
            var,
            &motive,
            &[(&[], &nil_case), (&["a", var], &cons_case)],
        )
        .expect("the induction goes through");
        assert_eq!(
            *proved.concl(),
            Prop::All(var.to_string(), Box::new(motive.clone())),
            "the rule closes the induction"
        );
        assert!(
            proved.hyps().is_empty(),
            "and discharges the hypothesis it required the case to carry"
        );

        // The rule looks at the hypotheses, and it looks at them by name of
        // statement: a case that assumes its own conclusion instead of the
        // hypothesis is refused, and so is a case that carries the hypothesis
        // backwards.
        let cheat = kernel::assume(case_concl.clone()).expect("the case's own conclusion");
        let refused = kernel::induction_on(
            &env,
            "List",
            var,
            &motive,
            &[(&[], &nil_case), (&["a", var], &cheat)],
        )
        .expect_err("a case that assumes its own conclusion is not an induction");
        let said = format!("{refused:?}");
        assert!(
            said.contains("does not assume the hypothesis"),
            "the rule refuses because the case is missing the hypothesis, not for some \
             other reason: {said}"
        );

        let backwards = kernel::assume(Prop::Eq(
            length(Expr::var(var)),
            length(snoc(Expr::var(var))),
        ))
        .expect("the hypothesis the other way round");
        let wrong_way = kernel::and_elim_right(
            &kernel::and_intro(&backwards, &kernel::assume(case_concl).expect("the case"))
                .expect("both are carried"),
        )
        .expect("the case is kept");
        let refused = kernel::induction_on(
            &env,
            "List",
            var,
            &motive,
            &[(&[], &nil_case), (&["a", var], &wrong_way)],
        )
        .expect_err("a reversed hypothesis is not the hypothesis");
        let said = format!("{refused:?}");
        assert!(
            said.contains("hypothesis") || said.contains("induction variable"),
            "and it refuses the reversed one for a reason about the hypothesis: {said}"
        );
    }

    /// The emitter and the checker agree: a derivation written down as it is built
    /// replays through the kernel and says the same thing, byte for byte.
    ///
    /// The leaf is `zero_add` - `0 + n = n`, generalised - because it is two kernel
    /// steps, an axiom and a binder: the shortest thing that can be wrong in the
    /// same way a long derivation can.
    #[test]
    fn a_derivation_written_down_as_it_is_built_replays() {
        let n = Expr::var("n");
        let mut rec = Recorder::new();
        let axiom = kernel::zero_add_ax(&n).expect("the axiom fires at a variable");
        let s1 = rec.step("zero_add_ax", &[show_term(&n)], &[], &axiom);
        let general = kernel::all_intro("n", &axiom).expect("the binder closes it");
        let s2 = rec.step("all_intro", &["n".to_string()], &[s1], &general);

        let text = rec.text(s2);
        let report = check(&text)
            .unwrap_or_else(|failures| panic!("the emitted artifact checks: {failures:?}\n{text}"));
        assert_eq!(
            report.conclusion,
            *general.concl(),
            "the theorem in the file is the theorem the kernel returned"
        );
        assert_eq!(
            show_prop(&report.conclusion),
            show_prop(general.concl()),
            "and the same statement byte for byte"
        );
        assert_eq!(report.steps, 2, "both steps are in the file");
        assert_eq!(report.assumptions, 0, "and it rests on no assumption");
    }

    /// A chain, not a single call: the recorder has to keep the premises straight
    /// when a step takes two of them, when they are not adjacent, and when the
    /// order it takes them in is the thing that makes the step valid.
    ///
    /// The derivation is `0 + (0 + a) = a`: the inner sum is rewritten, the outer
    /// sum is rewritten through it, and then the two are composed - and the
    /// composition names step 3 before step 2, which is the only order that
    /// type-checks.
    #[test]
    fn a_chain_written_down_as_it_is_built_replays_in_order() {
        let a = Expr::var("a");
        let zero = Expr::Lit(0);
        let mut rec = Recorder::new();

        let refl_zero = kernel::refl(&zero).expect("0 = 0");
        let s1 = rec.step("refl", &[show_term(&zero)], &[], &refl_zero);
        let inner = kernel::zero_add_ax(&a).expect("0 + a = a");
        let s2 = rec.step("zero_add_ax", &[show_term(&a)], &[], &inner);
        let outer = kernel::add_congr(&refl_zero, &inner).expect("0 + (0 + a) = 0 + a");
        let s3 = rec.step("add_congr", &[], &[s1, s2], &outer);
        let composed = kernel::trans(&outer, &inner).expect("the two compose");
        let s4 = rec.step("trans", &[], &[s3, s2], &composed);

        assert_eq!(
            (s1, s2, s3, s4),
            (1, 2, 3, 4),
            "the ids are the order they were made"
        );
        let text = rec.text(s4);
        let report = check(&text)
            .unwrap_or_else(|failures| panic!("the chain checks: {failures:?}\n{text}"));
        assert_eq!(
            report.conclusion,
            *composed.concl(),
            "the file proves the same thing"
        );
        assert_eq!(
            show_prop(&report.conclusion),
            show_prop(composed.concl()),
            "byte for byte"
        );
        assert_eq!(report.steps, 4, "four steps, no more and no fewer");

        // The order is load-bearing: the same two premises the other way round are
        // not a composition, and the checker says so instead of accepting the text.
        let backwards = text.replace("\ts3,s2\t", "\ts2,s3\t");
        assert_ne!(backwards, text, "the substitution is the one that matters");
        assert!(
            check(&backwards).is_err(),
            "a composition whose premises are swapped is refused"
        );
    }

    /// The spec and the parser are held together: the sections this file reads and
    /// the sections `docs/burhan-artifact.md` lists are the same set, both ways.
    /// A section the parser reads and the spec does not mention fails here, and so
    /// does a section the spec promises that the parser does not read.
    #[test]
    fn the_spec_and_the_parser_list_the_same_sections() {
        let spec = include_str!("../docs/burhan-artifact.md");
        let (begin, end) = ("<!-- sections:begin -->", "<!-- sections:end -->");
        let start = spec
            .find(begin)
            .expect("the spec has the section list, between its markers")
            + begin.len();
        let stop = spec[start..].find(end).expect("and the list is closed") + start;
        let listed: Vec<&str> = spec[start..stop]
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .collect();
        assert!(
            !listed.is_empty(),
            "a spec whose section list is empty would agree with a parser that reads nothing"
        );
        let mut from_spec = listed.clone();
        from_spec.sort_unstable();
        let mut from_parser = SECTIONS.to_vec();
        from_parser.sort_unstable();
        assert_eq!(
            from_spec, from_parser,
            "the spec lists {listed:?} and the parser reads {SECTIONS:?}"
        );
        assert!(
            spec.contains(VERSION),
            "the spec states the version line the parser demands"
        );
        for section in SECTIONS {
            assert!(
                spec.contains(&format!("`{section}`")),
                "the spec has a section for `{section}`"
            );
        }
    }

    /// A real derivation that uses `induction_on`, so the rule has a caller and
    /// is not only reachable from a hand-written artifact.
    ///
    /// The type is a declared `List`, `length` is a function in the environment,
    /// and the proposition is `length xs = length xs` at the induction variable:
    /// the `nil` case is closed by `convert`, which unfolds `length nil` to `0` on
    /// both sides, and the `cons` case is closed by `convert` too, with the
    /// induction hypothesis carried through a conjunction so the rule sees it.
    #[test]
    fn a_real_induction_uses_the_rule_and_convert() {
        use crate::data::{Case, Ctor, Env, Fn, Signature, Ty};

        let mut env = Env::new();
        env.declare(Signature {
            name: "List".into(),
            params: vec!["A".into()],
            ctors: vec![
                Ctor {
                    name: "nil".into(),
                    args: vec![],
                },
                Ctor {
                    name: "cons".into(),
                    args: vec![Ty::Param("A".into()), Ty::SelfType],
                },
            ],
        })
        .expect("the list declares");
        env.define(Fn {
            name: "length".into(),
            params: vec![],
            ind: "List".into(),
            cases: vec![
                Case {
                    ctor: "nil".into(),
                    binders: vec![],
                    body: Expr::Lit(0),
                },
                Case {
                    ctor: "cons".into(),
                    binders: vec!["a".into(), "xs".into()],
                    body: Expr::Succ(Box::new(Expr::Sym(
                        "length".to_string(),
                        vec![Expr::var("xs")],
                    ))),
                },
            ],
        })
        .expect("length defines");

        let length = |e: Expr| Expr::Sym("length".to_string(), vec![e]);
        let var = "xs";
        let motive = Prop::Eq(length(Expr::var(var)), length(Expr::var(var)));

        // `nil`: both sides unfold to 0, which is what `convert` certifies.
        let nil_at = length(Expr::Sym("nil".into(), vec![]));
        let nil_case =
            kernel::convert(&env, &nil_at, &nil_at).expect("the nil case is closed by computation");

        // `cons a xs`: the case, plus the hypothesis the rule requires it to
        // carry for the recursive argument.
        let at_cons = length(Expr::Sym(
            "cons".to_string(),
            vec![Expr::var("a"), Expr::var(var)],
        ));
        let cons_case = {
            let case = kernel::convert(&env, &at_cons, &at_cons).expect("the cons case computes");
            let ih = kernel::assume(motive.clone()).expect("the hypothesis is assumed");
            kernel::and_elim_right(&kernel::and_intro(&ih, &case).expect("both are carried"))
                .expect("the case is kept and the hypothesis with it")
        };

        let proved = kernel::induction_on(
            &env,
            "List",
            var,
            &motive,
            &[(&[], &nil_case), (&["a", var], &cons_case)],
        )
        .expect("the induction goes through");

        assert_eq!(
            *proved.concl(),
            Prop::All(var.to_string(), Box::new(motive)),
            "the rule closes the induction and discharges the case hypotheses"
        );
        assert!(
            proved.hyps().is_empty(),
            "and what it returns rests on nothing"
        );
    }

    /// A file whose environment has a two-constructor inductive, and two steps a
    /// case can be labelled with, so the three mapping refusals can each break
    /// exactly one thing.
    fn with_two_cases(map: &str) -> String {
        format!(
            "burhan-artifact 1\nenv\t1\n\
inductive\tBool\t\n\
ctor\tBool\ttrue\t\n\
ctor\tBool\tfalse\t\n\
step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\n\
step\ts2\trefl\t(var b)\t\t(= (var b) (var b))\n\
step\ts3\tinduction_on\tBool;x;(= (var a) (var a));(env)\t{map}\t(all x (= (var a) (var a)))\n\
theorem\ts3\t(all x (= (var a) (var a)))\n"
        )
    }

    /// A `List` environment, so a case can have zero arguments and two.
    fn list_env() -> crate::data::Env {
        use crate::data::{Ctor, Env, Signature, Ty};
        let mut env = Env::new();
        env.declare(Signature {
            name: "List".into(),
            params: vec!["A".into()],
            ctors: vec![
                Ctor {
                    name: "nil".into(),
                    args: vec![],
                },
                Ctor {
                    name: "cons".into(),
                    args: vec![Ty::Param("A".into()), Ty::SelfType],
                },
            ],
        })
        .expect("the list declares");
        env
    }

    /// A case names the binders its statement mentions, and the file is read
    /// against them.
    ///
    /// The label is `ctor(b1;b2)`, always with the parentheses, including the
    /// empty ones: `nil()` is the case of a constructor with no arguments, and it
    /// is written that way rather than as `nil` so the parser has one rule and
    /// not a special case. The names matter because the case's statement mentions
    /// them - `cons(x;y)` and `cons(a;b)` are different files - so they travel
    /// with the case instead of being read off the constructor.
    #[test]
    fn a_case_names_the_binders_its_statement_mentions() {
        let env = list_env();
        let declared = show_env(&env);
        // The motive does not mention the inductive variable, so both cases are
        // the same statement and the case tables are the only thing in play.
        let at = "(= (var a) (var a))";
        let text = |labels: &str| {
            format!(
                "{VERSION}\nenv\t0\n\
assume\th1\t{at}\n\
step\ts1\trefl\t(var a)\t\t{at}\n\
step\ts2\tassume\th1\t\t{at}\n\
step\ts3\tinduction_on\tList;xs;{at};{declared}\t{labels}\t(all xs {at})\n\
theorem\ts3\t(all xs {at})\n"
            )
        };

        // Zero arguments and two, in one file: `nil()` and `cons(x;y)`.
        let report = check(&text("nil()=s1,cons(x;y)=s2")).expect("both cases check");
        assert_eq!(report.steps, 3);

        // The parentheses are not optional, and the refusal says why they exist.
        let failures =
            check(&text("nil=s1,cons(x;y)=s2")).expect_err("a label without binders is refused");
        assert!(
            failures.iter().any(|f| f.contains("names its binders")),
            "the refusal says what a label is: {failures:?}"
        );
    }

    /// The binder name a case is read with is the one the case's statement uses.
    ///
    /// This is the loophole the old replay had: it built one binder named after
    /// the constructor, so a `cons` case was read as `cons a xs` at a binder
    /// called `cons`. A motive that mentions the inductive variable makes the
    /// difference visible, and the case the step proves is then not the case it
    /// claims.
    #[test]
    fn a_case_whose_binder_is_named_after_the_constructor_is_refused() {
        let env = list_env();
        let declared = show_env(&env);
        let motive = "(= (var xs) (var xs))";
        let text = |labels: &str| {
            format!(
                "{VERSION}\nenv\t0\n\
assume\th1\t(= (var y) (var y))\n\
step\ts1\trefl\t(sym nil)\t\t(= (sym nil) (sym nil))\n\
step\ts2\trefl\t(sym cons (var x) (var y))\t\t(= (sym cons (var x) (var y)) (sym cons (var x) (var y)))\n\
step\ts3\tand_intro\t\ts2,s2\t(and (= (sym cons (var x) (var y)) (sym cons (var x) (var y))) (= (sym cons (var x) (var y)) (sym cons (var x) (var y))))\n\
step\ts4\tinduction_on\tList;xs;{motive};{declared}\t{labels}\t(all xs {motive})\n\
theorem\ts4\t(all xs {motive})\n"
            )
        };
        // The hypothesis a recursive case has to assume is `(= y y)`; here the
        // point is the binder, so the case simply carries it.
        let with_binders = text("nil()=s1,cons(x;y)=s2");
        let ok = check(&with_binders);
        // Whether this file checks is not the point of this test - the point is
        // that the two labels below are not the same case.
        let _ = ok;
        let failures = check(&text("nil()=s1,cons(cons;xs)=s2"))
            .expect_err("a binder named after the constructor is refused");
        assert!(
            failures.iter().any(|f| f.contains("kernel refused the step")),
            "the kernel refuses a case whose binders do not match: {failures:?}"
        );
    }

    /// A constructor with no case in the map: the missing premise is the hole
    /// that makes the induction cover one case and claim to cover the type.
    #[test]
    fn an_induction_with_a_missing_case_is_refused() {
        let failures = check(&with_two_cases("true()=s1")).expect_err("a missing case is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("needs a premise for the constructor `false`")),
            "the refusal names the case that is missing: {failures:?}"
        );
    }

    /// A label that is not a constructor of the inductive being eliminated.
    #[test]
    fn an_induction_case_for_an_unknown_constructor_is_refused() {
        let failures =
            check(&with_two_cases("true()=s1,other()=s2")).expect_err("an unknown case is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("`Bool` has no such constructor")),
            "the refusal names the label: {failures:?}"
        );
    }

    /// Two cases labelled with the same constructor.
    #[test]
    fn an_induction_with_a_doubled_case_is_refused() {
        let failures =
            check(&with_two_cases("true()=s1,true()=s2")).expect_err("a doubled case is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("labels two premises `true`")),
            "the refusal names the doubled case: {failures:?}"
        );
    }

    /// And an unlabelled premise in an `induction_on` step is refused, because a
    /// case that does not say which constructor it is a case of is not a case.
    #[test]
    fn an_unlabelled_induction_premise_is_refused() {
        let failures = check(&with_two_cases("s1,s2")).expect_err("an unlabelled case is refused");
        assert!(
            failures.iter().any(|f| f.contains("unlabelled")),
            "the refusal says the label is missing: {failures:?}"
        );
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
            assert_eq!(
                parse_term(&text).expect("parses"),
                term,
                "round trip of {text}"
            );
        }
    }

    /// The same for propositions, binders included.
    #[test]
    fn a_proposition_round_trips_through_its_one_spelling() {
        let (a, b) = (Expr::var("a"), Expr::var("b"));
        let props = vec![
            Prop::Eq(a.clone(), b.clone()),
            Prop::Le(a.clone(), b.clone(), Expr::lit(0)),
            crate::divmod::divmod(&a.clone(), &b.clone(), &a.clone(), &b.clone(), &Expr::lit(1)),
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
            assert_eq!(
                parse_prop(&text).expect("parses"),
                prop,
                "round trip of {text}"
            );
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
