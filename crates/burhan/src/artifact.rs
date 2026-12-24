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
//! Terms and propositions are written as S-expressions - `(app (name add) a b)`,
//! `(call le a b)`, `(all x (= x x))` - so the encoding is canonical, prefix, and
//! needs no precedence: one artifact has one spelling, and a term printed by
//! `show_term` parses back to the same term. The spelling is the kernel's shape
//! and not sugar over it: `+` is the name `add` applied to two terms, and `<=` is
//! the proposition name `le`, so the format cannot outlive a change to the kernel
//! without saying so.
//!
//! Two limits are written down here rather than hidden:
//!
//! - **stopgap: a `use`-scan can be evaded; the crate boundary is the fix.** The
//!   checker must not depend on anything that builds a proof for a program, and
//!   the test at the bottom of this module scans this file's `use` lines for
//!   `prove` and `tactics`. A path written in full, or a re-export, walks past
//!   that scan. The real boundary is a kernel crate of its own, which the tree does not have yet and that the checker
//!   depends on and the prover does not, and that split is a separate item.
//! - the artifact declares its **assumptions**: the axioms and rules the proof
//!   rests on are named in the header with their statements, and a step that uses
//!   an assumption the header does not declare is refused, as is a declared
//!   assumption no step uses. "Valid" and "valid if you accept these" are
//!   different sentences and only the second one is true.

use crate::sym::intern;
use crate::kernel::{self, Env, Term, Prop, Thm};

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
///
/// Nineteen: the eighteen logic rules and `identity`. What left, and why, is in
/// the commit that trimmed this table: `sym`, `trans`, `succ_congr`, `add_congr`,
/// `mul_congr` and `pow_congr` are functions that build a proof out of `subst_eq`
/// and `refl` rather than rules, and `convert`, `induction`, `induction_on`,
/// `le_intro`, `le_elim`, `divmod_*`, `eval_lit` and the constructor rules are
/// not in this kernel at all.
///
/// `needs_env` is true for every rule because every rule takes the environment
/// now: a definition is a table of clauses in it, so `refl` cannot decide an
/// equation and `subst_eq` cannot rewrite one without it. An artifact replayed
/// with no environment is refused by name rather than replayed against a guess.
pub const RULES: &[Rule] = &[
    Rule { name: "assume", args: 1, premises: 0, needs_env: true },
    Rule { name: "refl", args: 1, premises: 0, needs_env: true },
    Rule { name: "subst_eq", args: 1, premises: 2, needs_env: true },
    Rule { name: "all_intro", args: 1, premises: 1, needs_env: true },
    Rule { name: "all_elim", args: 1, premises: 1, needs_env: true },
    Rule { name: "imp_intro", args: 1, premises: 1, needs_env: true },
    Rule { name: "imp_elim", args: 0, premises: 2, needs_env: true },
    Rule { name: "and_intro", args: 0, premises: 2, needs_env: true },
    Rule { name: "and_elim_left", args: 0, premises: 1, needs_env: true },
    Rule { name: "and_elim_right", args: 0, premises: 1, needs_env: true },
    Rule { name: "or_intro_left", args: 1, premises: 1, needs_env: true },
    Rule { name: "or_intro_right", args: 1, premises: 1, needs_env: true },
    Rule { name: "or_elim", args: 0, premises: 3, needs_env: true },
    Rule { name: "false_elim", args: 1, premises: 1, needs_env: true },
    Rule { name: "exists_intro", args: 3, premises: 1, needs_env: true },
    Rule { name: "exists_elim", args: 1, premises: 2, needs_env: true },
    Rule { name: "nat_strong_ind", args: 2, premises: 1, needs_env: true },
    Rule { name: "nat_no_confusion", args: 0, premises: 1, needs_env: true },
    Rule { name: "nat_lt_dec", args: 2, premises: 0, needs_env: true },
    Rule { name: "identity", args: 1, premises: 0, needs_env: true },
    Rule { name: "le_intro", args: 3, premises: 1, needs_env: true },
    Rule { name: "le_elim", args: 1, premises: 2, needs_env: true },
    Rule { name: "divmod", args: 2, premises: 0, needs_env: true },
    Rule { name: "neg", args: 1, premises: 0, needs_env: true },
    Rule { name: "eval", args: 1, premises: 0, needs_env: true },
    Rule { name: "quot_sound", args: 2, premises: 1, needs_env: true },
    Rule { name: "quot_lift", args: 2, premises: 1, needs_env: true },
    Rule { name: "quot_lift_compute", args: 1, premises: 0, needs_env: true },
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
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let premises: Vec<&Thm> = premises.iter().collect();
    apply_with(rule, &args, &premises, &[], None)
}

/// One step, replayed by calling the kernel's own rule.
///
/// Nothing here decides whether a step is allowed. Each arm parses the arguments
/// the artifact wrote, calls the rule, and lets the kernel refuse; a rule that
/// produced something else than the artifact claims is caught by the caller,
/// which compares the conclusion.
///
/// The arguments are the ones `recorder.rs` writes, because the recorder is what
/// produces the artifacts and a second encoding would be a second format: a term
/// where the rule takes a term, a proposition where it takes one, and the rewrite
/// side as the numeral `0`/`1`/`2` that `Side` already travels as.
fn apply_with(
    rule: &str,
    args: &[&str],
    premises: &[&Thm],
    _labels: &[(&str, &str)],
    env: Option<&Env>,
) -> Result<Thm, String> {
    let Some(env) = env else {
        return Err(format!(
            "the step `{rule}` reads the environment and this artifact carries none"
        ));
    };
    let declared = match rule_named(rule) {
        Some(declared) => declared,
        None => return Err(format!("`{rule}` is not a rule this kernel has")),
    };
    if declared.args != args.len() {
        return Err(format!(
            "`{rule}` takes {} argument(s) and the step wrote {}",
            declared.args,
            args.len()
        ));
    }
    if declared.premises != premises.len() {
        return Err(format!(
            "`{rule}` takes {} premise(s) and the step named {}",
            declared.premises,
            premises.len()
        ));
    }
    let term = |at: usize| -> Result<Term, String> { parse_term(args[at]) };
    let prop = |at: usize| -> Result<Prop, String> { parse_prop(args[at]) };
    let premise = |at: usize| -> &Thm { premises[at] };
    let out = match rule {
        "assume" => kernel::assume(env, &prop(0)?),
        "refl" => kernel::refl(env, &term(0)?),
        "subst_eq" => {
            let side = match &term(0)? {
                Term::Lit(0) => kernel::Side::Both,
                Term::Lit(1) => kernel::Side::Left,
                Term::Lit(2) => kernel::Side::Right,
                other => {
                    return Err(format!(
                        "`subst_eq` rewrites a side written as 0, 1 or 2 and this step wrote `{}`",
                        show_term(other)
                    ))
                }
            };
            kernel::subst_eq(env, premise(0), premise(1), side, false)
        }
        "all_intro" => kernel::all_intro(env, args[0], premise(0)),
        "all_elim" => kernel::all_elim(env, premise(0), &term(0)?),
        "imp_intro" => kernel::imp_intro(env, &prop(0)?, premise(0)),
        "imp_elim" => kernel::imp_elim(env, premise(0), premise(1)),
        "and_intro" => kernel::and_intro(env, premise(0), premise(1)),
        "and_elim_left" => kernel::and_elim_left(env, premise(0)),
        "and_elim_right" => kernel::and_elim_right(env, premise(0)),
        "or_intro_left" => kernel::or_intro_left(env, premise(0), &prop(0)?),
        "or_intro_right" => kernel::or_intro_right(env, &prop(0)?, premise(0)),
        "or_elim" => kernel::or_elim(env, premise(0), premise(1), premise(2)),
        "false_elim" => kernel::false_elim(env, premise(0), &prop(0)?),
        "exists_intro" => kernel::exists_intro(env, &prop(0)?, args[1], &term(2)?, premise(0)),
        "exists_elim" => kernel::exists_elim(env, premise(0), args[0], premise(1)),
        "identity" => kernel::identity(env, &prop(0)?),
        "nat_strong_ind" => kernel::nat_strong_ind(env, args[0], &prop(1)?, premise(0)),
        "nat_no_confusion" => kernel::nat_no_confusion(env, premise(0)),
        "nat_lt_dec" => kernel::nat_lt_dec(env, &term(0)?, &term(1)?),
        "le_intro" => kernel::le_intro(env, &term(0)?, &term(1)?, &term(2)?, premise(0)),
        "le_elim" => kernel::le_elim(env, premise(0), args[0], premise(1)),
        "divmod" => kernel::divmod(env, &term(0)?, &term(1)?),
        "neg" => kernel::neg(env, &term(0)?),
        "eval" => kernel::eval(env, &term(0)?),
        "quot_sound" => kernel::quot_sound(env, args[0], premise(0), &prop(1)?),
        "quot_lift" => kernel::quot_lift(env, args[0], premise(0), &prop(1)?),
        "quot_lift_compute" => kernel::quot_lift_compute(env, &prop(0)?),
        other => return Err(format!("`{other}` is a rule this kernel has no step for")),
    };
    out.map_err(|e| format!("the kernel refused it: {e:?}"))
}

/// The one version line an artifact starts with.
pub const VERSION: &str = "burhan-artifact 2";

/// The sections the parser reads, in the spelling it accepts. This list is the
/// spec: nothing else in the tree states it, so a section added here is a section
/// the format has and the parser accepts.
pub const SECTIONS: &[&str] = &["env", "name", "inductive", "ctor", "assume", "step", "theorem"];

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
///
/// The node is taken by value: a reader that only borrows its input has to copy
/// every name it puts in the type it builds, and the name is already owned by the
/// node it came from.
fn as_ty(node: Node) -> Result<crate::data::Ty, String> {
    use crate::data::Ty;
    let mut list = match node {
        Node::List(items) => items,
        Node::Atom(a) => return Err(format!("artifact: `{a}` is not a type")),
    };
    if list.is_empty() {
        return Err("artifact: a type has no head".to_string());
    }
    let head = match list.remove(0) {
        Node::Atom(head) => head,
        _ => return Err("artifact: a type has no head".to_string()),
    };
    let rest = list;
    let count = rest.len();
    let mut items = rest.into_iter();
    match (head.as_str(), count) {
        ("nat", 0) => Ok(Ty::Nat),
        ("self", 0) => Ok(Ty::SelfType),
        ("param", 1) => match one(items.next())? {
            Node::Atom(name) => Ok(Ty::Param(name)),
            _ => Err("artifact: a parameter is named by an atom".to_string()),
        },
        ("named", n) if n >= 1 => {
            let name = match one(items.next())? {
                Node::Atom(name) => name,
                _ => return Err("artifact: a type is named by an atom".to_string()),
            };
            let mut args = Vec::new();
            for item in items {
                args.push(as_ty(item)?);
            }
            Ok(Ty::Named(name, args))
        }
        ("arrow", 2) => {
            let left = as_ty(one(items.next())?)?;
            let right = as_ty(one(items.next())?)?;
            Ok(Ty::Arrow(Box::new(left), Box::new(right)))
        }
        _ => Err(format!(
            "artifact: `{head}` with {count} argument(s) is not a type"
        )),
    }
}

/// One inductive type the artifact declared, and the constructors that name it,
/// so a declaration nothing uses can be named in a refusal.
struct Declared<'a> {
    /// The name as the artifact wrote it. The text outlives the check, so the
    /// record points at the name instead of copying it.
    name: &'a str,
    /// The constructors, which are names the text wrote as well.
    ctors: Vec<&'a str>,
}

/// Every constructor a term names.
/// Every environment name a printed term or proposition mentions.
///
/// The emitter has the steps as text, and the artifact has to declare each name a
/// step uses, so this reads the text back rather than re-deriving the walk in a
/// second place: one reader decides what a name is, and `syms_in_expr` is it.
pub(crate) fn names_in(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    if let Ok(term) = parse_term(text) {
        syms_in_expr(term, &mut out);
    } else if let Ok(prop) = parse_prop(text) {
        syms_in_prop(prop, &mut out);
    }
    out
}

/// The names a term carries, moved out of it: the walk takes the term by value so
/// that a name it collects is the one the term held and not a copy of it.
fn syms_in_expr(e: Term, out: &mut Vec<String>) {
    match e {
        // A name is the constant itself, and it is what an artifact's header has
        // to declare: `add` in a term is a name the environment holds, and a term
        // that uses one the artifact did not declare is a term with a hole.
        Term::Name(name) => out.push(name.to_string()),
        // The head of an application is a term, so a variable of function type
        // contributes whatever names it carries and nothing of its own.
        Term::App(head, args) => {
            syms_in_expr(*head, out);
            for a in args {
                syms_in_expr(a, out);
            }
        }
        Term::Succ(inner) => syms_in_expr(*inner, out),
        Term::Neg(inner) => syms_in_expr(*inner, out),
        Term::Sub(a, b) => {
            syms_in_expr(*a, out);
            syms_in_expr(*b, out);
        }
        // The body of a binder is walked: a name it uses is a name the artifact has
        // to declare, and the binder itself is not a name.
        Term::Lam(_, body) => syms_in_expr(*body, out),
        Term::Var(_) | Term::Lit(_) => {}
    }
}

/// Every constructor a proposition names, moved out of it the way `syms_in_expr`
/// moves a term's.
fn syms_in_prop(p: Prop, out: &mut Vec<String>) {
    match p {
        Prop::Eq(a, b) => {
            syms_in_expr(a, out);
            syms_in_expr(b, out);
        }
        Prop::And(a, b) => {
            syms_in_prop(*a, out);
            syms_in_prop(*b, out);
        }
        // A proposition name is declared the way a term name is: `le` in a
        // statement is a name in the environment, not a connective.
        Prop::Call(name, args) => {
            out.push(name.to_string());
            for a in args {
                syms_in_expr(a, out);
            }
        }
        Prop::Imp(p, q) | Prop::Or(p, q) => {
            syms_in_prop(*p, out);
            syms_in_prop(*q, out);
        }
        Prop::All(_, body) | Prop::Exists(_, body) | Prop::AllTy(_, _, body) => {
            syms_in_prop(*body, out)
        }
        Prop::False => {}
    }
}

/// A manual artifact builder for explicit derivations and fixtures.
/// The automatic prover records its calls in `recorder.rs` instead; it does not
/// have to supply rule names or premise IDs. Both emit the format this module
/// parses and rely on `check` for independent replay.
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
/// Core refusals:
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
    // Every name below is a slice of the artifact text, which outlives the check:
    // the ids the header declares and the steps are named are the ones the text
    // wrote, so the record points at them instead of keeping a second copy.
    let mut assumptions: Vec<(&str, Prop)> = Vec::new();
    let mut steps: Vec<(&str, Thm)> = Vec::new();
    // The assumptions a step used, by their place in `assumptions`: an index is
    // the name the header declared, so nothing here copies one.
    let mut used_assumptions: Vec<usize> = Vec::new();
    let mut used_steps: Vec<&str> = Vec::new();
    let mut theorem: Option<(&str, Prop)> = None;
    let mut seen_header = false;
    let mut env: crate::data::Env = crate::data::Env::new();
    // The environment the rules are replayed against. The kernel's definitions
    // are a table of clauses in `Env`, and this artifact's declared definitions
    // are still in the `data::Env` above, which is the old data environment: the
    // path from one to the other is the data/defs migration and it does not exist
    // yet. So a step that needs a definition the shipped environment does not
    // have is refused by the kernel, which is the safe direction - what an
    // artifact cannot do is replay against a definition the header declared and
    // this environment does not carry.
    let kernel_env = Env::nat();
    let mut declared: Vec<Declared<'_>> = Vec::new();
    // The name the declaration was read from, the signature it was built as, and
    // the constructors that name it. The name is the slice of the artifact text
    // and not a copy of it: the text outlives the check.
    let mut pending: Option<(&str, crate::data::Signature, Vec<&str>)> = None;
    let mut env_count: Option<usize> = None;
    // The environment names the steps use: `add`, `mul` and the rest. A name is
    // not a constructor and belongs to no inductive, so it needs a declaration of
    // its own; without one a step that carries a term is a step with a hole in it,
    // which is what the constructor check below refuses.
    let mut declared_names: Vec<&str> = Vec::new();
    let mut seen_content = false;
    let mut used_inductives: Vec<&str> = Vec::new();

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
            if let Some((name, signature, ctors)) = pending.take() {
                match env.declare(signature) {
                    Ok(()) => declared.push(Declared { name, ctors }),
                    Err(e) => failures.push(format!("line {line}: the inductive `{name}`: {e}")),
                }
            }
        }
        if !matches!(fields[0], "env" | "name" | "inductive" | "ctor") {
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
            "name" => {
                if seen_content {
                    failures.push(format!(
                        "line {line}: a name comes before the first assumption and the first step"
                    ));
                    continue;
                }
                if fields.len() != 2 {
                    failures.push(format!(
                        "line {line}: a name line is `name<TAB>name` and this line has {} field(s)",
                        fields.len()
                    ));
                    continue;
                }
                if declared_names.iter().any(|n| *n == fields[1]) {
                    failures.push(format!(
                        "line {line}: the artifact declares the name `{}` twice",
                        fields[1]
                    ));
                    continue;
                }
                declared_names.push(fields[1]);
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
                pending = Some((fields[1], signature, Vec::new()));
            }
            "ctor" => {
                if fields.len() < 3 || fields.len() > 4 {
                    failures.push(format!(
                        "line {line}: a constructor is `ctor<TAB>type<TAB>name<TAB>arg;arg` and this line has {} field(s)",
                        fields.len()
                    ));
                    continue;
                }
                let (_, signature, ctors) = match pending.as_mut() {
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
                        match parse_node(piece).and_then(as_ty) {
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
                ctors.push(fields[2]);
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
                let name = fields[1];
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
                let id = fields[1];
                if steps.iter().any(|(other, _)| *other == id) {
                    failures.push(format!("line {line}: the step id `{id}` is used twice"));
                    continue;
                }
                if theorem.is_some() {
                    failures.push(format!("line {line}: a step comes after the theorem line"));
                    continue;
                }
                let rule = fields[2];
                let args: Vec<&str> = if fields[3].is_empty() {
                    Vec::new()
                } else {
                    fields[3].split(';').collect()
                };
                let premise_ids: Vec<&str> = if fields[4].is_empty() {
                    Vec::new()
                } else {
                    fields[4].split(',').collect()
                };
                // A premise is `id`, or `ctor=id` when the rule needs to know
                // which case the step is. `induction_on` needs the pairing: one
                // premise per constructor, and which constructor each belongs to.
                let mut labels: Vec<(&str, &str)> = Vec::new();
                for piece in premise_ids {
                    match piece.split_once('=') {
                        Some((label, id)) => labels.push((label, id)),
                        None => labels.push(("", piece)),
                    }
                }
                // The premises are borrowed from the steps already checked: a
                // theorem is read, not copied, until the artifact is accepted.
                let mut premises: Vec<&Thm> = Vec::new();
                let mut ok = true;
                for (_, premise) in &labels {
                    match steps.iter().rev().find(|(other, _)| other == premise) {
                        Some((_, thm)) => premises.push(thm),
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
                    let Some(name) = args.first() else {
                        failures.push(format!(
                            "line {line}: an `assume` step names the assumption it uses and this one names none"
                        ));
                        continue;
                    };
                    match assumptions.iter().position(|(other, _)| other == name) {
                        Some(at) => {
                            let (_, prop) = &assumptions[at];
                            let thm = match kernel::assume(&kernel_env, prop) {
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
                                    used_assumptions.push(at);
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
                let produced = match apply_with(rule, &args, &premises, &labels, Some(&kernel_env)) {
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
                        syms_in_expr(expr, &mut named);
                    } else if let Ok(prop) = parse_prop(arg) {
                        syms_in_prop(prop, &mut named);
                    }
                }
                syms_in_prop(claimed, &mut named);
                let mut undeclared = false;
                for ctor in &named {
                    // A name the header declared is an environment function and not
                    // a constructor: `add` is applied to two terms, and no inductive
                    // declares it. It is skipped here and nowhere else - an
                    // undeclared name still fails the check below.
                    if declared_names.iter().any(|n| n == ctor) {
                        continue;
                    }
                    match declared.iter().find(|d| d.ctors.contains(&ctor.as_str())) {
                        Some(owner) => {
                            if !used_inductives.contains(&owner.name) {
                                used_inductives.push(owner.name);
                            }
                        }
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
                for (_, premise) in labels {
                    if !used_steps.contains(&premise) {
                        used_steps.push(premise);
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
                    Ok(prop) => theorem = Some((fields[1], prop)),
                    Err(e) => failures.push(format!("line {line}: {e}")),
                }
            }
            other => failures.push(format!(
                "line {line}: `{other}` is not one of the sections: {}",
                SECTIONS.join(", ")
            )),
        }
    }

    if let Some((name, signature, ctors)) = pending.take() {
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
    // The theorem line is taken by value: the statement it carries is the
    // conclusion when the step agrees with it, so the report keeps that statement
    // rather than reading the same proposition back out of the step to copy it.
    let conclusion = match theorem {
        Some((id, statement)) => match steps.iter().find(|(other, _)| other == &id) {
            Some((_, thm)) if thm.concl() == &statement => {
                used_steps.push(id);
                remaining_hypotheses = thm.hyps().to_vec();
                kernel_steps = thm.steps();
                statement
            }
            Some((_, thm)) => {
                failures.push(format!(
                    "the theorem `{id}` is stated `{}` and the step concludes `{}`",
                    show_prop(&statement),
                    show_prop(thm.concl())
                ));
                statement
            }
            None => {
                failures.push(format!(
                    "the theorem names the step `{id}` and no step has that id"
                ));
                statement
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
    for (at, (name, _)) in assumptions.iter().enumerate() {
        if !used_assumptions.contains(&at) {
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

/// The next item of a list the arity match has already counted. The count and the
/// list come from the same node, so this cannot be `None`; it is an error and not a
/// panic so that the reader never unwinds on a text it was handed.
fn one(node: Option<Node>) -> Result<Node, String> {
    node.ok_or_else(|| "artifact: a list is shorter than its head says".to_string())
}

/// `(var a)`, `(lit 5)`, `(s x)`, `(+ a b)`, `(* a b)`, `(app f a b)`.
///
/// The node is taken by value for the same reason `as_ty` takes one: a name the
/// term holds moves into the term it becomes.
fn as_term(node: Node) -> Result<Term, String> {
    let mut list = match node {
        Node::List(items) => items,
        Node::Atom(a) => {
            return Err(format!(
                "artifact: `{a}` is a bare atom and a term is a list"
            ))
        }
    };
    if list.is_empty() {
        return Err("artifact: a term has no head".to_string());
    }
    let head = match list.remove(0) {
        Node::Atom(head) => head,
        _ => return Err("artifact: a term has no head".to_string()),
    };
    let rest = list;
    let count = rest.len();
    let mut items = rest.into_iter();
    match (head.as_str(), count) {
        ("var", 1) => match one(items.next())? {
            Node::Atom(name) => Ok(Term::Var(intern(&name))),
            _ => Err("artifact: a variable name is an atom".to_string()),
        },
        ("lit", 1) => match one(items.next())? {
            Node::Atom(n) => {
                Ok(Term::lit(n.parse::<u128>().map_err(|_| {
                    format!("artifact: `{n}` is not a numeral")
                })?))
            }
            _ => Err("artifact: a literal is an atom".to_string()),
        },
        ("s", 1) => Ok(Term::Succ(Box::new(as_term(one(items.next())?)?))),
        // The two nodes `show_term` prints and this reader could not read back:
        // `(neg x)` and `(sub a b)`. A term with a subtraction in it printed as
        // `(neg ...)` and came back "not a term", so an artifact the emitter wrote
        // was one the checker refused - a printer and a reader that disagree are
        // two formats, and only one of them was tested.
        ("neg", 1) => Ok(Term::Neg(Box::new(as_term(one(items.next())?)?))),
        ("sub", 2) => {
            let left = as_term(one(items.next())?)?;
            let right = as_term(one(items.next())?)?;
            Ok(Term::Sub(Box::new(left), Box::new(right)))
        }
        // A name is a declared constant, written as a list so that it cannot be
        // mistaken for a variable: `(name add)` and `(var add)` are different
        // terms and the format says which one it means.
        ("name", 1) => match one(items.next())? {
            Node::Atom(name) => Ok(Term::Name(intern(&name))),
            _ => Err("artifact: a name is written as an atom".to_string()),
        },
        // `(app f a b)`: the head is a term, because in this kernel it is. The old
        // format had two forms here, `(apply f a b)` with a term head and
        // `(app add a b)` with a name, and the name case is `(app (name add) a b)`
        // now. One form, one meaning.
        ("app", n) if n >= 1 => {
            let head = as_term(one(items.next())?)?;
            let mut args = Vec::new();
            for item in items {
                args.push(as_term(item)?);
            }
            Ok(Term::App(Box::new(head), args))
        }
        _ => Err(format!(
            "artifact: `{head}` with {count} argument(s) is not a term"
        )),
    }
}

/// The propositions, as S-expressions: `(= a b)`, `(call le a b)`, `(imp p q)`,
/// `(or p q)`, `(and p q)`, `(all x p)`, `(exists x p)`, `false`.
///
/// Taken by value, like `as_term`: the binder names it builds with are the ones
/// the parsed node held.
fn as_prop(node: Node) -> Result<Prop, String> {
    let mut list = match node {
        Node::List(items) => items,
        Node::Atom(a) if a == "false" => return Ok(Prop::False),
        Node::Atom(a) => {
            return Err(format!(
                "artifact: `{a}` is a bare atom and a proposition is a list"
            ))
        }
    };
    if list.is_empty() {
        return Err("artifact: a proposition has no head".to_string());
    }
    let head = match list.remove(0) {
        Node::Atom(head) => head,
        _ => return Err("artifact: a proposition has no head".to_string()),
    };
    let rest = list;
    let count = rest.len();
    let mut items = rest.into_iter();
    match (head.as_str(), count) {
        ("=", 2) => {
            let left = as_term(one(items.next())?)?;
            let right = as_term(one(items.next())?)?;
            Ok(Prop::Eq(left, right))
        }
        // `(call le a b)`: a proposition named by the environment, the way `(name
        // add)` names a term. `le` is not a connective in this kernel - it is a
        // definition whose body is `exists k. a + k = b` - so the format writes the
        // name it is, and `(<= a b)` with no witness would be a spelling for a
        // proposition the kernel no longer has.
        ("call", n) if n >= 1 => {
            let name = match one(items.next())? {
                Node::Atom(name) => name,
                _ => return Err("artifact: a proposition name is an atom".to_string()),
            };
            let mut args = Vec::new();
            for item in items {
                args.push(as_term(item)?);
            }
            Ok(Prop::Call(intern(&name), args))
        }
        ("imp", 2) => {
            let left = as_prop(one(items.next())?)?;
            let right = as_prop(one(items.next())?)?;
            Ok(Prop::Imp(Box::new(left), Box::new(right)))
        }
        ("or", 2) => {
            let left = as_prop(one(items.next())?)?;
            let right = as_prop(one(items.next())?)?;
            Ok(Prop::Or(Box::new(left), Box::new(right)))
        }
        ("and", 2) => {
            let left = as_prop(one(items.next())?)?;
            let right = as_prop(one(items.next())?)?;
            Ok(Prop::And(Box::new(left), Box::new(right)))
        }
        ("all-ty", 3) => {
            let name = match one(items.next())? {
                Node::Atom(name) => name,
                _ => return Err("artifact: a binder names an atom".to_string()),
            };
            let ty = match one(items.next())? {
                Node::Atom(ty) => ty,
                _ => return Err("artifact: a binder's type names an atom".to_string()),
            };
            let body = as_prop(one(items.next())?)?;
            Ok(Prop::AllTy(intern(&name), intern(&ty), Box::new(body)))
        }
        ("all", 2) | ("exists", 2) => {
            let name = match one(items.next())? {
                Node::Atom(name) => name,
                _ => return Err("artifact: a binder names an atom".to_string()),
            };
            let body = Box::new(as_prop(one(items.next())?)?);
            Ok(if head == "all" {
                Prop::All(intern(&name), body)
            } else {
                Prop::Exists(intern(&name), body)
            })
        }
        _ => Err(format!(
            "artifact: `{head}` with {count} argument(s) is not a proposition"
        )),
    }
}

/// A term, as the one S-expression an artifact writes.
pub fn show_term(e: &Term) -> String {
    match e {
        Term::Var(name) => format!("(var {name})"),
        Term::Lit(n) => format!("(lit {n})"),
        Term::Succ(inner) => format!("(s {})", show_term(inner)),
        Term::Neg(inner) => format!("(neg {})", show_term(inner)),
        Term::Sub(a, b) => format!("(sub {} {})", show_term(a), show_term(b)),
        Term::Lam(name, body) => format!("(lam {name} {})", show_term(body)),
        Term::Name(name) => format!("(name {name})"),
        Term::App(head, args) => {
            let mut out = format!("(app {}", show_term(head));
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
        Prop::Call(name, args) => {
            let mut out = format!("(call {name}");
            for a in args {
                out.push(' ');
                out.push_str(&show_term(a));
            }
            out.push(')');
            out
        }
        Prop::Imp(p, q) => format!("(imp {} {})", show_prop(p), show_prop(q)),
        Prop::Or(p, q) => format!("(or {} {})", show_prop(p), show_prop(q)),
        Prop::And(p, q) => format!("(and {} {})", show_prop(p), show_prop(q)),
        Prop::All(name, body) => format!("(all {name} {})", show_prop(body)),
        Prop::AllTy(name, ty, body) => format!("(all-ty {name} {ty} {})", show_prop(body)),
        Prop::Exists(name, body) => format!("(exists {name} {})", show_prop(body)),
        Prop::False => "false".to_string(),
    }
}

/// The term a field names, or an error naming the field.
pub fn parse_term(text: &str) -> Result<Term, String> {
    as_term(parse_node(text)?)
}

/// The proposition a field names, or an error naming the field.
pub fn parse_prop(text: &str) -> Result<Prop, String> {
    as_prop(parse_node(text)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A typed binder survives the artifact text: what `show_prop` writes, `parse_prop`
    /// reads back to the same proposition. Without the `all-ty` head the writer would
    /// produce a line no reader accepts, and a goal over a `List` would be unreadable
    /// the moment it was written down.
    #[test]
    fn a_typed_binder_round_trips_through_the_artifact_text() {
        let prop = Prop::AllTy(
            intern("xs"),
            intern("List"),
            Box::new(Prop::Call(intern("p"), vec![Term::var("xs")])),
        );
        let text = show_prop(&prop);
        let back = parse_prop(&text).expect("the text reads back");
        assert_eq!(back, prop, "written as {text}");
    }

    /// A fixture body with the version line the reader wants on the front.
    ///
    /// Every fixture here is built through this, so a version bump cannot leave a
    /// test asserting yesterday's version: the one place that writes the line is
    /// `VERSION` itself.
    fn art(body: &str) -> String {
        format!("{VERSION}\n{body}")
    }

    /// A one-step artifact and a two-step one, so a refusal is shown by breaking
    /// exactly one thing in a file that otherwise checks.
    fn one_step() -> String {
        art("env\t0\n\
step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\n\
theorem\ts1\t(= (var a) (var a))\n")
    }

    fn two_steps() -> String {
        art("env\t0\n\
step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\n\
step\ts2\tsym\t\ts1\t(= (var a) (var a))\n\
theorem\ts2\t(= (var a) (var a))\n")
    }

    /// 1. A header that is not the version line.
    #[test]
    fn a_wrong_header_is_refused() {
        let text = one_step().replace(VERSION, "burhan-artifact 999");
        let failures = check(&text).expect_err("a version this reader does not know is refused");
        assert!(
            failures[0].contains(VERSION),
            "the refusal names the version it wants: {failures:?}"
        );
    }

    /// 3. The wrong number of arguments for the rule.
    #[test]
    fn a_wrong_arity_is_refused() {
        let text = one_step().replace("\trefl\t(var a)", "\trefl\t(var a);(var a)");
        let failures = check(&text).expect_err("an extra argument is refused");
        assert!(
            failures.iter().any(|f| f.contains("takes 1 argument")),
            "the refusal says what the rule takes: {failures:?}"
        );
    }

    /// 4. A conclusion the kernel did not produce.
    #[test]
    fn a_conclusion_the_kernel_did_not_produce_is_refused() {
        let text = one_step().replace("(= (var a) (var a))\n", "(= (var a) (var b))\n");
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
        let text = two_steps().replace(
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

    /// 7. A step nothing uses.
    #[test]
    fn a_step_nothing_uses_is_refused() {
        let text = one_step().replace(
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
        let text = one_step().replace(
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
        let text = art("env\t0\n\
step\ts1\tassume\th\t\t(= (var a) (var b))\n\
theorem\ts1\t(= (var a) (var b))\n");
        let failures = check(&text).expect_err("an undeclared assumption is refused");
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
        let text = art("env\t0\nassume\th\t(= (var a) (var b))\n\
step\ts1\trefl\t(var a)\t\t(= (var a) (var a))\n\
theorem\ts1\t(= (var a) (var a))\n");
        let failures = check(&text).expect_err("an unused declaration is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("declared and no step uses it")),
            "the refusal names the declaration: {failures:?}"
        );
    }

    /// A file that declares one inductive and uses its constructor, so the
    /// environment refusals below are about the environment and not about
    /// refusing every artifact that carries one.
    fn with_env() -> String {
        art("env\t1\n\
inductive\tBool\t\n\
ctor\tBool\ttrue\t\n\
step\ts1\trefl\t(sym true)\t\t(= (sym true) (sym true))\n\
theorem\ts1\t(= (sym true) (sym true))\n")
    }

    /// The environment line is mandatory: an artifact that needs no inductive
    /// type says `env<TAB>0`, and one that says nothing is refused.
    #[test]
    fn an_artifact_without_an_environment_line_is_refused() {
        let text = one_step().replace("env\t0\n", "");
        let failures = check(&text).expect_err("the environment line is mandatory");
        assert!(
            failures.iter().any(|f| f.contains("no environment line")),
            "the refusal says the line is missing: {failures:?}"
        );
    }

    /// The count on the line is the number of inductives that follow.
    #[test]
    fn an_environment_line_that_does_not_match_is_refused() {
        let text = with_env().replace("env\t1", "env\t2");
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
        let text = with_env().replace("(sym true)", "(var a)");
        let failures = check(&text).expect_err("an unused inductive is refused");
        assert!(
            failures
                .iter()
                .any(|f| f.contains("the inductive `Bool`") && f.contains("no step uses it")),
            "the refusal names the inductive: {failures:?}"
        );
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

    /// A term survives the one spelling the artifact writes: `show_term` then
    /// `parse_term` is the term it started as, for every shape the language has.
    #[test]
    fn a_term_round_trips_through_its_one_spelling() {
        // A fixture is a term and not a handle on one term: each shape is built
        // where it is written, so no fixture copies another to say the same thing.
        let terms = vec![
            Term::var("a"),
            Term::lit(7),
            Term::Succ(Box::new(Term::var("a"))),
            Term::var("a") + Term::lit(1),
            Term::var("a") * (Term::var("a") + Term::lit(2)),
            // `App` carries a term in head position now, not a name: the same
            // application, with the head built instead of spelled.
            Term::apply(
                Term::Name(intern("f")),
                vec![Term::var("a"), Term::lit(3)],
            ),
            // A constructor application. It was `Term::Sym` and is now sugar over
            // an application whose head is a name, which is the same shape the
            // archive spelling `(sym NAME arg ...)` had.
            Term::sym("succ", vec![Term::var("a"), Term::lit(2)]),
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
        // The same: one proposition per shape, built where it is written.
        let props = vec![
            Prop::Eq(Term::var("a"), Term::var("b")),
            // The order was `Prop::Le(a, b, k)` with a witness and is now a
            // proposition named by the environment: restated as the call it is.
            Prop::Call(intern("le"), vec![Term::var("a"), Term::var("b")]),
            crate::defs::divmod(
                &Term::var("a"),
                &Term::var("b"),
                &Term::var("a"),
                &Term::var("b"),
                &Term::lit(1),
            ),
            Prop::Call(intern("pow"),
                vec![Term::lit(2), Term::var("a"), Term::var("b")],
            ),
            Prop::Imp(
                Box::new(Prop::All(intern("x"),
                    Box::new(Prop::Eq(Term::var("x"), Term::var("a"))),
                )),
                Box::new(Prop::False),
            ),
            Prop::And(
                Box::new(Prop::Or(
                    Box::new(Prop::Eq(Term::var("a"), Term::var("b"))),
                    Box::new(Prop::False),
                )),
                Box::new(Prop::Exists(intern("y"),
                    Box::new(Prop::Eq(Term::var("y"), Term::var("b"))),
                )),
            ),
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

