//! The elaborator: a source term in, a kernel term out.
//!
//! `source` is grammar and nothing else - it accepts `n + n` and does not know
//! what it means. This module is the meaning. A term lowers to the kernel's own
//! `Term`, a proposition to `Prop`, and a `def` to one row of the `defs` table:
//! a name, its parameters, and the term it stands for.
//!
//! # What a definition is, and what it is not
//!
//! A definition is notation. `def double (n : Nat) : Nat := n + n` says that
//! wherever `double(a)` is written the term meant is `a + a`. It adds no axiom
//! and no rule: `defs::Defs::expand` rewrites every application to the body it
//! names, `prove::check_module` expands the statement before the prover sees it,
//! and `kernel::mk` refuses a theorem that still carries a definition name. So
//! the kernel checks the expansion, the kernel's rule list does not grow, and the
//! count of rules stays where the trusted-lists test pins it.
//!
//! The definitional equation is a theorem like any other - `theorem double_eq
//! (n : Nat) : double(n) = n + n := by auto` - and the prover closes it because
//! the statement it is handed has already been unfolded to `n + n = n + n`.
//!
//! # The one type check this build has
//!
//! A source term is a natural-number term or a proposition, and the elaborator
//! checks that a definition's body is the sort its declared type says. `: Nat`
//! with an equation for a body is refused here, not at the kernel, because the
//! kernel's `Prop` is a proposition and an `Term` is not one: a definition whose
//! body is a proposition has nowhere to go in the table, which holds terms.
//!
//! What is not here, and is not pretended: dependent types, universes, implicit
//! arguments, coercions, type classes, and recursion. A recursive body would make
//! `f(a) = body[x := a]` an equation with `f` on the right, which the kernel
//! cannot unfold and re-check, so `defs::Defs::insert` refuses it.

use crate::sym::intern;
use std::borrow::Cow;
use crate::data::{self, Case, Env, Fn};
use crate::defs::{Def, Defs, PropDef};
use crate::kernel::{Term, Prop};
use crate::source::{self, Declaration, DeclarationKind, Diagnostic, Proof, Term as STerm};

/// Which sort a source term means.
///
/// Two, and no third: a natural-number term, or a proposition. A power is a
/// relation in the kernel (`Pow(a, b, c)` is `a ^ b = c`), so it is a
/// proposition and not a term, which is why `sort_of` says so and `expr` refuses
/// it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Nat,
    Prop,
}

/// The sort a source term means, from its shape alone.
pub fn sort_of(term: &STerm) -> Sort {
    match term {
        STerm::Eq(_, _)
        | STerm::Arrow(_, _)
        | STerm::And(_, _)
        | STerm::Or(_, _)
        | STerm::Exists(_, _)
        | STerm::All(_, _)
        => Sort::Prop,
        STerm::Ident(name) if name == "False" => Sort::Prop,
        // A sign is a term of the naturals: `-a` is a number, not a statement.
        STerm::Neg(_) => Sort::Nat,
        // A binder is a term of the surface's one sort: there is no function type
        // here, so what a binder denotes is a term and not a proposition.
        STerm::Lam(_, _) => Sort::Nat,
        _ => Sort::Nat,
    }
}

/// The inductive types a module declares, as the environment the two kernel
/// rules that read one - `convert` and `induction_on` - are given.
///
/// A constructor is a symbol of that environment and nothing else: `Term::Sym`
/// carries the name and the arguments, and the kernel checks the name against
/// this environment before it accepts a step. Declaring the type here is what
/// makes the name mean something; the elaborator does not check constructors
/// itself beyond the arity, because the environment is the thing that knows.
pub fn environment(module: &source::Module) -> Result<Env, Diagnostic> {
    let mut env = Env::new();
    for declaration in &module.declarations {
        if declaration.kind != DeclarationKind::Inductive {
            continue;
        }
        let signature = data::Signature::of_source(declaration)
            .map_err(|message| Diagnostic { span: declaration.span, message: Cow::Owned(message) })?;
        env.declare(signature)
            .map_err(|message| Diagnostic { span: declaration.span, message: Cow::Owned(message) })?;
    }
    Ok(env)
}

/// A source term lowered in an empty environment: the shape a file with no
/// `inductive` declaration is read in.
pub fn expr(term: &STerm) -> Result<Term, String> {
    expr_in(term, &Env::new())
}

/// A source term in an arithmetic position, lowered to a kernel term.
///
/// Three names, three meanings. A constructor of a declared inductive becomes
/// `Term::Sym`, the shape the kernel's `convert` and `induction_on` read. Any
/// other applied name becomes `Term::App`, the shape `Defs::expand` unfolds. And
/// a name with no application is a variable, unless it is a constructor with no
/// arguments, which is a symbol and not a variable.
pub fn expr_in(term: &STerm, env: &Env) -> Result<Term, String> {
    expr_in_scope(term, env, &[])
}

/// The same, with the names a `forall` in the goal bound: an applied name that is
/// one of them is a variable of function type and lowers to `Term::App(Var, args)`,
/// and one that is not is still refused by name.
pub fn expr_in_scope(term: &STerm, env: &Env, scope: &[&str]) -> Result<Term, String> {
    expr_with_scope(term, env, None, scope)
}

/// The same, with the name of the function being defined. A call to it lowers to
/// `Term::Sym`, the shape `data::Env` reads a function by, and the recursion
/// check is the environment's: it refuses a call that does not descend into a
/// constructor's recursive argument.
pub fn expr_with(term: &STerm, env: &Env, self_name: Option<&str>) -> Result<Term, String> {
    expr_with_scope(term, env, self_name, &[])
}

pub fn expr_with_scope(
    term: &STerm,
    env: &Env,
    self_name: Option<&str>,
    scope: &[&str],
) -> Result<Term, String> {
    match term {
        STerm::NatLit(value) => Ok(Term::Lit(*value)),
        STerm::Ident(name)
            if env.is_ctor(name) || env.function(name).is_some() || Some(name.as_str()) == self_name =>
        {
            Ok(Term::Name(intern(name)))
        }
        STerm::Ident(name) => Ok(Term::var(name)),
        STerm::Add(left, right) => Ok(expr_with_scope(left, env, self_name, scope)? + expr_with_scope(right, env, self_name, scope)?),
        STerm::Mul(left, right) => Ok(expr_with_scope(left, env, self_name, scope)? * expr_with_scope(right, env, self_name, scope)?),
        // `a ^ b` in a term position. The kernel's `pow` is a declared function with
        // its two clauses, so a power is a term wherever a term goes - and until this
        // arm existed the only place `^` could stand was the whole left side of an
        // equation, which made `a ^ 2 * b` unwritable and every binomial expansion
        // after the square impossible to state.
        STerm::Pow(base, exponent) => Ok(Term::pow(
            expr_with_scope(base, env, self_name, scope)?,
            expr_with_scope(exponent, env, self_name, scope)?,
        )),

        // The sign is a term in the kernel too, so this is a lowering and not a
        // decision: what `-a` means to a proof is `poly_of`'s business.
        STerm::Neg(inner) => Ok(Term::Neg(Box::new(expr_with_scope(inner, env, self_name, scope)?))),
        // A binder is a lowering and not a decision: the kernel has the node, and
        // what it means to a proof is beta's business.
        STerm::Lam(name, body) => Ok(Term::Lam(
            intern(name),
            Box::new(expr_with_scope(body, env, self_name, scope)?),
        )),
        STerm::Succ(inner) => Ok(Term::succ(expr_with_scope(inner, env, self_name, scope)?)),
        // `Sub(a, b)` is the kernel's truncated subtraction: a node of the term
        // language and not a call the definition table unfolds. It is read here so
        // that the name never reaches the kernel as an undeclared one, which is
        // what `check_term` would refuse it as.
        STerm::App(head, args)
            if matches!(head.as_ref(), STerm::Ident(n) if n == "Sub") =>
        {
            if args.len() != 2 {
                return Err(format!("`Sub` takes 2 argument(s), given {}", args.len()));
            }
            Ok(Term::Sub(
                Box::new(expr_with_scope(&args[0], env, self_name, scope)?),
                Box::new(expr_with_scope(&args[1], env, self_name, scope)?),
            ))
        }
        STerm::App(head, args) => match head.as_ref() {
            STerm::Ident(name) if Some(name.as_str()) == self_name => Ok(Term::call(
                name,
                args.iter()
                    .map(|a| expr_with_scope(a, env, self_name, scope))
                    .collect::<Result<Vec<Term>, String>>()?,
            )),
            STerm::Ident(name) if env.is_ctor(name) || env.function(name).is_some() => {
                let arguments = args
                    .iter()
                    .map(|a| expr_with_scope(a, env, self_name, scope))
                    .collect::<Result<Vec<Term>, String>>()?;
                if let Some(function) = env.function(name) {
                    if function.arity() != arguments.len() {
                        return Err(format!(
                            "`{name}` takes {} argument(s), given {}",
                            function.arity(),
                            arguments.len()
                        ));
                    }
                } else {
                    match env.ctor_arity(name) {
                        Some(arity) if arity == arguments.len() => {}
                        Some(arity) => {
                            return Err(format!(
                                "`{name}` is a constructor of {arity} argument(s), given {}",
                                arguments.len()
                            ))
                        }
                        None => return Err(format!("`{name}` is not a constructor")),
                    }
                }
                Ok(Term::call(name, arguments))
            }
            // A name the goal's `forall` bound: it is a variable, and a variable of
            // function type applies. The kernel's `Term::App` takes any term as a
            // head, and `Env::check_term` accepts one that is not a name; what the
            // surface lacked was a scope to tell a bound name from a typo, and that
            // is what `scope` is. A name that is neither a definition nor bound is
            // still refused, with the same message it had.
            STerm::Ident(name) if scope.contains(&name.as_str()) => Ok(Term::App(
                Box::new(Term::var(name)),
                args.iter()
                    .map(|a| expr_with_scope(a, env, self_name, scope))
                    .collect::<Result<Vec<Term>, String>>()?,
            )),
            STerm::Ident(name) => Ok(Term::call(
                name,
                args.iter()
                    .map(|a| expr_with_scope(a, env, self_name, scope))
                    .collect::<Result<Vec<Term>, String>>()?,
            )),
            other => Err(format!(
                "`{}` is applied to arguments, and only a name can be applied: \
                 this build has no application of a term",
                show_term(other)
            )),
        },
        STerm::Match(_, _) => Err(
            "a `match` is a definition body over a declared type, not a natural-number term".into(),
        ),
        other => Err(format!("`{}` is not a natural-number term", show_term(other))),
    }
}

/// A source term in a proposition position, lowered to a kernel proposition.
pub fn prop(term: &STerm) -> Result<Prop, String> {
    prop_in(term, &Env::new(), &Defs::default())
}

/// The same, in the environment a file's `inductive` declarations built and
/// against the proposition-valued definitions it wrote before this point.
pub fn prop_in(term: &STerm, env: &Env, defs: &Defs) -> Result<Prop, String> {
    prop_in_scope(term, env, defs, &[])
}

pub fn prop_in_scope(term: &STerm, env: &Env, defs: &Defs, scope: &[&str]) -> Result<Prop, String> {
    // The two places a binder can be introduced by something other than the text the
    // reader wrote - `<=` with a witness, and a definition's expansion - read the names
    // already bound here and pick one that captures nothing. A binder the reader writes
    // inside another of the same name is their own statement and is left alone: it says
    // what it says, and `exists m. ... exists m. ...` is a shape the library writes.
    prop_bound(term, env, defs, &mut Vec::new(), scope)
}

/// A name that nothing `taken` accepts can capture: the one asked for, or the first
/// numbered one that is free.
///
/// `k` is what a reader expects a witness to be called, so the generated name is that
/// one whenever nothing is in the way, and `k1`, `k2` ... when something is.
///
/// The caller answers "is this name in the way?" from whatever it already holds - the
/// binders in scope, the variables of a term - so the names are asked about where they
/// are instead of being collected into one list to be asked about.
fn fresh_binder(preferred: &str, taken: impl std::ops::Fn(&str) -> bool) -> String {
    if !taken(preferred) {
        return preferred.to_string();
    }
    let mut n = 1;
    loop {
        let candidate = format!("{preferred}{n}");
        if !taken(&candidate) {
            return candidate;
        }
        n += 1;
    }
}

/// The variables of a term, in the order they appear, named by the term itself: the
/// walk borrows each name, so a variable of a term is never copied out of it.
fn variables(e: &Term) -> Vec<&str> {
    fn go<'a>(e: &'a Term, out: &mut Vec<&'a str>) {
        match e {
            Term::Var(v) => {
                if !out.contains(&v.as_str()) {
                    out.push(v.as_str());
                }
            }
            Term::Lit(_) | Term::Name(_) => {}
            Term::Succ(a) | Term::Neg(a) => go(a, out),
            Term::Sub(a, b) => { go(a, out); go(b, out) }
            // A binder's own name is not a variable of the term: what the body says
            // about it is said under the binder, so the walk leaves nothing behind.
            Term::Lam(_, a) => {
                let before = out.len();
                go(a, out);
                out.truncate(before);
            }
            Term::App(h, args) => {
                go(h, out);
                for a in args {
                    go(a, out);
                }
            }
        }
    }
    let mut out = Vec::new();
    go(e, &mut out);
    out
}

/// A definition's body at its arguments, with a refusal that names what collided.
///
/// `expand_prop_name` substitutes the arguments into the body and refuses when a binder
/// of the body would capture one of them: `forall k. Le(k, 0)` has the name `k` free
/// where `le`'s own body binds `k`. The refusal that reaches a reader from there says
/// "the body could not be substituted", which names neither the definition nor the
/// name - and a reader cannot repair what the message does not name.
fn expand(name: &str, args: &[Term], defs: &Defs, bound: &[&str]) -> Result<Prop, String> {
    match defs.expand_prop_name(name, args) {
        Ok(prop) => Ok(prop),
        Err(error) => {
            // The body is read where the table holds it: the walk over its binders
            // borrows them, so the definition is not copied to be asked a question.
            let collides = defs
                .proposition(name)
                .map(|def| binders_of(&def.body))
                .unwrap_or_default()
                .into_iter()
                .find(|binder| {
                    bound.contains(&binder.as_str())
                        || args
                            .iter()
                            .any(|arg| variables(arg).contains(&binder.as_str()))
                });
            match collides {
                Some(binder) => Err(format!(
                    "the definition `{name}` binds `{binder}` where the statement has `{binder}` \
                     free, so expanding it would capture that name: write the statement's \
                     `{binder}` under another name, or say the same thing without `{name}`"
                )),
                None => Err(error),
            }
        }
    }
}

/// The names a proposition binds, outermost first.
pub(crate) fn binders_of(p: &Prop) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut walk = p;
    loop {
        match walk {
            Prop::All(name, body) | Prop::Exists(name, body) => {
                out.push(name.as_str().to_string());
                walk = body;
            }
            _ => return out,
        }
    }
}

/// A proposition whose top binder is renamed when `bound` already holds its name.
///
/// The proposition is taken by value: a binder that is not in the way is handed back
/// as it came, and one that is gets a fresh name in place of the name it held.
fn without_capture(prop: Prop, bound: &[&str]) -> Result<Prop, String> {
    match prop {
        Prop::Exists(name, body) if bound.contains(&name.as_str()) => {
            let (fresh, body) = rename_binder(name.as_str().to_string(), body, bound)?;
            Ok(Prop::Exists(intern(&fresh), body))
        }
        Prop::All(name, body) if bound.contains(&name.as_str()) => {
            let (fresh, body) = rename_binder(name.as_str().to_string(), body, bound)?;
            Ok(Prop::All(intern(&fresh), body))
        }
        other => {
            sigha_base::law!(catchall);
            Ok(other)
        }
    }
}

/// The binder under a name `bound` does not hold, and the body rewritten to say it.
fn rename_binder(
    name: String,
    body: Box<Prop>,
    bound: &[&str],
) -> Result<(String, Box<Prop>), String> {
    let fresh = fresh_binder(&name, |candidate| bound.contains(&candidate));
    let body = crate::kernel::subst_var(&body, &name, &Term::var(&fresh))
        .map_err(|e| format!("renaming the binder `{name}` to `{fresh}` failed: {e:?}"))?;
    Ok((fresh, Box::new(body)))
}

fn prop_bound<'a>(
    term: &'a STerm,
    env: &Env,
    defs: &Defs,
    bound: &mut Vec<&'a str>,
    scope: &[&str],
) -> Result<Prop, String> {
    match term {
        // `a ^ b = c` is `pow(a, b) = c`. The term reader accepts a `Pow` in any
        // position now, so this arm and the general one below agree; it stays as the
        // statement of what the equation means.
        STerm::Eq(left, right) => match left.as_ref() {
            STerm::Pow(base, exponent) => Ok(Prop::Eq(
                Term::call(
                    "pow",
                    vec![expr_in_scope(base, env, scope)?, expr_in_scope(exponent, env, scope)?],
                ),
                expr_in_scope(right, env, scope)?,
            )),
            _ => {
                sigha_base::law!(catchall);
                Ok(Prop::Eq(expr_in_scope(left, env, scope)?, expr_in_scope(right, env, scope)?))
            }
        },
        STerm::Arrow(left, right) => Ok(Prop::Imp(
            Box::new(prop_bound(left, env, defs, bound, scope)?),
            Box::new(prop_bound(right, env, defs, bound, scope)?),
        )),
        STerm::And(left, right) => Ok(Prop::And(
            Box::new(prop_bound(left, env, defs, bound, scope)?),
            Box::new(prop_bound(right, env, defs, bound, scope)?),
        )),
        STerm::Or(left, right) => Ok(Prop::Or(
            Box::new(prop_bound(left, env, defs, bound, scope)?),
            Box::new(prop_bound(right, env, defs, bound, scope)?),
        )),
        STerm::Exists(name, body) => {
            // `bound` names the binders the text wrote, borrowed from it: the name
            // goes in as the slice it is and comes out again when the body is done.
            bound.push(name.as_str());
            // The binder is in scope for the body, and the scope is what tells an
            // applied name from a typo: without this push a function bound by a
            // quantifier that is not the goal line's leading `forall` lowers to
            // `Name`, and `check_term` answers `Unknown`. `bound` alone is read
            // only by the capture check in `expand`, so it cannot carry this.
            let mut inner_scope: Vec<&str> = Vec::with_capacity(scope.len() + 1);
            inner_scope.extend_from_slice(scope);
            inner_scope.push(name);
            let inner = prop_bound(body, env, defs, bound, &inner_scope);
            bound.pop();
            Ok(Prop::Exists(intern(name), Box::new(inner?)))
        }
        STerm::All(name, body) => {
            // The same push, borrowed the same way.
            bound.push(name.as_str());
            // Same push as the `Exists` arm, and the same reason: an inner
            // `forall` binds a function just as the goal line's prefix does.
            let mut inner_scope: Vec<&str> = Vec::with_capacity(scope.len() + 1);
            inner_scope.extend_from_slice(scope);
            inner_scope.push(name);
            let inner = prop_bound(body, env, defs, bound, &inner_scope);
            bound.pop();
            Ok(Prop::All(intern(name), Box::new(inner?)))
        }
        // `a - b = c - d` is the equation between naturals, `a + d = c + b`.
        STerm::ZEq(a, b, c, d) => Ok(Prop::Eq(
            expr_in_scope(a, env, scope)? + expr_in_scope(d, env, scope)?,
            expr_in_scope(c, env, scope)? + expr_in_scope(b, env, scope)?,
        )),
        // `x <= y (witness w)` is the existential `exists k. x + k = y`. `<=` is
        // the existential and nothing else: a witness belongs on the thing being
        // proved, where a proof introduces it, and not on a hypothesis being
        // assumed - a hypothesis's witness cannot be named outside it, which is
        // why a statement that needs the difference says `obtain`.
        // `x <= y (witness w)` is the existential `x + k = y`, and the name it binds is
        // the witness's own when the witness is a name: `(witness w)` binds `w`. It was
        // the letter `k` whatever was written, and a goal that said `forall k. k <= 0
        // (witness w)` then expanded to `forall k. exists k. k + k = 0` - the inner
        // binder captured the outer one and a false statement closed. A witness that is
        // not a name - `(witness (e + v))`, `(witness 0)` - keeps `k` when `k` is free,
        // and a numbered name when it is not.
        STerm::Le(left, right, witness) => {
            let left = expr_in_scope(left, env, scope)?;
            let right = expr_in_scope(right, env, scope)?;
            let preferred = match witness.as_ref() {
                STerm::Ident(name) => name.as_str(),
                _ => "k",
            };
            // The names the witness may not take are asked about where they are -
            // the binders in scope and the variables of the two sides - instead of
            // being collected into one list first.
            let (left_vars, right_vars) = (variables(&left), variables(&right));
            let name = fresh_binder(preferred, |candidate| {
                bound.contains(&candidate)
                    || left_vars.contains(&candidate)
                    || right_vars.contains(&candidate)
            });
            let body = Box::new(Prop::Eq(left + Term::var(&name), right));
            Ok(Prop::Exists(intern(&name), body))
        }
        // A name that stands for a proposition, written alone or applied.
        STerm::Ident(name) if defs.proposition(name).is_some() => {
            let expanded = expand(name, &[], defs, bound)?;
            without_capture(expanded, bound)
        }
        STerm::App(head, args) => match head.as_ref() {
            // An uninterpreted predicate: the name is in the environment's opaque
            // table, so it is a proposition with arguments and not a definition.
            STerm::Ident(name) if env.opaque_preds.contains(name) => {
                let arguments = args
                    .iter()
                    .map(|a| expr_in_scope(a, env, scope))
                    .collect::<Result<Vec<Term>, String>>()?;
                Ok(Prop::Call(intern(name), arguments))
            }
            STerm::Ident(name) if defs.proposition(name).is_some() => {
                let arguments = args
                    .iter()
                    .map(|a| expr_in_scope(a, env, scope))
                    .collect::<Result<Vec<Term>, String>>()?;
                without_capture(expand(name, &arguments, defs, bound)?, bound)
            }
            _ => Err(format!(
                "`{}` is applied in a proposition position, and the only name that can be is a \
                 proposition-valued definition",
                show_term(term)
            )),
        },
        STerm::Ident(name) if name == "False" => Ok(Prop::False),
        STerm::Ident(name) => Err(format!(
            "`{name}` is a name, and this kernel has no propositional atoms: \
             a proposition is an equation, a connective, or a quantifier"
        )),
        // A sign is a term and not a statement: `-a` says nothing, and the
        // refusal names it rather than calling it an unknown shape.
        STerm::Neg(inner) => Err(format!(
            "`Neg({})` is a sign and not a proposition: a statement is an equation, \
             a connective, or a quantifier",
            show_term(inner)
        )),
        other => Err(format!("`{}` is not a proposition", show_term(other))),
    }
}

/// The same, in the environment a file's `inductive` declarations built.
pub fn statement_in(
    declaration: &Declaration,
    defs: &Defs,
    env: &Env,
) -> Result<Prop, Diagnostic> {
    let at = |message: Cow<'static, str>| Diagnostic { span: declaration.span, message };
    let owned = |message: String| at(Cow::Owned(message));
    let type_expr = declaration
        .type_expr
        .as_ref()
        .ok_or_else(|| at("a theorem needs a statement after `:`".into()))?;
    let mut statement = prop_in(type_expr, env, defs).map_err(owned)?;
    for binder in declaration.binders.iter().rev() {
        for name in binder.names.iter().rev() {
            statement = Prop::All(intern(name), Box::new(statement));
        }
    }
    defs.expand_prop(&statement).map_err(owned)
}

/// What a `def` elaborated to: a row that stands for a term, or one that stands
/// for a proposition. They are different tables because they are used in
/// different positions, and the kernel refuses a name in both.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Elaborated {
    Term(Def),
    Prop(Box<PropDef>),
    /// A function defined by structural recursion on a declared inductive: it
    /// is a row of `data::Env`, not of the notation tables, because the kernel
    /// already has the rules that read one (`convert` and `induction_on`).
    Function(String),
}

/// A `def` declaration, elaborated to the row the notation table holds.
///
/// The checks are the ones a table row needs and no more: a name, at least one
/// parameter, parameters that are `Nat`, a declared type that is `Nat`, and a
/// body of the same sort. Whether the body only mentions its parameters, whether
/// it mentions itself, and whether the names form a cycle are `Defs::insert`'s,
/// because they are facts about the whole table and not about one row.
pub fn definition(declaration: &Declaration) -> Result<Elaborated, Diagnostic> {
    let mut env = Env::new();
    definition_in(declaration, &mut env, &Defs::default())
}

/// The same, in the environment a file's `inductive` declarations built.
///
/// A definition's result type is `Nat` or a declared inductive type. With a
/// declared type the body is a constructor of that type applied to its
/// arguments, or one of the definition's own parameters: a term of a declared
/// type, which is what the kernel's `Term::Sym` carries.
pub fn definition_in(
    declaration: &Declaration,
    env: &mut Env,
    defs: &Defs,
) -> Result<Elaborated, Diagnostic> {
    let at = |message: Cow<'static, str>| Diagnostic { span: declaration.span, message };
    let owned = |message: String| at(Cow::Owned(message));
    if declaration.kind != DeclarationKind::Definition {
        return Err(at("only a `def` declaration elaborates to a definition".into()));
    }
    let name = declaration
        .name
        .clone()
        .ok_or_else(|| at("a definition needs a name".into()))?;
    let mut params = Vec::new();
    for binder in &declaration.binders {
        match binder.type_name.as_deref() {
            None | Some("Nat") => {}
            Some(other) if env.signature(other).is_some() => {}
            Some(other) => {
                return Err(owned(format!(
                    "`{other}` is not a type this build elaborates: \
                     a definition's parameters are `Nat` or a type the file declares"
                )))
            }
        }
        if binder.names.is_empty() {
            return Err(at("a binder with no name".into()));
        }
        params.extend(binder.names.iter().cloned());
    }
    let type_expr = declaration
        .type_expr
        .as_ref()
        .ok_or_else(|| at("a definition needs a result type after `:`".into()))?;
    let declared: Option<&str> = match type_expr {
        STerm::Ident(type_name) if type_name == "Nat" => None,
        STerm::Ident(type_name) if type_name == "Prop" => Some("Prop"),
        STerm::Ident(type_name) if env.signature(type_name).is_some() => Some(type_name.as_str()),
        other => {
            return Err(owned(format!(
                "`{}` is not a result type this build elaborates: \
                 a definition's type is `Nat` or a type the file declares",
                show_term(other)
            )))
        }
    };
    let body_term = match &declaration.proof {
        Proof::Term(term) => term,
        Proof::Tactics(_) => {
            return Err(at("a definition's body is a term, not a proof script".into()))
        }
        Proof::None => return Err(at("a definition needs a body after `:=`".into())),
    };
    if declared.is_none() && sort_of(body_term) != Sort::Nat {
        return Err(at(
            "the body is a proposition and the declared type is `Nat`".into(),
        ));
    }
    if let STerm::Match(scrutinee, cases) = body_term {
        // A `match` is a function over a declared inductive. The cases name the
        // constructors, and the constructors name the type, so the type is read
        // off the arms rather than off the declared result type: what the arms
        // eliminate and what the definition returns are different questions.
        let STerm::Ident(subject) = scrutinee.as_ref() else {
            return Err(at(
                "a `match` subject is one of the definition's parameters, written by name".into(),
            ));
        };
        if !params.contains(subject) {
            return Err(owned(format!(
                "`{subject}` is not a parameter of `{name}`, so the recursion does not descend \
                 into anything it was given"
            )));
        }
        let named: Vec<&str> = cases.iter().map(|case| case.ctor.as_str()).collect();
        let candidates: Vec<&data::Signature> = env
            .signatures()
            .iter()
            .filter(|sig| {
                sig.ctors.first().map(|c| c.name.as_str()) == named.first().copied()
                    && named.iter().all(|name| sig.ctor(name).is_some())
            })
            .collect();
        // The one signature the cases fit, borrowed from the environment: what the
        // arms read from it is read before the function is defined, and the function
        // takes its own copy of the type's name when it is built.
        let signature = match candidates.as_slice() {
            [signature] => *signature,
            [] => {
                return Err(owned(format!(
                    "the cases of `{name}` ({}) are not the constructors of any type the file \
                     declares, so there is no `match` to check",
                    named.join(", ")
                )))
            }
            _ => {
                return Err(owned(format!(
                    "the cases of `{name}` fit {} declared types, so the type being eliminated \
                     is ambiguous",
                    candidates.len()
                )))
            }
        };
        // The subject's declared type is the type being eliminated. Without it the
        // arms could belong to one type and the value to another, and the kernel
        // would be checking a function it was never given.
        let declared_type = declaration
            .binders
            .iter()
            .find(|binder| binder.names.iter().any(|name| name == subject))
            .and_then(|binder| binder.type_name.as_deref());
        match declared_type {
            Some(ty) if ty == signature.name => {}
            Some(ty) => {
                return Err(owned(format!(
                    "`{subject}` is declared `{ty}` and the cases are the constructors of `{}`, \
                     so the `match` eliminates a value of the wrong type",
                    signature.name
                )))
            }
            None => {
                return Err(owned(format!(
                    "`{subject}` has no declared type here, and a `match` eliminates a value of a \
                     named type"
                )))
            }
        }
        let carried: Vec<String> = params.iter().filter(|p| *p != subject).cloned().collect();
        let mut lowered = Vec::new();
        for case in cases {
            let body = expr_with(&case.body, env, Some(&name)).map_err(owned)?;
            lowered.push(Case {
                depth: 0,
                ctor: case.ctor.clone(),
                binders: case.binders.clone(),
                body,
            });
        }
        let function = Fn {
            name: name.clone(),
            params: carried,
            ind: signature.name.clone(),
            cases: lowered,
        };
        env.define(function).map_err(owned)?;
        return Ok(Elaborated::Function(name));
    }
    if declared == Some("Prop") {
        if sort_of(body_term) != Sort::Prop {
            return Err(at(
                "the declared type is `Prop` and the body is a natural-number term".into(),
            ));
        }
        let body = prop_in(body_term, env, defs).map_err(owned)?;
        return Ok(Elaborated::Prop(Box::new(PropDef { name, params, body })));
    }
    let body = expr_in(body_term, env).map_err(owned)?;
    match declared {
        None => {}
        Some(type_name) => {
            let of_type = match &body {
                // a parameter of the declared type, written by name
                Term::Var(v) => params.iter().any(|p| p.as_str() == v.as_str()),
                Term::Name(ctor) => env
                    .signature(type_name)
                    .is_some_and(|signature| signature.ctor(ctor.as_str()).is_some()),
                _ => false,
            };
            if !of_type {
                return Err(owned(format!(
                    "the body is not a term of `{type_name}`: it is neither one of the \
                     definition's parameters nor a constructor of that type"
                )));
            }
        }
    }
    Ok(Elaborated::Term(Def { name, params, body }))
}

/// A source term as one line of text, in the syntax the parser reads back.
pub fn show_term(term: &STerm) -> String {
    match term {
        STerm::NatLit(value) => value.to_string(),
        STerm::Ident(name) => name.clone(),
        // The same two spellings `encode_term` writes: a negated summand is the
        // subtraction, and anything else negated is `-x`.
        STerm::Add(left, right) => match right.as_ref() {
            STerm::Neg(inner) => format!("({} - {})", show_term(left), show_term(inner)),
            _ => format!("({} + {})", show_term(left), show_term(right)),
        },
        STerm::Neg(inner) => format!("(-{})", show_term(inner)),
        STerm::Lam(name, body) => format!("(\\{name}. {})", show_term(body)),
        STerm::Mul(left, right) => format!("({} * {})", show_term(left), show_term(right)),
        STerm::Pow(left, right) => format!("({} ^ {})", show_term(left), show_term(right)),
        STerm::Succ(inner) => format!("S({})", show_term(inner)),
        STerm::Eq(left, right) => format!("({} = {})", show_term(left), show_term(right)),
        STerm::Arrow(left, right) => format!("({} -> {})", show_term(left), show_term(right)),
        STerm::And(left, right) => format!("({} /\\ {})", show_term(left), show_term(right)),
        STerm::Le(left, right, witness) => format!(
            "({} <= {} (witness {}))",
            show_term(left),
            show_term(right),
            show_term(witness)
        ),
        STerm::ZEq(a, b, c, d) => format!(
            "({} - {} = {} - {})",
            show_term(a),
            show_term(b),
            show_term(c),
            show_term(d)
        ),
        STerm::Match(scrutinee, cases) => {
            let mut out = format!("match {} with", show_term(scrutinee));
            for case in cases {
                out.push_str(&format!(" | {}", case.ctor));
                if !case.binders.is_empty() {
                    out.push_str(&format!("({})", case.binders.join(", ")));
                }
                out.push_str(&format!(" => {}", show_term(&case.body)));
            }
            out
        }
        STerm::App(head, args) => format!(
            "{}({})",
            show_term(head),
            args.iter().map(show_term).collect::<Vec<_>>().join(", ")
        ),
        STerm::Or(left, right) => format!("({} \\/ {})", show_term(left), show_term(right)),
        STerm::Exists(name, body) => format!("exists {}. {}", name, show_term(body)),
        STerm::All(name, body) => format!("forall {}. {}", name, show_term(body)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The name a `<=` binds is the name its witness is written with.
    ///
    /// `forall k. k <= 0 (witness w)` used to read as `forall k. exists k. k + k = 0`: the
    /// binder was the letter `k` whatever the witness said, so the inner binder captured
    /// the outer one and a statement that is false in `Nat` was provable. A witness that
    /// is not a name keeps `k` when `k` is free and takes a numbered name when it is not.
    #[test]
    fn a_witness_names_the_binder_it_introduces() {
        let prop = |text: &str| crate::script::parse_goal(text).expect("the goal parses");
        let exists = |binder: &str| {
            Prop::Exists(intern(binder),
                Box::new(Prop::Eq(
                    Term::add(Term::var("k"), Term::var(binder)),
                    Term::lit(0),
                )),
            )
        };
        assert_eq!(
            prop("forall k. k <= 0 (witness w)"),
            Prop::All(intern("k"), Box::new(exists("w"))),
            "the witness `w` is the binder, so the statement's `k` stays free inside it"
        );
        assert_eq!(
            prop("forall k. k <= 0 (witness (k + 1))"),
            Prop::All(intern("k"), Box::new(exists("k1"))),
            "a witness that is a term keeps `k` unless `k` is taken, and here it is"
        );
        assert_eq!(
            prop("forall j. j <= 0 (witness 0)"),
            Prop::All(intern("j"), Box::new(Prop::Exists(intern("k"),
                Box::new(Prop::Eq(
                    Term::add(Term::var("j"), Term::var("k")),
                    Term::lit(0),
                )),
            ))),
            "nothing holds `k`, so the witness a reader expects is the name it gets"
        );
    }
    use crate::source;

    fn one(text: &str) -> Declaration {
        source::parse(&format!("burhan 1\n{text}"))
            .expect("source parses")
            .declarations
            .into_iter()
            .next()
            .expect("one declaration")
    }

    #[test]
    fn an_application_lowers_to_the_kernel_shape_for_a_definition_name() {
        let term = STerm::App(
            Box::new(STerm::Ident("double".into())),
            vec![STerm::Ident("n".into())],
        );
        assert_eq!(
            expr_with(&term, &Env::new(), Some("double")).expect("lowers"),
            Term::call("double", vec![Term::var("n")])
        );
    }

    #[test]
    fn a_definition_lowers_to_one_table_row() {
        let declaration = one("def double (n : Nat) : Nat := n + n");
        let Elaborated::Term(def) = definition(&declaration).expect("the definition elaborates") else {
            panic!("a Nat-valued definition is a term")
        };

        assert_eq!(def.name, "double");
        assert_eq!(def.params, vec!["n".to_string()]);
        assert_eq!(def.body, Term::var("n") + Term::var("n"));
    }

    #[test]
    fn a_body_of_the_wrong_sort_is_refused() {
        let declaration = one("def bad (n : Nat) : Nat := n = n");
        let error = definition(&declaration).expect_err("a proposition is not a Nat");

        assert!(error.message.contains("proposition"), "{}", error.message);
    }

    #[test]
    fn a_parameter_that_is_not_a_natural_is_refused() {
        let declaration = one("def bad (p : Prop) : Nat := p");
        let error = definition(&declaration).expect_err("Prop is not a parameter type");

        assert!(error.message.contains("`Prop`"), "{}", error.message);
    }

    #[test]
    fn a_nullary_definition_is_a_term_with_no_parameters() {
        let declaration = one("def zero : Nat := 0");
        let Elaborated::Term(def) = definition(&declaration).expect("a definition with no parameter elaborates") else {
            panic!("a Nat-valued definition is a term")
        };

        assert!(def.params.is_empty());
        assert_eq!(def.body, Term::Lit(0));
    }

    #[test]
    fn an_application_of_a_term_is_refused_by_the_lowering() {
        let term = STerm::App(
            Box::new(STerm::Add(Box::new(STerm::Ident("f".into())), Box::new(STerm::NatLit(1)))),
            vec![STerm::Ident("n".into())],
        );
        let error = expr(&term).expect_err("only a name can be applied");

        assert!(error.contains("only a name"), "{error}");
    }

    #[test]
    fn an_inequality_without_a_witness_is_refused_by_the_parser() {
        let error = source::parse("burhan 1\ntheorem near (x y : Nat) : x <= y := by auto")
            .expect_err("an inequality needs its witness");

        assert!(error.message.contains("witness"), "{}", error.message);
    }

    /// `a - b` is a subtraction, and `a - b = c - d` is still the one relation the
    /// library's statements are written as. The first used to be refused: with no
    /// sign in the kernel there was no way to write one difference as an equation,
    /// and `Neg` is what makes it expressible.
    #[test]
    fn one_difference_is_a_subtraction_and_two_are_one_relation() {
        let theorem = one("theorem one (a b c : Nat) : a - b = c := by identity");
        assert_eq!(
            show_term(theorem.type_expr.as_ref().expect("a statement")),
            "((a - b) = c)",
            "one difference is the sum with a negated summand"
        );

        let theorem = one("theorem two (a b c d : Nat) : a - b = c - d := by identity");
        assert_eq!(
            show_term(theorem.type_expr.as_ref().expect("a statement")),
            "(a - b = c - d)",
            "two differences stay the one relation the library writes"
        );
    }

    /// A sign is a term of the naturals and not a statement: the elaborator reads
    /// `-a` as a Nat, refuses it where a proposition is asked for, and names it.
    #[test]
    fn a_negation_is_a_natural_and_not_a_proposition() {
        let signed = STerm::Neg(Box::new(STerm::Ident("a".into())));
        assert_eq!(sort_of(&signed), Sort::Nat, "a sign is a number");

        let error = prop_in(&signed, &Env::new(), &Defs::default())
            .expect_err("a sign is not a statement");
        assert!(error.contains("Neg"), "{error}");

        let declaration = one("def signed (a : Nat) : Nat := -a");
        let Elaborated::Term(def) = definition(&declaration).expect("a sign is a Nat") else {
            panic!("a Nat-valued definition is a term")
        };
        assert_eq!(def.body, Term::Neg(Box::new(Term::var("a"))));
    }

    #[test]
    fn a_constructor_at_the_wrong_arity_is_refused() {
        let module = source::parse(
            "burhan 1\ninductive Pair : Type where\n  | pair : Pair -> Pair -> Pair\n\
             def one (a : Pair) : Pair := pair(a)",
        )
        .expect("source parses");
        let mut env = environment(&module).expect("the type declares");
        let error = definition_in(&module.declarations[1], &mut env, &Defs::default()).expect_err("arity is wrong");

        assert!(error.message.contains("constructor of 2 argument(s)"), "{}", error.message);
    }

    #[test]
    fn a_body_of_the_wrong_declared_type_is_refused() {
        let module = source::parse(
            "burhan 1\ninductive Bit : Type where\n  | zero : Bit\n\
             def bad : Bit := 1",
        )
        .expect("source parses");
        let mut env = environment(&module).expect("the type declares");
        let error = definition_in(&module.declarations[1], &mut env, &Defs::default()).expect_err("1 is not a Bit");

        assert!(error.message.contains("not a term of `Bit`"), "{}", error.message);
    }

    #[test]
    fn a_defined_term_parses_to_the_application_it_names() {
        let text = "def quad (n : Nat) : Nat := double(double(n))";
        let module = source::parse(&format!("burhan 1\n{text}")).expect("source parses");

        // The round-trip through the source printer is gone with the printer: it
        // wrote the old term language, and what is left to assert is what the
        // parser read.
        assert_eq!(
            module.declarations[0].proof,
            Proof::Term(STerm::App(
                Box::new(STerm::Ident("double".into())),
                vec![STerm::App(
                    Box::new(STerm::Ident("double".into())),
                    vec![STerm::Ident("n".into())]
                )]
            ))
        );
    }
}

#[cfg(test)]
mod scope_tests {
    use crate::kernel::{self, Env};

    /// A binder that is not on the goal line's leading `forall` prefix reaches
    /// application position. Before the `scope` push in `prop_bound`, the first of
    /// these refused `Unknown("f")` and the second refused at its second `intros`
    /// with "the goal has no binder", because the inner binder never entered the
    /// scope the elaborator reads.
    #[test]
    fn a_binder_inside_the_body_applies() {
        for text in [
            "script 1\ngoal: exists f. f(0) = 0\nsteps:\n  exists (\\x. x)\n  identity\n",
            "script 1\ngoal: forall n. (forall f. f(0) = f(0))\nsteps:\n  intros\n  identity\n",
            "script 1\ngoal: forall a. (exists f. f(0) = a)\nsteps:\n  intros\n  exists (\\x. x + a)\n  identity\n",
        ] {
            let thm = kernel::run_script(&Env::nat(), text)
                .unwrap_or_else(|e| panic!("{text}\nrefused: {e}"));
            assert!(thm.steps() >= 2, "{text}\nclosed in {} steps", thm.steps());
        }
    }

    /// The other half, and the reason the fix is in `prop_bound` and not in
    /// `frame_variables`: a name that nothing binds is still refused. Widening the
    /// scope to the body's own binders must not turn a typo into a variable.
    #[test]
    fn an_unbound_name_is_still_refused() {
        let text = "script 1\ngoal: exists f. g(0) = 0\nsteps:\n  exists (\\x. x)\n  identity\n";
        let err = kernel::run_script(&Env::nat(), text).expect_err("an unbound name must refuse");
        assert!(err.contains("g"), "{err}");
    }
}
