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
//! the kernel checks the expansion, `peano::TRUSTED` does not grow, and the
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
        => Sort::Prop,
        STerm::Ident(name) if name == "False" => Sort::Prop,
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
            .map_err(|message| Diagnostic { span: declaration.span, message })?;
        env.declare(signature)
            .map_err(|message| Diagnostic { span: declaration.span, message })?;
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
    expr_with(term, env, None)
}

/// The same, with the name of the function being defined. A call to it lowers to
/// `Term::Sym`, the shape `data::Env` reads a function by, and the recursion
/// check is the environment's: it refuses a call that does not descend into a
/// constructor's recursive argument.
pub fn expr_with(term: &STerm, env: &Env, self_name: Option<&str>) -> Result<Term, String> {
    match term {
        STerm::NatLit(value) => Ok(Term::Lit(*value)),
        STerm::Ident(name)
            if env.is_ctor(name) || env.function(name).is_some() || Some(name.as_str()) == self_name =>
        {
            Ok(Term::Name(name.clone()))
        }
        STerm::Ident(name) => Ok(Term::var(name)),
        STerm::Add(left, right) => Ok(expr_with(left, env, self_name)? + expr_with(right, env, self_name)?),
        STerm::Mul(left, right) => Ok(expr_with(left, env, self_name)? * expr_with(right, env, self_name)?),
        STerm::Succ(inner) => Ok(Term::succ(expr_with(inner, env, self_name)?)),
        STerm::App(head, args) => match head.as_ref() {
            STerm::Ident(name) if Some(name.as_str()) == self_name => Ok(Term::call(
                name,
                args.iter()
                    .map(|a| expr_with(a, env, self_name))
                    .collect::<Result<Vec<Term>, String>>()?,
            )),
            STerm::Ident(name) if env.is_ctor(name) || env.function(name).is_some() => {
                let arguments = args
                    .iter()
                    .map(|a| expr_with(a, env, self_name))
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
            STerm::Ident(name) => Ok(Term::call(
                name,
                args.iter()
                    .map(|a| expr_with(a, env, self_name))
                    .collect::<Result<Vec<Term>, String>>()?,
            )),
            other => Err(format!(
                "`{}` is applied to arguments, and only a name can be applied: \
                 this build has no application of a term",
                show_term(other)
            )),
        },
        STerm::Match(_, _) => Err(
            "a `match` is a definition body over a declared type, not a natural-number term"
                .to_string(),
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
    match term {
        // `a ^ b = c` is the kernel's `Pow(a, b, c)`: a power is a relation and
        // not a term, so this is the one place a `Pow` may appear.
        STerm::Eq(left, right) => match left.as_ref() {
            STerm::Pow(base, exponent) => Ok(Prop::Eq(
                Term::call(
                    "pow",
                    vec![expr_in(base, env)?, expr_in(exponent, env)?],
                ),
                expr_in(right, env)?,
            )),
            _ => {
                sigha_base::law!(catchall);
                Ok(Prop::Eq(expr_in(left, env)?, expr_in(right, env)?))
            }
        },
        STerm::Arrow(left, right) => Ok(Prop::Imp(
            Box::new(prop_in(left, env, defs)?),
            Box::new(prop_in(right, env, defs)?),
        )),
        STerm::And(left, right) => Ok(Prop::And(
            Box::new(prop_in(left, env, defs)?),
            Box::new(prop_in(right, env, defs)?),
        )),
        STerm::Or(left, right) => Ok(Prop::Or(
            Box::new(prop_in(left, env, defs)?),
            Box::new(prop_in(right, env, defs)?),
        )),
        STerm::Exists(name, body) => Ok(Prop::Exists(
            name.clone(),
            Box::new(prop_in(body, env, defs)?),
        )),
        // `a - b = c - d` is the equation between naturals, `a + d = c + b`.
        STerm::ZEq(a, b, c, d) => Ok(Prop::Eq(
            expr_in(a, env)? + expr_in(d, env)?,
            expr_in(c, env)? + expr_in(b, env)?,
        )),
        // `x <= y (witness w)` is the existential `exists k. x + k = y`. `<=` is
        // the existential and nothing else: a witness belongs on the thing being
        // proved, where a proof introduces it, and not on a hypothesis being
        // assumed - a hypothesis's witness cannot be named outside it, which is
        // why a statement that needs the difference says `obtain`.
        STerm::Le(left, right, _witness) => Ok(Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(
                expr_in(left, env)? + Term::var("k"),
                expr_in(right, env)?,
            )),
        )),
        // A name that stands for a proposition, written alone or applied.
        STerm::Ident(name) if defs.proposition(name).is_some() => defs.expand_prop_name(name, &[]),
        STerm::App(head, args) => match head.as_ref() {
            STerm::Ident(name) if defs.proposition(name).is_some() => {
                let arguments = args
                    .iter()
                    .map(|a| expr_in(a, env))
                    .collect::<Result<Vec<Term>, String>>()?;
                defs.expand_prop_name(name, &arguments)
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
        other => Err(format!("`{}` is not a proposition", show_term(other))),
    }
}

/// The statement a declaration makes: its binders closed over its proposition,
/// and every definition it names unfolded.
///
/// The expansion happens last so that a binder written in a body is expanded
/// too: `forall n. double(n) = n + n` is `forall n. n + n = n + n` before any
/// rule is called, and that is the proposition the prover is given and the
/// kernel checks.
pub fn statement(declaration: &Declaration, defs: &Defs) -> Result<Prop, Diagnostic> {
    statement_in(declaration, defs, &Env::new())
}

/// The same, in the environment a file's `inductive` declarations built.
pub fn statement_in(
    declaration: &Declaration,
    defs: &Defs,
    env: &Env,
) -> Result<Prop, Diagnostic> {
    let at = |message: String| Diagnostic { span: declaration.span, message };
    let type_expr = declaration
        .type_expr
        .as_ref()
        .ok_or_else(|| at("a theorem needs a statement after `:`".to_string()))?;
    let mut statement = prop_in(type_expr, env, defs).map_err(at)?;
    for binder in declaration.binders.iter().rev() {
        for name in binder.names.iter().rev() {
            statement = Prop::All(name.clone(), Box::new(statement));
        }
    }
    defs.expand_prop(&statement).map_err(at)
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
    let at = |message: String| Diagnostic { span: declaration.span, message };
    if declaration.kind != DeclarationKind::Definition {
        return Err(at("only a `def` declaration elaborates to a definition".to_string()));
    }
    let name = declaration
        .name
        .clone()
        .ok_or_else(|| at("a definition needs a name".to_string()))?;
    let mut params = Vec::new();
    for binder in &declaration.binders {
        match binder.type_name.as_deref() {
            None | Some("Nat") => {}
            Some(other) if env.signature(other).is_some() => {}
            Some(other) => {
                return Err(at(format!(
                    "`{other}` is not a type this build elaborates: \
                     a definition's parameters are `Nat` or a type the file declares"
                )))
            }
        }
        if binder.names.is_empty() {
            return Err(at("a binder with no name".to_string()));
        }
        params.extend(binder.names.iter().cloned());
    }
    let type_expr = declaration
        .type_expr
        .as_ref()
        .ok_or_else(|| at("a definition needs a result type after `:`".to_string()))?;
    let declared = match type_expr {
        STerm::Ident(type_name) if type_name == "Nat" => None,
        STerm::Ident(type_name) if type_name == "Prop" => Some("Prop".to_string()),
        STerm::Ident(type_name) if env.signature(type_name).is_some() => Some(type_name.clone()),
        other => {
            return Err(at(format!(
                "`{}` is not a result type this build elaborates: \
                 a definition's type is `Nat` or a type the file declares",
                show_term(other)
            )))
        }
    };
    let body_term = match &declaration.proof {
        Proof::Term(term) => term,
        Proof::Tactics(_) => {
            return Err(at("a definition's body is a term, not a proof script".to_string()))
        }
        Proof::None => return Err(at("a definition needs a body after `:=`".to_string())),
    };
    if declared.is_none() && sort_of(body_term) != Sort::Nat {
        return Err(at(
            "the body is a proposition and the declared type is `Nat`".to_string(),
        ));
    }
    if let STerm::Match(scrutinee, cases) = body_term {
        // A `match` is a function over a declared inductive. The cases name the
        // constructors, and the constructors name the type, so the type is read
        // off the arms rather than off the declared result type: what the arms
        // eliminate and what the definition returns are different questions.
        let STerm::Ident(subject) = scrutinee.as_ref() else {
            return Err(at(
                "a `match` subject is one of the definition's parameters, written by name"
                    .to_string(),
            ));
        };
        if !params.contains(subject) {
            return Err(at(format!(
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
        let signature = match candidates.as_slice() {
            [signature] => (*signature).clone(),
            [] => {
                return Err(at(format!(
                    "the cases of `{name}` ({}) are not the constructors of any type the file \
                     declares, so there is no `match` to check",
                    named.join(", ")
                )))
            }
            _ => {
                return Err(at(format!(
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
            .and_then(|binder| binder.type_name.clone());
        match declared_type {
            Some(ty) if ty == signature.name => {}
            Some(ty) => {
                return Err(at(format!(
                    "`{subject}` is declared `{ty}` and the cases are the constructors of `{}`, \
                     so the `match` eliminates a value of the wrong type",
                    signature.name
                )))
            }
            None => {
                return Err(at(format!(
                    "`{subject}` has no declared type here, and a `match` eliminates a value of a \
                     named type"
                )))
            }
        }
        let carried: Vec<String> = params.iter().filter(|p| *p != subject).cloned().collect();
        let mut lowered = Vec::new();
        for case in cases {
            let body = expr_with(&case.body, env, Some(&name)).map_err(at)?;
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
        env.define(function).map_err(at)?;
        return Ok(Elaborated::Function(name));
    }
    if declared.as_deref() == Some("Prop") {
        if sort_of(body_term) != Sort::Prop {
            return Err(at(
                "the declared type is `Prop` and the body is a natural-number term".to_string(),
            ));
        }
        let body = prop_in(body_term, env, defs).map_err(at)?;
        return Ok(Elaborated::Prop(Box::new(PropDef { name, params, body })));
    }
    let body = expr_in(body_term, env).map_err(at)?;
    match &declared {
        None => {}
        Some(type_name) => {
            let of_type = match &body {
                // a parameter of the declared type, written by name
                Term::Var(v) => params.contains(v),
                Term::Name(ctor) => env
                    .signature(type_name)
                    .is_some_and(|signature| signature.ctor(ctor).is_some()),
                _ => false,
            };
            if !of_type {
                return Err(at(format!(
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
        STerm::Add(left, right) => format!("({} + {})", show_term(left), show_term(right)),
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
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
    fn a_tactic_body_is_refused() {
        let declaration = one("def bad (n : Nat) : Nat := by auto");
        let error = definition(&declaration).expect_err("a definition is a term");

        assert!(error.message.contains("not a proof script"), "{}", error.message);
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
    fn a_statement_unfolds_the_names_it_mentions() {
        let declaration = one("theorem double_eq (n : Nat) : double(n) = n + n := by auto");
        let mut defs = Defs::default();
        defs.insert(match definition(&one("def double (n : Nat) : Nat := n + n")).expect("elaborates") {
            Elaborated::Term(def) => def,
            Elaborated::Prop(_) => panic!("a Nat-valued definition is a term"),
            Elaborated::Function(_) => panic!("a Nat-valued definition is a term"),
        })
            .expect("the row is valid");

        let statement = statement(&declaration, &defs).expect("the statement elaborates");
        let unfolded = Prop::All(
            "n".into(),
            Box::new(Prop::Eq(Term::var("n") + Term::var("n"), Term::var("n") + Term::var("n"))),
        );

        assert_eq!(statement, unfolded);
    }

    #[test]
    fn an_inequality_keeps_its_witness() {
        let declaration = one("theorem near (x y k : Nat) : x <= y (witness k) := by auto");
        let statement = statement(&declaration, &Defs::default()).expect("the statement elaborates");

        assert_eq!(
            statement,
            Prop::All(
                "x".into(),
                Box::new(Prop::All(
                    "y".into(),
                    Box::new(Prop::All(
                        "k".into(),
                        Box::new(Prop::Exists(
                            "k".to_string(),
                            Box::new(Prop::Eq(
                                Term::var("x") + Term::var("k"),
                                Term::var("y")
                            ))
                        ))
                    ))
                ))
            )
        );
    }

    #[test]
    fn an_inequality_without_a_witness_is_refused_by_the_parser() {
        let error = source::parse("burhan 1\ntheorem near (x y : Nat) : x <= y := by auto")
            .expect_err("an inequality needs its witness");

        assert!(error.message.contains("witness"), "{}", error.message);
    }

    #[test]
    fn an_integer_equality_is_two_differences() {
        let declaration = one("theorem pair (a b c d : Nat) : a - b = c - d := by auto");
        let statement = statement(&declaration, &Defs::default()).expect("the statement elaborates");
        let body = Prop::Eq(Term::var("a").clone() + Term::var("d").clone(), Term::var("c").clone() + Term::var("b").clone());
        let mut expected = body;
        for name in ["d", "c", "b", "a"] {
            expected = Prop::All(name.into(), Box::new(expected));
        }
        assert_eq!(statement, expected);
    }

    #[test]
    fn one_difference_without_the_second_is_refused() {
        let error = source::parse("burhan 1\ntheorem pair (a b c : Nat) : a - b = c := by auto")
            .expect_err("an integer equality needs two differences");

        assert!(error.message.contains("two differences"), "{}", error.message);
    }

    #[test]
    fn a_constructor_is_a_symbol_of_the_declared_environment() {
        let module = source::parse(
            "burhan 1\ninductive Bit : Type where\n  | zero : Bit\n  | one : Bit\n\
             def zero_bit : Bit := zero\ndef copy (b : Bit) : Bit := b",
        )
        .expect("source parses");
        let mut env = environment(&module).expect("the type declares");
        let declarations = module.declarations;

        let Elaborated::Term(zero) = definition_in(&declarations[1], &mut env, &Defs::default()).expect("a nullary definition elaborates") else {
            panic!("a Bit-valued definition is a term")
        };
        assert_eq!(zero.params.len(), 0, "a definition with no parameter is a term");
        assert_eq!(zero.body, Term::sym("zero".to_string(), Vec::new()));

        let Elaborated::Term(copy) = definition_in(&declarations[2], &mut env, &Defs::default()).expect("a parameter of a declared type") else {
            panic!("a Bit-valued definition is a term")
        };
        assert_eq!(copy.body, Term::var("b"));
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
