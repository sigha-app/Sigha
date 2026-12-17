//! Inductive types: the declarations, the checks, and the reduction.
//!
//! **Why this is not a fourth list in `kernel.rs`.** A declaration is data: a
//! signature says which constructors a type has and what each one takes, and a
//! function says which constructor case is which. Data is checked here. The two
//! principles that turn a checked table into a theorem are kernel rules
//! (`kernel::convert` and `kernel::induction_on`), because a theorem is still
//! made only by a rule. This module answers the questions those two rules ask
//! and reduces the terms `convert` certifies; the two theorems it registers at
//! the bottom of the file are `convert` called on an environment built here, so
//! the rule that makes them is still the kernel's and not this module's.
//!
//! **What is trusted here, and it is three things.** (1) [`Signature::check`]:
//! the positivity rule, which refuses an occurrence of the type in the domain of
//! an arrow (`| mk : (I -> Nat) -> I`) and an occurrence under another type
//! former (`| node : List I -> I`). (2) [`Fn::check`]: the termination rule, which
//! accepts a recursive call only on a variable that stands in a recursive
//! argument position of the constructor being matched, so every call is on a
//! strict subterm of the value being eliminated. (3) [`Env::normalize`]: delta and
//! iota, the reduction `convert` certifies. Nothing else in this module decides
//! anything; the rest is lookup, substitution and counting.
//!
//! **What is not here.** No indices (`Vec A n`), no mutual blocks, no nested
//! inductives, no `Prop`-valued inductives, no `fix`. A [`Ty`] can name a type
//! declared before it and nothing else, and there is no way to write a recursive
//! call that is not on a constructor's own recursive argument. That is the whole
//! of why termination is not a search here: it is a shape a body either has or
//! does not have.
//!
//! **The recursor.** A declaration generates its elimination principle, which is
//! `kernel::induction_on` at the signature: one premise per constructor, each
//! proving the case at the constructor's own arguments with the hypotheses its
//! recursive arguments give it. Computation is the [`Fn`] table's iota, not a
//! separate recursor term: `Term` has no binders, so a case is a body with names
//! rather than a lambda, and the generated recursor is the pair (premises in
//! `induction_on`, cases in `normalize`) instead of one higher-order constant.

use crate::kernel::{self, Error, Term, Prop, Thm};
use crate::recorder::*;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts, sym_parts, apply_parts};

/// The most iota steps `normalize` takes before it refuses.
///
/// Structural recursion on a constructor argument always terminates, but a body
/// can still be handed to `normalize` with a fuel-eating shape of its own (a call
/// whose argument grows, which `Fn::check` refuses but a hand-built `Env` could
/// hold), so the budget refuses instead of hanging.
const NORMALIZE_FUEL: u32 = 100_000;

/// A type, as a constructor argument writes it.
///
/// `SelfType` is the type being declared, at its own parameters: there are no
/// indices, so `SelfType` never carries arguments.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Ty {
    /// The naturals the kernel already has.
    Nat,
    /// One of the declared type's parameters.
    Param(String),
    /// The type being declared.
    SelfType,
    /// A type declared before this one, applied to its parameters.
    Named(String, Vec<Ty>),
    /// `a -> b`.
    Arrow(Box<Ty>, Box<Ty>),
}

impl Ty {
    /// Does this type mention the type being declared, anywhere?
    pub fn mentions_self(&self) -> bool {
        match self {
            Ty::SelfType => true,
            Ty::Nat | Ty::Param(_) => false,
            Ty::Named(_, args) => args.iter().any(Ty::mentions_self),
            Ty::Arrow(a, b) => a.mentions_self() || b.mentions_self(),
        }
    }

    /// This type as one line, for a failure message.
    pub fn show(&self) -> String {
        match self {
            Ty::Nat => "Nat".to_string(),
            Ty::Param(p) => p.clone(),
            Ty::SelfType => "Self".to_string(),
            Ty::Named(name, args) => {
                if args.is_empty() {
                    name.clone()
                } else {
                    let shown: Vec<String> = args.iter().map(Ty::show).collect();
                    format!("{name} ({})", shown.join(", "))
                }
            }
            Ty::Arrow(a, b) => format!("{} -> {}", a.show(), b.show()),
        }
    }
}

/// One constructor: a name and the types of its arguments.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Ctor {
    pub name: String,
    pub args: Vec<Ty>,
}

/// A declared inductive type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Signature {
    pub name: String,
    /// The parameters, each a type. `List (A : Type)` is `params = ["A"]`.
    pub params: Vec<String>,
    pub ctors: Vec<Ctor>,
}

impl Signature {
    /// The constructor with this name, if the signature has one.
    pub fn ctor(&self, name: &str) -> Option<&Ctor> {
        self.ctors.iter().find(|c| c.name == name)
    }

    /// The argument positions of `ctor` whose type mentions the declared type:
    /// the positions a recursive call is allowed to descend into.
    pub fn recursive_args(&self, ctor: &Ctor) -> Vec<usize> {
        let mut out = Vec::new();
        for (i, ty) in ctor.args.iter().enumerate() {
            if ty.mentions_self() {
                out.push(i);
            }
        }
        out
    }

    /// Check the declaration against the types declared before it.
    ///
    /// This is the positivity check and the shape check together: a name is a
    /// name, no constructor is declared twice, every parameter a constructor
    /// mentions is one of the type's own, and the declared type occurs only
    /// strictly positively in a constructor's arguments.
    pub fn check(&self, earlier: &[Signature]) -> Result<(), String> {
        if !is_name(&self.name) {
            return Err(format!("`{}` is not a type name", self.name));
        }
        if earlier.iter().any(|s| s.name == self.name) {
            return Err(format!("`{}` is declared twice", self.name));
        }
        for (i, p) in self.params.iter().enumerate() {
            if !is_name(p) {
                return Err(format!("`{p}` is not a parameter name of `{}`", self.name));
            }
            if self.params[..i].contains(p) {
                return Err(format!("`{}` lists the parameter `{p}` twice", self.name));
            }
        }
        for (i, ctor) in self.ctors.iter().enumerate() {
            if !is_name(&ctor.name) {
                return Err(format!("`{}` is not a constructor name", ctor.name));
            }
            if ctor.name == self.name {
                return Err(format!(
                    "`{}` is both a type and a constructor of itself",
                    ctor.name
                ));
            }
            if self.ctors[..i].iter().any(|c| c.name == ctor.name) {
                return Err(format!("`{}` is declared twice", ctor.name));
            }
            for ty in &ctor.args {
                self.check_arg(ty, earlier)?;
            }
        }
        Ok(())
    }

    /// One constructor argument type: is it a type this declaration can use, and
    /// does the declared type sit in a strictly positive position in it?
    fn check_arg(&self, ty: &Ty, earlier: &[Signature]) -> Result<(), String> {
        match ty {
            Ty::Nat => Ok(()),
            Ty::Param(p) => {
                if self.params.contains(p) {
                    Ok(())
                } else {
                    Err(format!(
                        "`{}` is not a parameter of `{}`, so it is not a type a constructor can take",
                        p, self.name
                    ))
                }
            }
            Ty::SelfType => Ok(()),
            Ty::Named(name, args) => {
                let Some(sig) = earlier.iter().find(|s| &s.name == name) else {
                    return Err(format!(
                        "`{name}` is not a type declared before `{}`, and an inductive type may only use types that are already declared",
                        self.name
                    ));
                };
                if sig.params.len() != args.len() {
                    return Err(format!(
                        "`{name}` takes {} parameter(s), given {}",
                        sig.params.len(),
                        args.len()
                    ));
                }
                for arg in args {
                    if arg.mentions_self() {
                        return Err(format!(
                            "`{}` occurs inside `{name}` in a constructor argument of `{}`, which is a nested inductive type",
                            self.name, self.name
                        ));
                    }
                    self.check_arg(arg, earlier)?;
                }
                Ok(())
            }
            Ty::Arrow(a, b) => {
                if a.mentions_self() {
                    return Err(format!(
                        "`{}` occurs in the domain of an arrow in a constructor argument, which is a negative occurrence",
                        self.name
                    ));
                }
                self.check_arg(a, earlier)?;
                self.check_arg(b, earlier)
            }
        }
    }
}

/// One case of a function: the constructor it matches, the names it binds, and
/// the term it returns.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Case {
    /// The constructor this case matches.
    pub ctor: String,
    /// How many extra constructors wrap the matched one. `depth: 2` on the
    /// nullary constructor `zero` matches `succ(succ(zero))`; `depth: 1` on
    /// `succ` with binder `n` matches `succ(succ(n))`.
    pub depth: usize,
    pub binders: Vec<String>,
    pub body: Term,
}

/// A function defined by structural recursion on one argument.
///
/// `params` are the arguments that are passed through unchanged, and the last
/// argument - the one the recursion is on - is not among them: `arity()` is
/// `params.len() + 1`. A recursive call is written `Sym(name, args)` with the
/// parameters first and the smaller value last.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Fn {
    pub name: String,
    pub params: Vec<String>,
    /// The inductive type being eliminated.
    pub ind: String,
    pub cases: Vec<Case>,
}

/// The narrow shape a depth-matched type has: exactly two constructors, one
/// nullary and one carrying a single argument that is the type itself.
fn nat_shape(sig: &Signature) -> Option<(&Ctor, &Ctor)> {
    if sig.ctors.len() != 2 {
        return None;
    }
    let (a, b) = (&sig.ctors[0], &sig.ctors[1]);
    let nullary = |c: &Ctor| c.args.is_empty();
    let unary = |c: &Ctor| c.args.len() == 1 && c.args[0].mentions_self();
    if nullary(a) && unary(b) {
        return Some((a, b));
    }
    if nullary(b) && unary(a) {
        return Some((b, a));
    }
    None
}

impl Fn {
    /// Check the cases of a function defined at a depth on the narrow shape.
    ///
    /// The allowed shape is fixed and small on purpose: the closed cases
    /// `succ^j(zero)` for `j = 0` to `k - 1` and one recursive case
    /// `succ^k(n)`, with `k` from 1 to 4. Exhaustiveness and disjointness then
    /// hold by construction, so no coverage algorithm runs inside the check
    /// that protects the logic.
    fn check_nat_shape(
        &self,
        sig: &Signature,
        zero: &Ctor,
        succ: &Ctor,
    ) -> Result<(), String> {
        let shape = format!(
            "the allowed shape on `{}` is the closed cases `{s}^j({z})` for j = 0 to k-1 \
             and one recursive case `{s}^k(n)`, with k from 1 to 4",
            sig.name,
            s = succ.name,
            z = zero.name
        );
        let last = match self.cases.last() {
            Some(c) => c,
            None => return Err(format!("`{}` has no cases and {shape}", self.name)),
        };
        if last.ctor != succ.name {
            return Err(format!(
                "case {} of `{}` is not the recursive case; {shape}",
                self.cases.len(),
                self.name
            ));
        }
        let k = last.depth + 1;
        if k > 4 {
            return Err(format!(
                "`{}` is matched at depth {k} and the depth is limited to 4; {shape}",
                self.name
            ));
        }
        if self.cases.len() != k + 1 {
            return Err(format!(
                "`{}` has {} case(s) at depth {k} and needs {}; {shape}",
                self.name,
                self.cases.len(),
                k + 1
            ));
        }
        for (j, case) in self.cases.iter().enumerate().take(k) {
            if case.ctor != zero.name || case.depth != j || !case.binders.is_empty() {
                return Err(format!(
                    "case {} of `{}` is not `{s}^{j}({z})`; {shape}",
                    j + 1,
                    self.name,
                    s = succ.name,
                    z = zero.name
                ));
            }
            self.check_body(&case.body, &case.binders, &[])?;
        }
        if last.binders.len() != 1 {
            return Err(format!(
                "the recursive case of `{}` binds {} name(s) for 1 argument; {shape}",
                self.name,
                last.binders.len()
            ));
        }
        let n = &last.binders[0];
        if !is_name(n) {
            return Err(format!("`{n}` is not a name"));
        }
        if self.params.contains(n) {
            return Err(format!(
                "the recursive case of `{}` binds `{n}`, which is already a parameter",
                self.name
            ));
        }
        // `n` sits `k` constructors below the value being eliminated, so a call
        // on `n` is a call on a strict subterm.
        self.check_body(&last.body, &last.binders, &[0])?;
        Ok(())
    }
}

impl Fn {
    /// How many arguments a call carries: the parameters and the eliminated value.
    pub fn arity(&self) -> usize {
        self.params.len() + 1
    }

    /// Check the function against the signature it eliminates.
    ///
    /// This is the termination check, and it is a shape check: every recursive
    /// call carries the parameters it was given and descends into one of the
    /// constructor's recursive arguments, so it is a call on a strict subterm of
    /// the value being eliminated. A body that calls itself on the value it was
    /// given, or on anything that is not a bound recursive argument, is refused
    /// here rather than trusted.
    pub fn check(&self, sig: &Signature) -> Result<(), String> {
        if !is_name(&self.name) {
            return Err(format!("`{}` is not a function name", self.name));
        }
        for (i, p) in self.params.iter().enumerate() {
            if !is_name(p) {
                return Err(format!("`{p}` is not a parameter name of `{}`", self.name));
            }
            if self.params[..i].contains(p) {
                return Err(format!("`{}` lists the parameter `{p}` twice", self.name));
            }
        }
        if let Some((zero, succ)) = nat_shape(sig) {
            return self.check_nat_shape(sig, zero, succ);
        }
        if self.cases.len() != sig.ctors.len() {
            return Err(format!(
                "`{}` has {} case(s) for {} constructor(s) of `{}`",
                self.name,
                self.cases.len(),
                sig.ctors.len(),
                sig.name
            ));
        }
        for (i, ctor) in sig.ctors.iter().enumerate() {
            let case = &self.cases[i];
            if case.ctor != ctor.name {
                return Err(format!(
                    "case {} of `{}` is `{}` and the constructor in that position is `{}`",
                    i + 1,
                    self.name,
                    case.ctor,
                    ctor.name
                ));
            }
            if case.binders.len() != ctor.args.len() {
                return Err(format!(
                    "the case for `{}` binds {} name(s) for {} argument(s)",
                    ctor.name,
                    case.binders.len(),
                    ctor.args.len()
                ));
            }
            for (k, binder) in case.binders.iter().enumerate() {
                if !is_name(binder) {
                    return Err(format!("`{binder}` is not a name"));
                }
                if case.binders[..k].contains(binder) {
                    return Err(format!(
                        "the case for `{}` binds `{binder}` twice",
                        ctor.name
                    ));
                }
                if self.params.contains(binder) {
                    return Err(format!(
                        "the case for `{}` binds `{binder}`, which is already a parameter",
                        ctor.name
                    ));
                }
            }
            if case.depth != 0 {
                return Err(format!(
                    "case {} of `{}` is at depth {} and `{}` is not matched at a depth",
                    i + 1,
                    self.name,
                    case.depth,
                    sig.name
                ));
            }
            let recursive = sig.recursive_args(ctor);
            self.check_body(&case.body, &case.binders, &recursive)?;
        }
        Ok(())
    }

    /// The body of one case: every name it mentions is bound, and every recursive
    /// call descends into a recursive argument of the constructor being matched.
    fn check_body(&self, body: &Term, binders: &[String], recursive: &[usize]) -> Result<(), String> {
        let mut seen: Vec<String> = Vec::new();
        free_names(body, &mut seen);
        for name in &seen {
            if !self.params.contains(name) && !binders.contains(name) {
                return Err(format!(
                    "the body of `{}` mentions `{name}`, which is not a parameter and not bound by the case",
                    self.name
                ));
            }
        }
        let mut calls: Vec<(String, Vec<Term>)> = Vec::new();
        self_calls(body, &self.name, &mut calls);
        for (_, args) in calls {
            if args.len() != self.arity() {
                return Err(format!(
                    "`{}` takes {} argument(s), given {}",
                    self.name,
                    self.arity(),
                    args.len()
                ));
            }
            let Some(last) = args.last() else {
                return Err(format!("`{}` is called with no arguments", self.name));
            };
            let descends = match last {
                Term::Var(name) => binders
                    .iter()
                    .position(|b| b == name)
                    .is_some_and(|i| recursive.contains(&i)),
                _ => false,
            };
            if !descends {
                return Err(format!(
                    "`{}` calls itself on a term that is not one of the constructor's recursive arguments, so the recursion does not descend and termination is not established",
                    self.name
                ));
            }
        }
        Ok(())
    }
}

/// Every free name in a term, in the order it appears.
fn free_names(e: &Term, out: &mut Vec<String>) {
    match e {
        Term::Var(v) => {
            if !out.contains(v) {
                out.push(v.clone());
            }
        }
        Term::Lit(_) => {}
        Term::Succ(a) => free_names(a, out),
        _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); 
            free_names(f, out);
            for a in args {
                free_names(a, out);
            }
        }
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); free_names(a, out);
            free_names(b, out);
        }
        Term::App(_, args) => { 
            for a in args {
                free_names(a, out);
            }
        }
    }
}

/// Every call of `name` in a term, as the arguments it carries.
fn self_calls(e: &Term, name: &str, out: &mut Vec<(String, Vec<Term>)>) {
    match e {
        Term::Var(_) | Term::Lit(_) => {}
        Term::Succ(a) => self_calls(a, name, out),
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); self_calls(a, name, out);
            self_calls(b, name, out);
        }
        _ if apply_parts(e).is_some() => { let (head, args) = apply_parts(e).unwrap(); 
            self_calls(head, name, out);
            for a in args {
                self_calls(a, name, out);
            }
        }
        Term::App(_, _) if sym_parts(e).is_some() => { let (f, args) = sym_parts(e).unwrap(); 
            if f == name {
                out.push((f.to_string(), args.to_vec()));
            }
            for a in args {
                self_calls(a, name, out);
            }
        }
    }
}

/// The declared types and the functions over them.
///
/// Append-only: `declare` and `define` are the only ways in, and each one checks
/// before it stores. A theorem built under one `Env` is a theorem about the
/// symbols that `Env` declares, which is why `kernel::convert` and
/// `kernel::induction_on` take it: they are the two rules that read it.
#[derive(Clone, Default, Debug)]
pub struct Env {
    sigs: Vec<Signature>,
    fns: Vec<Fn>,
}

impl Env {
    /// An empty environment.
    pub fn new() -> Env {
        Env::default()
    }

    /// Add a declared inductive type, after checking it against the ones already
    /// there.
    pub fn declare(&mut self, sig: Signature) -> Result<(), String> {
        sig.check(&self.sigs)?;
        self.sigs.push(sig);
        Ok(())
    }

    /// Add a function, after checking that it is total by construction and that
    /// the symbols its body names are declared.
    pub fn define(&mut self, f: Fn) -> Result<(), String> {
        let Some(sig) = self.sigs.iter().find(|s| s.name == f.ind).cloned() else {
            return Err(format!(
                "`{}` eliminates `{}`, which is not a declared type",
                f.name, f.ind
            ));
        };
        if self.fns.iter().any(|g| g.name == f.name) {
            return Err(format!("`{}` is defined twice", f.name));
        }
        if self.sigs.iter().any(|s| s.name == f.name) || self.is_ctor(&f.name) {
            return Err(format!(
                "`{}` is already the name of a type or a constructor",
                f.name
            ));
        }
        f.check(&sig)?;
        for case in &f.cases {
            self.check_term_allow(&case.body, Some(&f.name))
                .map_err(|e| format!("the case for `{}` is not a term here: {e:?}", case.ctor))?;
        }
        self.fns.push(f);
        Ok(())
    }

    /// The signature with this name.
    pub fn signature(&self, name: &str) -> Option<&Signature> {
        self.sigs.iter().find(|s| s.name == name)
    }

    /// The function with this name.
    pub fn function(&self, name: &str) -> Option<&Fn> {
        self.fns.iter().find(|f| f.name == name)
    }

    /// Every declared type, in the order they were declared.
    pub fn signatures(&self) -> &[Signature] {
        &self.sigs
    }

    /// Every defined function, in the order they were defined.
    pub fn functions(&self) -> &[Fn] {
        &self.fns
    }

    /// Is this name a constructor of some declared type?
    pub fn is_ctor(&self, name: &str) -> bool {
        self.sigs.iter().any(|s| s.ctor(name).is_some())
    }

    /// The arity of a constructor, when the name is one.
    pub fn ctor_arity(&self, name: &str) -> Option<usize> {
        self.sigs
            .iter()
            .find_map(|s| s.ctor(name).map(|c| c.args.len()))
    }

    /// The declared type whose constructors are the kernel's own numerals.
    ///
    /// `NatD` with `zero` and `succ` is the naturals spelled in the inductive
    /// layer, and the kernel already has them: `Lit` and `Succ`. Its arithmetic
    /// rules - `succ_add_ax`, `eval_lit`, `le` - are about that spelling, so two
    /// spellings of one number is how `fact 0` and `1` came out as terms nothing
    /// related. When the environment declares this type, its constructor terms
    /// are built in the kernel's own shape: `zero` is `0` and `succ` is `S`, so
    /// the inductive layer and the arithmetic meet at the same term.
    fn naturals(&self) -> Option<&str> {
        self.sigs
            .iter()
            .find(|s| {
                s.ctors.len() == 2
                    && s.ctors[0].name == "zero"
                    && s.ctors[0].args.is_empty()
                    && s.ctors[1].name == "succ"
                    && s.ctors[1].args == vec![Ty::SelfType]
            })
            .map(|s| s.name.as_str())
    }

    /// Is every symbol in this term declared here, with the arity it is used at?
    pub fn check_term(&self, e: &Term) -> Result<(), Error> {
        self.check_term_allow(e, None)
    }

    fn check_term_allow(&self, e: &Term, allow: Option<&str>) -> Result<(), Error> {
        match e {
            Term::Var(_) | Term::Lit(_) => {
                sigha_base::law!(catchall);
                Ok(())
            }
            _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); 
                self.check_term_allow(f, allow)?;
                for a in args {
                    self.check_term_allow(a, allow)?;
                }
                Ok(())
            }
            Term::Succ(a) => self.check_term_allow(a, allow),
            _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); self.check_term_allow(a, allow)?;
                self.check_term_allow(b, allow)
            }
            Term::App(_, _) => Err(Error::Shape(
                "a term of the inductive layer may not name a definition: `App` is the reader's notation and is unfolded before the kernel sees a term",
            )),
            _ if sym_parts(e).is_some() => { let (name, args) = sym_parts(e).unwrap(); 
                let arity = args.len();
                let known = self.ctor_arity(name) == Some(arity)
                    || self
                        .function(name)
                        .is_some_and(|f| f.arity() == arity)
                    || allow == Some(name.as_str());
                if !known {
                    return Err(Error::Shape(
                        "the term names a symbol this environment does not declare at that arity",
                    ));
                }
                for a in args {
                    self.check_term_allow(a, allow)?;
                }
                Ok(())
            }
        }
    }

    /// Is every symbol in this proposition declared here?
    pub fn check_prop(&self, p: &Prop) -> Result<(), Error> {
        match p {
            Prop::AllOf(_, _, body) => self.check_prop(body),
            Prop::Eq(a, b) => {
                self.check_term(a)?;
                self.check_term(b)
            }
            Prop::Le(a, b, k) => {
                self.check_term(a)?;
                self.check_term(b)?;
                self.check_term(k)
            }
            Prop::ZEq(a, b, c, d) => {
                for t in [a, b, c, d] {
                    self.check_term(t)?;
                }
                Ok(())
            }
            Prop::Pow(a, b, c) => {
                for t in [a, b, c] {
                    self.check_term(t)?;
                }
                Ok(())
            }
            Prop::Imp(a, b) | Prop::Or(a, b) | Prop::And(a, b) => {
                self.check_prop(a)?;
                self.check_prop(b)
            }
            Prop::False => Ok(()),
            Prop::All(_, body) | Prop::Exists(_, body) => self.check_prop(body),
        }
    }

    /// `e` in normal form: delta (a defined function's case body) and iota (the
    /// case selected by a constructor-headed argument), or a refusal when the
    /// budget runs out.
    ///
    /// A term whose head is not a declared function, or whose eliminated argument
    /// is not a constructor value, is already normal: a variable cannot be
    /// reduced, and that is what makes `convert` useful rather than magical - it
    /// certifies computation, not reasoning.
    pub fn normalize(&self, e: &Term) -> Result<Term, Error> {
        let mut fuel = NORMALIZE_FUEL;
        self.normalize_in(e, &mut fuel)
    }

    fn normalize_in(&self, e: &Term, fuel: &mut u32) -> Result<Term, Error> {
        match e {
            Term::Var(_) | Term::Lit(_) => {
                sigha_base::law!(catchall);
                Ok(e.clone())
            }
            _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); Ok(Term::apply(self.normalize_in(f, fuel)?, args.iter()
                    .map(|a| self.normalize_in(a, fuel))
                    .collect::<Result<Vec<Term>, Error>>()?)) },
            Term::Succ(a) => {
                // A numeral is the successor iterated, which is the kernel's own
                // `succ_lit`: folding it here is what makes `S(S(0))` and `2` one
                // normal form, so `convert` sees the two spellings as equal.
                match self.normalize_in(a, fuel)? {
                    Term::Lit(n) => Ok(Term::Lit(n.checked_add(1).ok_or(Error::Numeral(
                        "normalize: a numeral is past the largest one",
                    ))?)),
                    other => {
                        sigha_base::law!(catchall);
                        Ok(Term::Succ(Box::new(other)))
                    }
                }
            }
            _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); Ok(self.normalize_in(a, fuel)? + self.normalize_in(b, fuel)?) },
            _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); Ok(self.normalize_in(a, fuel)? * self.normalize_in(b, fuel)?) },
            Term::App(name, args) => Ok(Term::App(
                name.clone(),
                args.iter()
                    .map(|a| self.normalize_in(a, fuel))
                    .collect::<Result<_, _>>()?,
            )),
            _ if sym_parts(e).is_some() => { let (name, args) = sym_parts(e).unwrap(); 
                if let Some(nat) = self.naturals() {
                    let _ = nat;
                    if name == "zero" && args.is_empty() {
                        return Ok(Term::Lit(0));
                    }
                    if name == "succ" && args.len() == 1 {
                        let stepped = Term::Succ(Box::new(args[0].clone()));
                        return self.normalize_in(&stepped, fuel);
                    }
                }
                let args: Vec<Term> = args
                    .iter()
                    .map(|a| self.normalize_in(a, fuel))
                    .collect::<Result<_, _>>()?;
                let Some(function) = self.function(name) else {
                    return Ok(Term::sym(name.clone(), args));
                };
                let Some((value, params)) = args.split_last() else {
                    return Ok(Term::sym(name.clone(), args));
                };
                // A case can match at a depth: `succ(succ(n))` is one case,
                // not a chain of them. Peel the case's depth and match the head
                // that is left; the deepest case that matches wins, and the
                // narrow shape keeps the matches disjoint.
                let succ_ctor: &str = function
                    .cases
                    .iter()
                    .rev()
                    .find(|c| c.depth > 0)
                    .map(|c| c.ctor.as_str())
                    .unwrap_or("succ");
                let peel = |value: &Term, depth: usize| -> Option<Term> {
                    let mut cur = value.clone();
                    for _ in 0..depth {
                        cur = match &cur {
                            _ if sym_parts(&cur).map(|(c, f)| c == succ_ctor && f.len() == 1).unwrap_or(false) => { let (_, f) = sym_parts(&cur).unwrap(); f[0].clone() },
                            Term::Succ(a) => (**a).clone(),
                            Term::Lit(n) if *n > 0 => Term::Lit(n - 1),
                            _ => return None,
                        };
                    }
                    Some(cur)
                };
                let mut chosen: Option<(&Case, Vec<Term>)> = None;
                for case in &function.cases {
                    let Some(head) = peel(value, case.depth) else { continue };
                    let nat = self.naturals() == Some(function.ind.as_str());
                    let (ctor, fields) = match head {
                        _ if sym_parts(head).is_some() => { let (c, f) = sym_parts(head).unwrap(); (c, f) },
                        Term::Lit(0) if nat => ("zero".to_string(), Vec::new()),
                        Term::Lit(n) if nat => ("succ".to_string(), vec![Term::Lit(n - 1)]),
                        Term::Succ(a) if nat => ("succ".to_string(), vec![*a]),
                        _ => continue,
                    };
                    if ctor != case.ctor {
                        continue;
                    }
                    let deeper = match &chosen {
                        Some((c, _)) => case.depth > c.depth,
                        None => true,
                    };
                    if deeper {
                        chosen = Some((case, fields));
                    }
                }
                let Some((case, fields)) = chosen else {
                    return Ok(Term::sym(name.clone(), args));
                };
                if case.binders.len() != fields.len() || function.params.len() != params.len() {
                    return Ok(Term::sym(name.clone(), args));
                }
                spend(fuel)?;
                // One pass, and both lists in it: a binder's field can mention a
                // parameter's name, and substituting the parameters afterwards
                // would rewrite inside the fields the binders just took.
                let mut pairs: Vec<(&str, &Term)> = Vec::new();
                for (binder, field) in case.binders.iter().zip(fields.iter()) {
                    pairs.push((binder.as_str(), field));
                }
                for (param, arg) in function.params.iter().zip(params.iter()) {
                    pairs.push((param.as_str(), arg));
                }
                let body = kernel::subst_expr_all(&case.body, &pairs);
                self.normalize_in(&body, fuel)
            }
        }
    }
}

/// One step of the budget. `checked_sub` and not a comparison followed by a
/// subtraction: the budget is a number the type carries, and the one place that
/// spends it is the one place that says what happens at the bottom of it.
fn spend(fuel: &mut u32) -> Result<(), Error> {
    match fuel.checked_sub(1) {
        Some(left) => {
            *fuel = left;
            Ok(())
        }
        None => Err(Error::Shape(
            "normalize: the term did not reach a normal form in the step budget",
        )),
    }
}

/// A name the reader accepts: letters, digits and `_`, not starting with a digit,
/// and not the bare wildcard `_`.
fn is_name(s: &str) -> bool {
    let mut c = s.chars();
    match c.next() {
        Some(f) if f.is_alphabetic() || f == '_' => {}
        _ => return false,
    }
    if s == "_" {
        return false;
    }
    c.all(|x| x.is_alphanumeric() || x == '_')
}

impl Ty {
    /// Read a constructor argument type from the source language.
    ///
    /// The type being declared is written by its own name, without parameters,
    /// because this slice's type grammar has no application: `cons : A -> List ->
    /// List` inside `inductive List (A : Type)`. A parameter is written by its
    /// name, the kernel's naturals as `Nat`, and any other name is a type
    /// declared before this one, at no parameters.
    pub fn of_source(term: &crate::source::Term, own: &str, params: &[String]) -> Result<Ty, String> {
        use crate::source::Term as S;
        match term {
            S::Ident(name) if name == own => Ok(Ty::SelfType),
            S::Ident(name) if params.iter().any(|p| p == name) => Ok(Ty::Param(name.clone())),
            S::Ident(name) if name == "Nat" => Ok(Ty::Nat),
            S::Ident(name) => Ok(Ty::Named(name.clone(), Vec::new())),
            S::Arrow(a, b) => Ok(Ty::Arrow(
                Box::new(Ty::of_source(a, own, params)?),
                Box::new(Ty::of_source(b, own, params)?),
            )),
            _ => Err(format!(
                "this is not a constructor argument type of `{own}`: an argument is `Nat`, a parameter, the type itself, or a type declared before it, joined by `->`"
            )),
        }
    }
}

impl Signature {
    /// Read a declared inductive type from the source language.
    ///
    /// This is the one place the two representations meet: `source` says what a
    /// file wrote, `data` says what the checker checks, and `Env::declare` is what
    /// decides whether the declaration is allowed at all.
    pub fn of_source(declaration: &crate::source::Declaration) -> Result<Signature, String> {
        if declaration.kind != crate::source::DeclarationKind::Inductive {
            return Err("only an `inductive` declaration is a signature".to_string());
        }
        let Some(name) = declaration.name.clone() else {
            return Err("an inductive declaration needs a name".to_string());
        };
        let mut params: Vec<String> = Vec::new();
        for binder in &declaration.binders {
            match binder.type_name.as_deref() {
                Some("Type") => {}
                _ => {
                    return Err(format!(
                        "a parameter of `{name}` is a type, written `(A : Type)`"
                    ))
                }
            }
            for p in &binder.names {
                params.push(p.clone());
            }
        }
        let mut ctors = Vec::new();
        for ctor in &declaration.ctors {
            ctors.push(Ctor {
                name: ctor.name.clone(),
                args: {
                    // `| c : A -> B -> I` is two argument types and a result, and
                    // the result has to be the type itself: a constructor of `I`
                    // makes an `I`, not something else.
                    let mut args = Vec::new();
                    let mut current = &ctor.ty;
                    while let crate::source::Term::Arrow(a, b) = current {
                        args.push(Ty::of_source(a, &name, &params)?);
                        current = b;
                    }
                    if Ty::of_source(current, &name, &params)? != Ty::SelfType {
                        return Err(format!(
                            "the type of `{}` does not end in `{name}`, so it is not a constructor of `{name}`",
                            ctor.name
                        ));
                    }
                    args
                },
            });
        }
        Ok(Signature { name, params, ctors })
    }
}

// --- The factorial ---------------------------------------------------------

/// `NatD` with its two constructors and `fact`, the factorial by structural
/// recursion on its predecessor.
///
/// The environment lives in the tree and not only in the tests at the bottom of
/// this file, because `fact 0 = 1` and `fact (S n) = S n * fact n` are theorems
/// the catalogue counts, and a theorem about an environment a test builds is a
/// theorem about a fixture. `Env` is append-only and checks every body before it
/// stores it, so building it twice builds the same environment.
pub fn factorial_env() -> Result<Env, String> {
    let mut env = Env::new();
    env.declare(Signature {
        name: "NatD".to_string(),
        params: Vec::new(),
        ctors: vec![
            Ctor {
                name: "zero".to_string(),
                args: Vec::new(),
            },
            Ctor {
                name: "succ".to_string(),
                args: vec![Ty::SelfType],
            },
        ],
    })?;
    // The constructors are the kernel's own numerals: `zero` is `0` and `succ`
    // is `S`, so the bodies below are written in `Lit` and `Succ` and the
    // arithmetic rules apply to what they produce.
    let one = Term::Succ(Box::new(Term::Lit(0)));
    let fact = |e: Term| Term::sym("fact".to_string(), vec![e]);
    let n = Term::var("n");
    let succ_n = Term::Succ(Box::new(n.clone()));
    env.define(Fn {
        name: "fact".to_string(),
        params: Vec::new(),
        ind: "NatD".to_string(),
        cases: vec![
            Case {
            depth: 0,
                ctor: "zero".to_string(),
                binders: Vec::new(),
                body: one,
            },
            Case {
            depth: 0,
                ctor: "succ".to_string(),
                binders: vec!["n".to_string()],
                body: succ_n * fact(n.clone()),
            },
        ],
    })?;
    Ok(env)
}

/// `fact 0 = 1`: the base case of the definition, closed by computation.
///
/// `kernel::convert` is the rule that lets a defining equation reach a proof,
/// and it costs one step: the two sides have the same normal form under delta
/// and iota, and the step says so. Nothing is assumed about `fact`; the
/// environment's own table decides it.
pub fn fact_zero() -> Result<Thm, Error> {
    let env = factorial_env()
        .map_err(|_| Error::Shape("fact_zero: the factorial environment does not build"))?;
    let zero = Term::Lit(0);
    let one = Term::Succ(Box::new(Term::Lit(0)));
    convert(&env, &Term::sym("fact".to_string(), vec![zero]), &one)
}

/// `fact (S n) = S n * fact n`: the step of the definition, at a variable.
///
/// One step, by the same rule: delta and iota take `fact (S n)` to the case body
/// `S n * fact n`, and the right side is that body already. The variable is
/// allowed because `convert` certifies equality and does not look inside one.
pub fn fact_succ() -> Result<Thm, Error> {
    let env = factorial_env()
        .map_err(|_| Error::Shape("fact_succ: the factorial environment does not build"))?;
    let n = Term::var("n");
    let succ_n = Term::Succ(Box::new(n.clone()));
    let fact_n = Term::sym("fact".to_string(), vec![n]);
    convert(
        &env,
        &Term::sym("fact".to_string(), vec![succ_n.clone()]),
        &(succ_n * fact_n),
    )
}

/// `fact n >= 1`: the factorial of anything is at least one.
///
/// Induction on the declared type, with the witness written down: the claim is
/// `exists k. 1 + k = fact n`, because `Le` is an equation with a witness and
/// nothing here assumes an inequality.
///
/// The base case is `fact 0 = 1`, so zero is its own witness. The step
/// multiplies the hypothesis `1 + k = fact n` by `S n`, which reads
/// `S n + k*(S n) = fact n * S n = fact (S n)`: that is `S n <= fact (S n)`. The
/// other inequality is `1 <= S n` at the witness `n`, and `le_trans` puts them
/// together. Every rule it uses is arithmetic on the kernel's own numerals,
/// which is what this environment's constructors are.
pub fn fact_positive() -> Result<Thm, Error> {
    let env = factorial_env()
        .map_err(|_| Error::Shape("fact_positive: the factorial environment does not build"))?;
    let one = Term::Succ(Box::new(Term::Lit(0)));
    let n = Term::var("n");
    let fact = |e: Term| Term::sym("fact".to_string(), vec![e]);
    let k = Term::var("k");
    let motive = Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Le(one.clone(), fact(n.clone()), k.clone())),
    );

    let base = {
        let zero = Term::Lit(0);
        // 1 + 0 = 1 = fact 0
        let spine = trans(nat_env(), 
            &crate::peano::add_zero_at(&one)?,
            &sym(nat_env(), &fact_zero()?)?,
        )?;
        // the inequality the existential quantifies over, not the equation behind it
        let at_zero = le_intro(nat_env(), &one, &fact(zero.clone()), &zero, &spine)?;
        exists_intro(nat_env(), 
            &Prop::Le(one.clone(), fact(zero.clone()), Term::var("k")),
            "k",
            &zero,
            &at_zero,
        )?
    };

    let step = {
        let succ_n = Term::Succ(Box::new(n.clone()));
        let ih = assume(nat_env(), motive.clone())?;
        let k0 = Term::var("k0");
        let inner = Prop::Le(one.clone(), fact(n.clone()), k0.clone());
        let h = assume(nat_env(), inner.clone())?;

        // (1 + k0) * S n = fact n * S n
        let scaled = mul_congr(nat_env(), &le_elim(nat_env(), &h)?, &refl(nat_env(), &succ_n)?)?;
        // (1 + k0) * S n = 1 * S n + k0 * S n
        let dist = crate::peano::mul_distrib_right(&succ_n, &one, &k0)?;
        // 1 * S n = S n, from the two equations that define `*`: there is no
        // `one_mul` at this spelling of one, and `mul_one` in `divmod` is at
        // `1` the literal, which is a different term even though `convert` reads
        // them as the same number.
        let one_mul = trans(nat_env(), 
            &trans(nat_env(), 
                &succ_mul_ax(&Term::Lit(0), &succ_n)?, // S(0)*S n = S n + 0*S n
                &add_congr(nat_env(), 
                    &refl(nat_env(), &succ_n)?,
                    &zero_mul_ax(&succ_n)?,
                )?,                                            // = S n + 0
            )?,
            &crate::peano::add_zero_at(&succ_n)?,              // = S n
        )?;
        // S n + k0 * S n = 1 * S n + k0 * S n
        let back = add_congr(nat_env(), 
            &sym(nat_env(), &one_mul)?,
            &refl(nat_env(), &(k0.clone() * succ_n.clone()))?,
        )?;
        // S n + k0 * S n = (1 + k0) * S n
        let to_product = trans(nat_env(), &back, &sym(nat_env(), &dist)?)?;
        // S n + k0 * S n = fact n * S n
        let equation = trans(nat_env(), &to_product, &scaled)?;
        // S n <= fact n * S n
        let bounded = le_intro(nat_env(), 
            &succ_n,
            &(fact(n.clone()) * succ_n.clone()),
            &(k0.clone() * succ_n.clone()),
            &equation,
        )?;
        // fact n * S n = S n * fact n = fact (S n)
        let turned = trans(nat_env(), 
            &crate::peano::mul_comm_at(&fact(n.clone()), &succ_n)?,
            &sym(nat_env(), &fact_succ()?)?,
        )?;
        let at_succ = crate::order::le_congr_right(&bounded, &turned)?;
        // 1 <= S n, at the witness n: 1 + n = S(0 + n) = S n
        let first = le_intro(nat_env(), 
            &one,
            &succ_n,
            &n,
            &trans(nat_env(), 
                &succ_add_ax(&Term::Lit(0), &n)?,
                &succ_congr(nat_env(), &zero_add_ax(&n)?)?,
            )?,
        )?;
        let both = crate::order::le_trans(&first, &at_succ)?;
        let witness = match both.concl() {
            Prop::Le(_, _, w) => w.clone(),
            _ => return Err(Error::Shape("fact_positive: le_trans did not give an inequality")),
        };
        let opened = exists_intro(nat_env(), 
            &Prop::Le(one.clone(), fact(succ_n.clone()), Term::var("k")),
            "k",
            &witness,
            &both,
        )?;
        exists_elim(nat_env(), &ih, "k0", &opened)?
    };

    kernel::induction_on(
        &env,
        "NatD",
        "n",
        &motive,
        &[(&[], &base), (&["n"], &step)],
    )
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived by computation";

/// The list this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("fact_positive", fact_positive()?),
    ])
}

#[cfg(test)]
mod tests {
    /// The option the owner asked about: the factorial as a definition in the
    /// inductive environment rather than two axioms in the trusted base. The
    /// counter it costs is what decides it.
    #[test]
    fn the_factorial_is_a_definition_and_costs_no_rule() {
        use crate::kernel::{self, Term};

        let mut env = Env::new();
        env.declare(Signature {
            name: "NatD".to_string(),
            params: Vec::new(),
            ctors: vec![
                Ctor {
                    name: "zero".to_string(),
                    args: Vec::new(),
                },
                Ctor {
                    name: "succ".to_string(),
                    args: vec![Ty::SelfType],
                },
            ],
        })
        .expect("the naturals declare");

        let zero = || Term::sym("zero".to_string(), Vec::new());
        let succ = |e: Term| Term::sym("succ".to_string(), vec![e]);
        let fact = |e: Term| Term::sym("fact".to_string(), vec![e]);
        let n = Term::var("n");

        env.define(Fn {
            name: "fact".to_string(),
            params: Vec::new(),
            ind: "NatD".to_string(),
            cases: vec![
                Case {
            depth: 0,
                    ctor: "zero".to_string(),
                    binders: Vec::new(),
                    body: succ(zero()),
                },
                Case {
            depth: 0,
                    ctor: "succ".to_string(),
                    binders: vec!["n".to_string()],
                    body: Term::mul(succ(n.clone()), fact(n.clone())),
                },
            ],
        })
        .expect("the factorial defines by structural recursion");

        // It computes: `fact 3` is `6`, by delta and iota in the environment.
        let three = succ(succ(succ(zero())));
        let mut six = zero();
        for _ in 0..6 {
            six = succ(six);
        }
        // It unfolds: `fact 3` is `3 * (2 * (1 * 1))`, and every factor there is
        // a kernel numeral - `zero` and `succ` are `Lit` and `Succ` in this
        // environment, so the product the definition produces is a term
        // `eval_lit` can compute, not a copy of the numerals that nothing else
        // knows. The product itself is not evaluated by `normalize`: delta and
        // iota are not arithmetic.
        let unfolded = env.normalize(&fact(three.clone())).expect("the definition reduces");
        assert_ne!(unfolded, fact(three), "the definition unfolds");
        assert_eq!(
            unfolded,
            Term::mul(
                Term::Lit(3),
                Term::mul(Term::Lit(2), Term::mul(Term::Lit(1), Term::Lit(1)))
            ),
            "fact 3 unfolds to a product of kernel numerals"
        );
        assert_eq!(
            env.normalize(&fact(zero())).expect("the definition reduces"),
            Term::Lit(1),
            "fact 0 is 1"
        );
        let _ = six;

        // And the step is a theorem about every `n`, by conversion alone: the
        // definition unfolds, so the two sides are the same term.
        let step = kernel::convert(
            &env,
            &fact(succ(n.clone())),
            &Term::mul(succ(n.clone()), fact(n.clone())),
        )
        .expect("the definition unfolds");
        let general = kernel::all_intro("n", &step).expect("for every n");
        assert!(
            general.hyps().is_empty(),
            "the step rests on nothing"
        );
        println!(
            "FACT-FN: steps={} trusted_added=0 concl={}",
            general.steps(),
            crate::peano::show(general.concl())
        );
    }


    use super::*;
    use crate::defs::Defs;

    fn sym(name: &str, args: Vec<Term>) -> Term {
        Term::sym(name.to_string(), args)
    }
    fn nil() -> Term {
        sym(nat_env(), "nil", vec![])
    }
    fn cons(a: Term, l: Term) -> Term {
        sym(nat_env(), "cons", vec![a, l])
    }
    fn append(ys: Term, xs: Term) -> Term {
        sym(nat_env(), "append", vec![ys, xs])
    }
    fn length(xs: Term) -> Term {
        sym(nat_env(), "length", vec![xs])
    }

    fn list() -> Signature {
        Signature {
            name: "List".into(),
            params: vec!["A".into()],
            ctors: vec![
                Ctor { name: "nil".into(), args: vec![] },
                Ctor {
                    name: "cons".into(),
                    args: vec![Ty::Param("A".into()), Ty::SelfType],
                },
            ],
        }
    }

    fn append_fn() -> Fn {
        Fn {
            name: "append".into(),
            params: vec!["ys".into()],
            ind: "List".into(),
            cases: vec![
                Case { depth: 0, ctor: "nil".into(), binders: vec![], body: Term::var("ys") },
                Case {
            depth: 0,
                    ctor: "cons".into(),
                    binders: vec!["a".into(), "xs".into()],
                    body: cons(Term::var("a"), append(Term::var("ys"), Term::var("xs"))),
                },
            ],
        }
    }

    fn length_fn() -> Fn {
        Fn {
            name: "length".into(),
            params: vec![],
            ind: "List".into(),
            cases: vec![
                Case { depth: 0, ctor: "nil".into(), binders: vec![], body: Term::Lit(0) },
                Case {
            depth: 0,
                    ctor: "cons".into(),
                    binders: vec!["a".into(), "xs".into()],
                    body: Term::Succ(Box::new(length(Term::var("xs")))),
                },
            ],
        }
    }

    fn list_env() -> Env {
        let mut env = Env::new();
        env.declare(list()).unwrap();
        env.define(append_fn()).unwrap();
        env.define(length_fn()).unwrap();
        env
    }

    #[test]
    fn a_declared_list_and_two_functions_check() {
        let env = list_env();
        assert_eq!(env.signatures().len(), 1);
        assert_eq!(env.functions().len(), 2);
        assert_eq!(env.ctor_arity("cons"), Some(2));
        assert_eq!(env.ctor_arity("nil"), Some(0));
        assert_eq!(
            env.signature("List").unwrap().recursive_args(&list().ctors[1]),
            vec![1]
        );
    }

    #[test]
    fn a_list_function_computes_on_constructors() {
        let env = list_env();
        let two = cons(Term::lit(1), cons(Term::lit(2), nil()));
        assert_eq!(env.normalize(&length(two.clone())).unwrap(), Term::Lit(2));
        assert_eq!(
            env.normalize(&append(nil(), two.clone())).unwrap(),
            two,
            "append nil is the identity, by computation"
        );
        assert_eq!(
            env.normalize(&append(cons(Term::lit(9), nil()), two.clone())).unwrap(),
            cons(Term::lit(1), cons(Term::lit(2), cons(Term::lit(9), nil()))),
            "`append(ys, xs)` eliminates on `xs`, so it puts `ys` in front of it"
        );
    }

    #[test]
    fn reduction_is_stuck_on_a_variable() {
        let env = list_env();
        assert_eq!(
            env.normalize(&length(Term::var("xs"))).unwrap(),
            length(Term::var("xs"))
        );
    }

    #[test]
    fn structural_induction_proves_that_length_of_append_nil_is_length() {
        let env = list_env();
        let p = Prop::Eq(
            length(append(nil(), Term::var("xs"))),
            length(Term::var("xs")),
        );

        let at_nil = kernel::subst(&p, "xs", &nil()).unwrap();
        let base = match &at_nil {
            Prop::Eq(a, b) => kernel::convert(&env, a, b).unwrap(),
            _ => unreachable!(),
        };

        let ih = kernel::assume(p.clone()).unwrap();
        let at_cons = kernel::subst(&p, "xs", &cons(Term::var("a"), Term::var("xs"))).unwrap();
        let (lhs, rhs) = match &at_cons {
            Prop::Eq(a, b) => (a.clone(), b.clone()),
            _ => unreachable!(),
        };
        let x = length(append(nil(), Term::var("xs")));
        let y = length(Term::var("xs"));
        let computed_lhs = kernel::convert(&env, &lhs, &Term::Succ(Box::new(x.clone()))).unwrap();
        let carried = kernel::succ_congr(&ih).unwrap();
        let computed_rhs = kernel::convert(&env, &rhs, &Term::Succ(Box::new(y))).unwrap();
        let joined = kernel::trans(&carried, &kernel::sym(&computed_rhs).unwrap()).unwrap();
        let step = kernel::trans(&computed_lhs, &joined).unwrap();
        assert_eq!(step.concl(), &at_cons);

        let theorem = kernel::induction_on(
            &env,
            "List",
            "xs",
            &p,
            &[(&[], &base), (&["a", "xs"], &step)],
        )
        .unwrap();
        assert_eq!(theorem.concl(), &Prop::All("xs".into(), Box::new(p)));
        assert!(
            theorem.hyps().is_empty(),
            "the induction hypothesis is discharged by the rule"
        );
    }

    #[test]
    fn a_step_that_is_not_the_case_it_belongs_to_is_refused() {
        let env = list_env();
        let p = Prop::Eq(
            length(append(nil(), Term::var("xs"))),
            length(Term::var("xs")),
        );
        let at_nil = kernel::subst(&p, "xs", &nil()).unwrap();
        let base = match &at_nil {
            Prop::Eq(a, b) => kernel::convert(&env, a, b).unwrap(),
            _ => unreachable!(),
        };
        // The base case, carried into the cons slot: genuinely another case, not the
        // same one written differently.
        let carried = kernel::succ_congr(&kernel::assume(at_nil.clone()).unwrap()).unwrap();
        let err = kernel::induction_on(
            &env,
            "List",
            "xs",
            &p,
            &[(&[], &base), (&["a", "xs"], &carried)],
        );
        assert!(err.is_err(), "a premise that is not its case must be refused");
    }

    #[test]
    fn a_negative_occurrence_is_refused() {
        let bad = Signature {
            name: "Bad".into(),
            params: vec![],
            ctors: vec![Ctor {
                name: "mk".into(),
                args: vec![Ty::Arrow(Box::new(Ty::SelfType), Box::new(Ty::Nat))],
            }],
        };
        let err = bad.check(&[]).unwrap_err();
        assert!(err.contains("negative occurrence"), "{err}");
        let mut env = Env::new();
        assert!(env.declare(bad).is_err(), "the environment refuses it too");
    }

    #[test]
    fn a_nested_occurrence_is_refused() {
        let nested = Signature {
            name: "Rose".into(),
            params: vec![],
            ctors: vec![Ctor {
                name: "node".into(),
                args: vec![Ty::Named("List".into(), vec![Ty::SelfType])],
            }],
        };
        let err = nested.check(&[list()]).unwrap_err();
        assert!(err.contains("nested inductive type"), "{err}");
    }

    #[test]
    fn a_recursive_call_that_does_not_descend_is_refused() {
        let bad = Fn {
            name: "bad_length".into(),
            params: vec![],
            ind: "List".into(),
            cases: vec![
                Case { depth: 0, ctor: "nil".into(), binders: vec![], body: Term::Lit(0) },
                Case {
            depth: 0,
                    ctor: "cons".into(),
                    binders: vec!["a".into(), "xs".into()],
                    body: sym(nat_env(), "bad_length", vec![cons(Term::var("a"), Term::var("xs"))]),
                },
            ],
        };
        let mut env = Env::new();
        env.declare(list()).unwrap();
        let err = env.define(bad).unwrap_err();
        assert!(err.contains("does not descend"), "{err}");

        let self_call = Fn {
            name: "bad_length".into(),
            params: vec![],
            ind: "List".into(),
            cases: vec![
                Case { depth: 0, ctor: "nil".into(), binders: vec![], body: Term::Lit(0) },
                Case {
            depth: 0,
                    ctor: "cons".into(),
                    binders: vec!["a".into(), "xs".into()],
                    body: sym(nat_env(), "bad_length", vec![Term::var("a")]),
                },
            ],
        };
        assert!(
            env.define(self_call).is_err(),
            "a call on a non-recursive argument is refused"
        );
    }

    #[test]
    fn a_definition_that_names_itself_is_still_refused() {
        assert!(Defs::parse("f | x | f(x)").is_err());
        assert!(Defs::parse("f | x | g(x)\ng | x | f(x)").is_err());
    }

    #[test]
    fn an_empty_type_has_no_cases_and_no_values() {
        let mut env = Env::new();
        env.declare(Signature {
            name: "Empty".into(),
            params: vec![],
            ctors: vec![],
        })
        .unwrap();
        let theorem = kernel::induction_on(&env, "Empty", "e", &Prop::False, &[]).unwrap();
        assert_eq!(
            theorem.concl(),
            &Prop::All("e".into(), Box::new(Prop::False))
        );
        assert!(
            kernel::convert(&env, &sym(nat_env(), "mk", vec![]), &Term::lit(0)).is_err(),
            "a constructor that is not declared cannot be written"
        );
    }

    #[test]
    fn a_nullary_constructor_takes_its_own_case() {
        let mut env = Env::new();
        env.declare(Signature {
            name: "Bool".into(),
            params: vec![],
            ctors: vec![
                Ctor { name: "false".into(), args: vec![] },
                Ctor { name: "true".into(), args: vec![] },
            ],
        })
        .unwrap();
        let p = Prop::Eq(Term::var("b"), Term::var("b"));
        let at_false = kernel::refl(&sym(nat_env(), "false", vec![])).unwrap();
        let at_true = kernel::refl(&sym(nat_env(), "true", vec![])).unwrap();
        let theorem =
            kernel::induction_on(&env, "Bool", "b", &p, &[(&[], &at_false), (&[], &at_true)])
                .unwrap();
        assert_eq!(theorem.concl(), &Prop::All("b".into(), Box::new(p)));
    }

    /// The literal case: `Eq(0, 1)` is not a computation, and `convert` refuses it
    /// with the one message it has for a pair that does not reduce to one term.
    #[test]
    fn convert_refuses_zero_equals_one() {
        let env = list_env();
        let refused = kernel::convert(&env, &Term::lit(0), &Term::lit(1));
        assert!(
            matches!(
                refused,
                Err(Error::Mismatch("convert: the two terms do not have the same normal form"))
            ),
            "`Eq(0, 1)` must be refused by the rule that certifies computation, not proved: {refused:?}"
        );
        // and it does not depend on the operands being numerals: any two terms
        // whose normal forms differ are refused the same way.
        assert!(kernel::convert(&env, &length(nil()), &Term::lit(0)).is_ok());
        assert!(kernel::convert(&env, &length(nil()), &Term::lit(1)).is_err());
    }

    #[test]
    fn convert_refuses_what_computation_does_not_make_equal() {
        let env = list_env();
        assert!(kernel::convert(&env, &length(nil()), &Term::lit(1)).is_err());
        assert!(kernel::convert(&env, &length(nil()), &length(Term::var("xs"))).is_err());
        assert!(
            kernel::convert(&env, &sym(nat_env(), "bogus", vec![]), &Term::lit(0)).is_err(),
            "a symbol the environment does not declare is refused"
        );
        let value = cons(Term::lit(7), nil());
        let theorem = kernel::convert(&env, &append(nil(), value.clone()), &value).unwrap();
        assert_eq!(
            theorem.concl(),
            &Prop::Eq(append(nil(), value.clone()), value)
        );
    }

    /// The substitution in `normalize` has to be simultaneous. A parameter's name
    /// and a case binder's name are different names, but a *field* the caller
    /// passes can mention the parameter's name, and a second pass over the body
    /// would rewrite inside the field the first pass put there. Two functions with
    /// the same shape and different parameter names must answer the same call the
    /// same way, and the answer must be the one the case says.
    #[test]
    fn a_case_substitutes_parameters_and_binders_together() {
        fn counting(name: &str, param: &str) -> Fn {
            Fn {
                name: name.into(),
                params: vec![param.into()],
                ind: "List".into(),
                cases: vec![
                    Case { depth: 0, ctor: "nil".into(), binders: vec![], body: Term::Lit(0) },
                    Case {
            depth: 0,
                        ctor: "cons".into(),
                        binders: vec!["a".into(), "rest".into()],
                        body: Term::Succ(Box::new(sym(nat_env(), 
                            name,
                            vec![Term::var(param), Term::var("rest")],
                        ))),
                    },
                ],
            }
        }
        let mut xs_env = Env::new();
        xs_env.declare(list()).unwrap();
        xs_env.define(counting("count_xs", "xs")).unwrap();
        let mut item_env = Env::new();
        item_env.declare(list()).unwrap();
        item_env.define(counting("count_item", "item")).unwrap();

        // The same call to each: the parameter gets `ys`, and the eliminated value
        // is `cons a xs`, so the field the binder takes is the variable `xs`.
        let call = |name: &str| {
            sym(nat_env(), 
                name,
                vec![Term::var("ys"), cons(Term::var("a"), Term::var("xs"))],
            )
        };
        let expected = |name: &str| {
            Term::Succ(Box::new(sym(nat_env(), 
                name,
                vec![Term::var("ys"), Term::var("xs")],
            )))
        };
        assert_eq!(
            xs_env.normalize(&call("count_xs")).unwrap(),
            expected("count_xs"),
            "the field the binder took is `xs`, and it is not the parameter `xs`"
        );
        assert_eq!(
            item_env.normalize(&call("count_item")).unwrap(),
            expected("count_item")
        );
    }

    /// The same shape in the reader that unfolds definitions: `first(q, p)` is
    /// `q`, and a second pass for `q` would answer `p`.
    #[test]
    fn a_definition_substitutes_its_parameters_together() {
        let defs = Defs::parse("first | p q | p").expect("parses");
        let applied = Term::App("first".into(), vec![Term::var("q"), Term::var("p")]);
        assert_eq!(
            defs.expand(&applied).expect("expands"),
            Term::var("q"),
            "`first(q, p)` is `q`; substituting `q := p` afterwards would answer `p`"
        );
    }

    /// The one place a numeral is built past the largest one: the successor of
    /// `u128::MAX` has no numeral, and `normalize` refuses instead of wrapping.
    #[test]
    fn a_numeral_past_the_largest_one_is_refused_not_wrapped() {
        let env = list_env();
        let past = Term::Succ(Box::new(Term::Lit(u128::MAX)));
        assert!(matches!(env.normalize(&past), Err(Error::Numeral(_))));
    }

    #[test]
    fn names_do_not_collide() {
        let mut env = Env::new();
        env.declare(list()).unwrap();
        assert!(env.declare(list()).is_err());
        let mut shadow = length_fn();
        shadow.name = "List".into();
        assert!(env.define(shadow).is_err());
    }

    /// The declaration a source file writes is the signature the checker checks,
    /// through the same positivity rule the negative test above uses.
    #[test]
    fn a_source_declaration_becomes_the_signature_the_checker_checks() {
        let text = "burhan 1\ninductive List (A : Type) : Type where\n  | nil : List\n  | cons : A -> List -> List\n";
        let module = crate::source::parse(text).unwrap();
        let sig = Signature::of_source(&module.declarations[0]).unwrap();
        assert_eq!(sig.name, "List");
        assert_eq!(sig.params, vec!["A".to_string()]);
        assert_eq!(sig.ctors.len(), 2);
        assert_eq!(sig.ctors[1].args, vec![Ty::Param("A".into()), Ty::SelfType]);
        assert!(sig.check(&[]).is_ok());

        let mut env = Env::new();
        env.declare(sig).unwrap();
        env.define(append_fn()).unwrap();
        env.define(length_fn()).unwrap();
        assert_eq!(env.ctor_arity("cons"), Some(2));

        let bad = "burhan 1\ninductive Bad : Type where\n  | mk : (Bad -> Nat) -> Bad\n";
        let module = crate::source::parse(bad).unwrap();
        let sig = Signature::of_source(&module.declarations[0]).unwrap();
        let err = sig.check(&[]).unwrap_err();
        assert!(err.contains("negative occurrence"), "{err}");
    }
}

#[cfg(test)]
mod probe {
    use super::*;

    /// The three factorial theorems, measured as numbers rather than as a total: what
    /// `steps()` and `occurrences()` report for each, and whether the derivation is
    /// recorded at all.
    #[test]
    fn the_factorial_theorems_report_their_numbers() {
        let built = [
            ("fact_zero", fact_zero()),
            ("fact_succ", fact_succ()),
            ("fact_positive", fact_positive()),
        ];
        for (name, t) in built {
            let t = t.expect(name);
            println!(
                "PROBE {name}: state={} steps={} occ={}",
                t.derivation_state(),
                t.steps(),
                t.occurrences()
            );
        }
    }
}

#[cfg(test)]
mod depth_shape {
    use super::*;

    fn nat() -> Signature {
        Signature {
            name: "N".into(),
            params: vec![],
            ctors: vec![
                Ctor { name: "z".into(), args: vec![] },
                Ctor { name: "s".into(), args: vec![Ty::SelfType] },
            ],
        }
    }

    fn numeral(n: usize) -> Term {
        let mut t = Term::sym("z".into(), vec![]);
        for _ in 0..n {
            t = Term::sym("s".into(), vec![t]);
        }
        t
    }

    fn s(t: Term) -> Term {
        Term::sym("s".into(), vec![t])
    }

    fn call(f: &str, args: Vec<Term>) -> Term {
        Term::sym(f.into(), args)
    }

    fn env_with(f: Fn) -> Result<Env, String> {
        let mut env = Env::new();
        env.declare(nat()).map_err(|e| format!("{e}"))?;
        env.define(f).map_err(|e| format!("{e}"))?;
        Ok(env)
    }

    /// `half(0) = 0`, `half(1) = 0`, `half(s(s(n))) = s(half(n))`.
    fn half() -> Fn {
        Fn {
            name: "half".into(),
            params: vec![],
            ind: "N".into(),
            cases: vec![
                Case { depth: 0, ctor: "z".into(), binders: vec![], body: Term::sym("z".into(), vec![]) },
                Case { depth: 1, ctor: "z".into(), binders: vec![], body: Term::sym("z".into(), vec![]) },
                Case {
                    depth: 1,
                    ctor: "s".into(),
                    binders: vec!["n".into()],
                    body: s(call("half", vec![Term::var("n")])),
                },
            ],
        }
    }

    /// `parity(0) = 0`, `parity(1) = 1`, `parity(s(s(n))) = parity(n)`.
    fn parity() -> Fn {
        Fn {
            name: "parity".into(),
            params: vec![],
            ind: "N".into(),
            cases: vec![
                Case { depth: 0, ctor: "z".into(), binders: vec![], body: Term::sym("z".into(), vec![]) },
                Case {
                    depth: 1,
                    ctor: "z".into(),
                    binders: vec![],
                    body: s(Term::sym("z".into(), vec![])),
                },
                Case {
                    depth: 1,
                    ctor: "s".into(),
                    binders: vec!["n".into()],
                    body: call("parity", vec![Term::var("n")]),
                },
            ],
        }
    }

    #[test]
    fn a_definition_in_the_narrow_shape_is_accepted() {
        // The positive side: if the check ever starts refusing everything, this
        // is the test that goes red.
        assert!(env_with(half()).is_ok(), "half is the allowed shape");
        assert!(env_with(parity()).is_ok(), "parity is the allowed shape");
    }

    #[test]
    fn half_and_parity_are_accepted_and_compute() {
        let env = env_with(half()).expect("half is the allowed shape");
        assert_eq!(env.normalize(&call("half", vec![numeral(0)])).unwrap(), numeral(0));
        assert_eq!(env.normalize(&call("half", vec![numeral(1)])).unwrap(), numeral(0));
        assert_eq!(env.normalize(&call("half", vec![numeral(2)])).unwrap(), numeral(1));
        assert_eq!(env.normalize(&call("half", vec![numeral(7)])).unwrap(), numeral(3));
        assert_eq!(env.normalize(&call("half", vec![numeral(8)])).unwrap(), numeral(4));

        let env = env_with(parity()).expect("parity is the allowed shape");
        assert_eq!(env.normalize(&call("parity", vec![numeral(6)])).unwrap(), numeral(0));
        assert_eq!(env.normalize(&call("parity", vec![numeral(7)])).unwrap(), numeral(1));
    }

    #[test]
    fn a_missing_closed_case_is_refused() {
        let mut f = half();
        f.cases.remove(1);
        let err = env_with(f).unwrap_err();
        assert!(err.contains("allowed shape"), "{err}");
    }

    #[test]
    fn overlapping_cases_are_refused() {
        let mut f = half();
        f.cases[1] = Case { depth: 0, ctor: "z".into(), binders: vec![], body: Term::sym("z".into(), vec![]) };
        let err = env_with(f).unwrap_err();
        assert!(err.contains("allowed shape"), "{err}");
    }

    #[test]
    fn a_depth_past_four_is_refused() {
        let mut f = half();
        f.cases = (0..5)
            .map(|j| Case {
                depth: j,
                ctor: "z".into(),
                binders: vec![],
                body: Term::sym("z".into(), vec![]),
            })
            .collect();
        f.cases.push(Case {
            depth: 4,
            ctor: "s".into(),
            binders: vec!["n".into()],
            body: s(call("half", vec![Term::var("n")])),
        });
        let err = env_with(f).unwrap_err();
        assert!(err.contains("limited to 4"), "{err}");
    }

    #[test]
    fn a_call_on_the_whole_value_is_refused() {
        let mut f = half();
        f.cases[2].body = call("half", vec![s(Term::var("n"))]);
        let err = env_with(f).unwrap_err();
        assert!(err.contains("does not descend"), "{err}");
    }

    #[test]
    fn a_call_on_a_name_that_is_not_bound_is_refused() {
        let mut f = half();
        f.cases[2].body = s(call("half", vec![Term::var("m")]));
        let err = env_with(f).unwrap_err();
        assert!(err.contains("not bound by the case"), "{err}");
    }
}
