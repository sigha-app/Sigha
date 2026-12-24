//! Inductive types: the declarations, the checks, and the reduction.
//!
//! **Why this is not a fourth list in `kernel.rs`.** A declaration is data: a
//! signature says which constructors a type has and what each one takes, and a
//! function says which constructor case is which. Data is checked here. What
//! turns a checked table into a theorem is `kernel::induction_on`, because a
//! theorem is still made only by a rule. This module answers the questions that
//! rule asks and reduces the terms the kernel's `identity` certifies: there is no
//! `convert` rule in this kernel, and the reduction an older version of this
//! comment named after one is `Env::normalize`, below.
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
//! **The recursor.** There is none here, and this sentence used to say there was: a
//! declaration does not generate an elimination principle. `kernel::induction_on` is
//! induction on the **naturals** at one variable - a base at zero and a step from
//! `n` to `S n` - and it is not a recursor for a declared type, whose cases are one
//! per constructor with a hypothesis per recursive argument. What a declaration gives
//! is its constructors and the [`Fn`] table's iota: a case is a body with names
//! rather than a lambda, because `Term` carries no binder for a case to be. A reader
//! who believed the old sentence would think the eliminator existed, and the design
//! for the datatype extension was written by someone who did.

use std::borrow::Cow;

use crate::kernel::{self, Error, Term};
#[cfg(test)]
use crate::kernel::Prop;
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
    /// `Prop`: the layer's sort.
    ///
    /// No constructor may take one. The case for a constructor that took a
    /// proposition would have to quantify over propositions - `forall p, P(mk p)` -
    /// and this language binds variables of the natural sort only, so a type
    /// declared with one could be declared and never eliminated.
    /// [`Signature::check`] refuses it, and the variant stays because the layer's
    /// rules are about propositions and this is the type that says so. The base
    /// kernel has no `Prop` at all - this module's own doc says so.
    Prop,
    /// `Quot(A, r)`: the layer's type former, the classes of `A` under the
    /// relation `r`.
    ///
    /// `r` is a name, not a type: a relation is a proposition the environment
    /// defines, and what a type can carry here is its name. No constructor may take
    /// one: the case for such a constructor would have to state that the motive
    /// respects `r`, and this language cannot write that condition, so the type
    /// would be declared and never eliminated. [`Signature::check`] refuses it.
    Quot(Box<Ty>, String),
}

impl Ty {
    /// Does this type mention the type being declared, anywhere?
    pub fn mentions_self(&self) -> bool {
        match self {
            Ty::SelfType => true,
            Ty::Nat | Ty::Param(_) | Ty::Prop => false,
            Ty::Quot(inner, _) => inner.mentions_self(),
            Ty::Named(_, args) => args.iter().any(Ty::mentions_self),
            Ty::Arrow(a, b) => a.mentions_self() || b.mentions_self(),
        }
    }

    /// This type as one line, for a failure message.
    ///
    /// The line is written into a buffer instead of being assembled from a list of
    /// `String`s: a type is a tree and its text is its own, so the walk reads the names
    /// and writes each one once, at the place it belongs in the line.
    pub fn show(&self) -> String {
        let mut out = String::new();
        self.show_into(&mut out);
        out
    }

    /// This type, written at the end of `out`.
    fn show_into(&self, out: &mut String) {
        match self {
            Ty::Nat => out.push_str("Nat"),
            Ty::Param(p) => out.push_str(p),
            Ty::SelfType => out.push_str("Self"),
            Ty::Named(name, args) => {
                out.push_str(name);
                if !args.is_empty() {
                    out.push_str(" (");
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        arg.show_into(out);
                    }
                    out.push(')');
                }
            }
            Ty::Arrow(a, b) => {
                a.show_into(out);
                out.push_str(" -> ");
                b.show_into(out);
            }
            Ty::Prop => out.push_str("Prop"),
            Ty::Quot(inner, rel) => {
                out.push_str("Quot(");
                inner.show_into(out);
                out.push_str(", ");
                out.push_str(rel);
                out.push(')');
            }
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

/// Whether the kernel already owns this name, and what it is there.
///
/// The arithmetic functions of [`kernel::Env::nat`] and the definitions in
/// [`crate::defs::table`] are names a statement can write and the kernel reads as
/// something. A constructor may not take one: `inductive Foo | add : Foo` would make
/// `add` a constructor in a goal that `identity` still treats as addition, and the two
/// readings would meet in a proof nobody could replay.
fn reserved(ctor: &Ctor) -> Option<&'static str> {
    let name = ctor.name.as_str();
    let nat = kernel::Env::nat();
    if nat.fns.contains_key(name) {
        return Some("an arithmetic function");
    }
    if nat.props.contains_key(name) {
        return Some("a proposition of the kernel");
    }
    let table = crate::defs::table();
    if table.names().contains(&name) {
        return Some("a definition in the table");
    }
    if table.propositions().iter().any(|p| p.name == name) {
        return Some("a proposition in the table");
    }
    None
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
        if self.ctors.is_empty() {
            return Err(format!(
                "`{}` has no constructor: nothing of it can be built, so the eliminator it generates \
                 has no case to prove and concludes any motive at any term offered as a value of the \
                 type. A type with no constructor is refused",
                self.name
            ));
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
            // A constructor is a term the kernel will see, and two of the kernel's own
            // names are not free: `identity` is polynomial in the arithmetic ones, so a
            // constructor called `add` would be a symbol that means addition in one
            // place and a constructor in another. The definition table is the same
            // hazard one level up: `Le` and `Dvd` are propositions a statement can
            // write, and a constructor with that name would be the same word for two
            // things. Refused here, at the declaration, because it is a malformed
            // declaration and not a mistake a use site can report.
            if let Some(owner) = reserved(ctor) {
                return Err(format!(
                    "`{}` is a constructor name the kernel already uses for {owner}",
                    ctor.name
                ));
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
            // A proposition is not a constructor argument, in a field or under an
            // arrow. The case for a constructor that took one would have to
            // quantify over propositions, and this language binds variables of the
            // natural sort only: the type would be declared and never eliminated.
            Ty::Prop => Err(format!(
                "`Prop` is a constructor argument of `{}`: the case for that constructor would \
                 quantify over propositions, and this language cannot write that quantifier, so the \
                 type could be declared and never eliminated",
                self.name
            )),
            // A quotient is not one either. Its case would have to state that the
            // motive respects the relation, and there is no way to write that
            // condition here.
            Ty::Quot(_, _) => Err(format!(
                "`Quot` is a constructor argument of `{}`: the case for that constructor would have \
                 to state that the motive respects the relation, and this language cannot write that \
                 condition, so the type could be declared and never eliminated",
                self.name
            )),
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
        let mut seen: Vec<&str> = Vec::new();
        free_names(body, &mut seen);
        for name in &seen {
            if !self.params.iter().any(|p| p == name) && !binders.iter().any(|b| b == name) {
                return Err(format!(
                    "the body of `{}` mentions `{name}`, which is not a parameter and not bound by the case",
                    self.name
                ));
            }
        }
        let mut calls: Vec<&[Term]> = Vec::new();
        self_calls(body, &self.name, &mut calls);
        for args in calls {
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
                    .position(|b| b.as_str() == name.as_str())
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
fn free_names<'a>(e: &'a Term, out: &mut Vec<&'a str>) {
    match e {
        // A `Name` is a declared constructor, not a variable: it is never free.
        Term::Name(_) => {}
        Term::Var(v) => {
            if !out.contains(&v.as_str()) {
                out.push(v.as_str());
            }
        }
        Term::Lit(_) => {}
        Term::Succ(a) => free_names(a, out),
        Term::Neg(a) => free_names(a, out),
        Term::Sub(a, b) => {
            free_names(a, out);
            free_names(b, out);
        }
        // The binder is bound in its own body: the body's names are free here, and
        // the binder is not one of them.
        Term::Lam(n, a) => {
            let mut inner = Vec::new();
            free_names(a, &mut inner);
            for v in inner {
                if v != n.as_str() && !out.contains(&v) {
                    out.push(v);
                }
            }
        }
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
fn self_calls<'a>(e: &'a Term, name: &str, out: &mut Vec<&'a [Term]>) {
    match e {
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => {}
        Term::Succ(a) => self_calls(a, name, out),
        Term::Neg(a) => self_calls(a, name, out),
        Term::Sub(a, b) => {
            self_calls(a, name, out);
            self_calls(b, name, out);
        }
        Term::Lam(_, a) => self_calls(a, name, out),
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); self_calls(a, name, out);
            self_calls(b, name, out);
        }
        _ if apply_parts(e).is_some() => { let (head, args) = apply_parts(e).unwrap(); 
            self_calls(head, name, out);
            for a in args {
                self_calls(a, name, out);
            }
        }
        Term::App(..) => { let (f, args) = sym_parts(e).unwrap(); 
            if f == name {
                out.push(args);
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
/// symbols that `Env` declares, which is why `kernel::induction_on` and the
/// reducer `Env::normalize` take it: they are what read it.
#[derive(Clone, Debug)]
pub struct Env {
    sigs: Vec<Signature>,
    fns: Vec<Fn>,
    /// Names the surface may use without a body. A predicate here is a proposition
    /// with arguments and no definition; a function here is a term the reducer has
    /// no clause for. Both are atoms, and nothing in this file produces one.
    pub opaque_preds: std::collections::BTreeSet<String>,
    pub opaque_fns: std::collections::BTreeMap<String, usize>,
}

impl Default for Env {
    fn default() -> Env {
        let mut opaque_preds = std::collections::BTreeSet::new();
        opaque_preds.insert(String::from("R"));
        opaque_preds.insert(String::from("P"));
        opaque_preds.insert(String::from("LtR"));
        opaque_preds.insert(String::from("LeR"));
        let mut opaque_fns = std::collections::BTreeMap::new();
        opaque_fns.insert(String::from("neg"), 1);
        opaque_fns.insert(String::from("inv"), 1);
        opaque_fns.insert(String::from("addR"), 2);
        opaque_fns.insert(String::from("mulR"), 2);
        Env { sigs: Vec::new(), fns: Vec::new(), opaque_preds, opaque_fns }
    }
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
        let Some(sig) = self.sigs.iter().find(|s| s.name == f.ind) else {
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
        f.check(sig)?;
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
            Term::Var(_) | Term::Lit(_) | Term::Name(_) => {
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
            Term::Neg(a) => self.check_term_allow(a, allow),
            Term::Sub(a, b) => {
                self.check_term_allow(a, allow)?;
                self.check_term_allow(b, allow)
            }
            // A binder binds a variable, and a variable is always a term here; the
            // body is checked like any other term.
            Term::Lam(_, a) => self.check_term_allow(a, allow),
            _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); self.check_term_allow(a, allow)?;
                self.check_term_allow(b, allow)
            }
            Term::App(..) => { let (name, args) = sym_parts(e).unwrap(); 
                let arity = args.len();
                let known = self.ctor_arity(name) == Some(arity)
                    || self
                        .function(name)
                        .is_some_and(|f| f.arity() == arity)
                    || allow == Some(name);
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
        Ok(self.normalize_in(e, &mut fuel)?.into_owned())
    }

    /// `e` in normal form, borrowed when the walk changed nothing under it.
    ///
    /// A leaf is normal, a binder whose body is normal is normal, and a sum, a
    /// product or an application is normal when neither its head nor an operand
    /// moved. Those are handed back as they were given, so a term that needs no
    /// reduction is walked and not copied; a node that is rebuilt owns its children,
    /// and the one copy the walk keeps is the owned result `normalize` returns.
    fn normalize_in<'a>(&self, e: &'a Term, fuel: &mut u32) -> Result<Cow<'a, Term>, Error> {
        match e {
            // A declared constructor normalises to itself: it has no definition to
            // unfold and no arguments to descend into.
            Term::Name(_) | Term::Var(_) | Term::Lit(_) => {
                sigha_base::law!(catchall);
                Ok(Cow::Borrowed(e))
            }
            // A binder normalises under its own name: the body is a term and the
            // binder is a name, so nothing here looks the name up or captures it.
            Term::Lam(n, a) => Ok(match self.normalize_in(a, fuel)? {
                Cow::Borrowed(_) => Cow::Borrowed(e),
                Cow::Owned(body) => Cow::Owned(Term::Lam(*n, Box::new(body))),
            }),
            // `Sub` reduces by the kernel's three clauses, on both sides already
            // normal: this layer holds no definition of it and must not invent one.
            Term::Sub(a, b) => {
                let a = self.normalize_in(a, fuel)?;
                let b = self.normalize_in(b, fuel)?;
                let mut red = 0usize;
                Ok(Cow::Owned(crate::kernel::sub_normal(&a, &b, &mut red)))
            }
            // An application whose head normalises to a binder is beta: the
            // argument takes the binder's place in the body, and the result is
            // normalised in turn. This is the layer's only reduction, and it is here
            // because a binder is a function and applying a function is
            // substitution. An environment that holds no binder never takes this
            // path: the head normalises to whatever it was.
            _ if apply_parts(e).is_some() => {
                let (f, args) = apply_parts(e).unwrap();
                let head = self.normalize_in(f, fuel)?;
                if let Term::Lam(n, body) = &*head {
                    let mut applied: Option<Term> = None;
                    for a in args {
                        let value = self.normalize_in(a, fuel)?;
                        applied = Some(match applied {
                            Some(t) => crate::kernel::subst_in_term(&t, n.as_str(), &value),
                            None => crate::kernel::subst_in_term(body, n.as_str(), &value),
                        });
                    }
                    let Some(applied) = applied else {
                        // No arguments: nothing is substituted, and the binder's body
                        // is what the application is.
                        return Ok(Cow::Owned(self.normalize_in(body, fuel)?.into_owned()));
                    };
                    return Ok(Cow::Owned(self.normalize_in(&applied, fuel)?.into_owned()));
                }
                // Not beta: the head stays where it was and every argument is
                // normalised. An application whose head and arguments all stayed is
                // already normal.
                let mut parts: Vec<Cow<'a, Term>> = Vec::with_capacity(args.len());
                for a in args {
                    parts.push(self.normalize_in(a, fuel)?);
                }
                if matches!(head, Cow::Borrowed(_))
                    && parts.iter().all(|p| matches!(p, Cow::Borrowed(_)))
                {
                    return Ok(Cow::Borrowed(e));
                }
                Ok(Cow::Owned(Term::apply(
                    head.into_owned(),
                    parts.into_iter().map(Cow::into_owned).collect(),
                )))
            }
            Term::Succ(a) => {
                // A numeral is the successor iterated, which is the kernel's own
                // `succ_lit`: folding it here is what makes `S(S(0))` and `2` one
                // normal form, so `convert` sees the two spellings as equal.
                Ok(match self.normalize_in(a, fuel)? {
                    Cow::Borrowed(inner) => match inner {
                        Term::Lit(n) => Cow::Owned(next_numeral(*n)?),
                        _ => Cow::Borrowed(e),
                    },
                    Cow::Owned(Term::Lit(n)) => Cow::Owned(next_numeral(n)?),
                    Cow::Owned(other) => {
                        Cow::Owned(Term::Succ(Box::new(other)))
                    }
                })
            }
            // The sign is not reduced away: `Lit` stays a non-negative numeral, so
            // `-3` is `Neg(3)` and normalising it normalises what it negates.
            // A sign normalises its own inner term, and a double negation is
            // folded: `-(-a)` is `a`, and two spellings of one term in a normal
            // form is a normal form that says nothing.
            Term::Neg(a) => Ok(match self.normalize_in(a, fuel)? {
                Cow::Borrowed(Term::Neg(inner)) => Cow::Borrowed(&**inner),
                Cow::Borrowed(_) => Cow::Borrowed(e),
                Cow::Owned(Term::Neg(inner)) => Cow::Owned(*inner),
                Cow::Owned(other) => Cow::Owned(Term::Neg(Box::new(other))),
            }),
            // `add` and `mul` are the kernel's calls and not a folding: an operand
            // that moved is the only reason to build the call again.
            _ if add_parts(e).is_some() => {
                let (a, b) = add_parts(e).unwrap();
                let (a, b) = (self.normalize_in(a, fuel)?, self.normalize_in(b, fuel)?);
                Ok(match (&a, &b) {
                    (Cow::Borrowed(_), Cow::Borrowed(_)) => Cow::Borrowed(e),
                    _ => Cow::Owned(a.into_owned() + b.into_owned()),
                })
            }
            _ if mul_parts(e).is_some() => {
                let (a, b) = mul_parts(e).unwrap();
                let (a, b) = (self.normalize_in(a, fuel)?, self.normalize_in(b, fuel)?);
                Ok(match (&a, &b) {
                    (Cow::Borrowed(_), Cow::Borrowed(_)) => Cow::Borrowed(e),
                    _ => Cow::Owned(a.into_owned() * b.into_owned()),
                })
            }
            Term::App(..) => {
                let (name, args) = sym_parts(e).unwrap();
                if let Some(nat) = self.naturals() {
                    let _ = nat;
                    if name == "zero" && args.is_empty() {
                        return Ok(Cow::Owned(Term::Lit(0)));
                    }
                    if name == "succ" && args.len() == 1 {
                        // `succ` written as a call is the kernel's `Succ`: the two
                        // spellings are one term, and the numeral folds here.
                        let stepped = self.normalize_in(&args[0], fuel)?;
                        let folded = match &*stepped {
                            Term::Lit(n) => Some(*n),
                            _ => {
                                sigha_base::law!(catchall);
                                None
                            }
                        };
                        return Ok(match folded {
                            Some(n) => Cow::Owned(next_numeral(n)?),
                            None => Cow::Owned(Term::Succ(Box::new(stepped.into_owned()))),
                        });
                    }
                }
                let mut normalized: Vec<Term> = Vec::with_capacity(args.len());
                for a in args {
                    normalized.push(self.normalize_in(a, fuel)?.into_owned());
                }
                let mut args = normalized;
                let Some(function) = self.function(name) else {
                    return Ok(Cow::Owned(Term::sym(name, args)));
                };
                let Some(value) = args.pop() else {
                    return Ok(Cow::Owned(Term::sym(name, args)));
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
                let mut chosen: Option<(&Case, Vec<Term>)> = None;
                for case in &function.cases {
                    let Some(head) = peel(&value, case.depth, succ_ctor) else {
                        continue;
                    };
                    let nat = self.naturals() == Some(function.ind.as_str());
                    let (ctor, fields): (&str, Vec<Term>) = match &*head {
                        _ if sym_parts(&head).is_some() => {
                            let (c, f) = sym_parts(&head).unwrap();
                            (c, Vec::from(f))
                        }
                        Term::Lit(0) if nat => ("zero", Vec::new()),
                        Term::Lit(n) if nat => ("succ", vec![Term::Lit(n - 1)]),
                        Term::Succ(a) if nat => ("succ", Vec::from(std::slice::from_ref(&**a))),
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
                    args.push(value);
                    return Ok(Cow::Owned(Term::sym(name, args)));
                };
                if case.binders.len() != fields.len() || function.params.len() != args.len() {
                    args.push(value);
                    return Ok(Cow::Owned(Term::sym(name, args)));
                }
                spend(fuel)?;
                // One pass, and both lists in it: a binder's field can mention a
                // parameter's name, and substituting the parameters afterwards
                // would rewrite inside the fields the binders just took.
                let mut bind: std::collections::BTreeMap<String, Term> =
                    std::collections::BTreeMap::new();
                for (binder, field) in case.binders.iter().zip(fields) {
                    bind.insert(String::from(binder.as_str()), field);
                }
                for (param, arg) in function.params.iter().zip(args) {
                    bind.insert(String::from(param.as_str()), arg);
                }
                let body = kernel::subst_term(&case.body, &bind);
                Ok(Cow::Owned(self.normalize_in(&body, fuel)?.into_owned()))
            }
        }
    }
}


/// `e` with `depth` successors peeled off, or `None` when `e` is not that deep.
///
/// A case's depth is how many constructors its pattern names, so the head it matches
/// is the term under that many successors - the kernel's `Succ` or a call of the
/// type's own constructor, which is what `succ_ctor` names. Peeling reads the term it
/// was given, so the head is the term's own until a numeral is peeled, and a numeral
/// that is peeled is a smaller number and not a copy.
fn peel<'a>(value: &'a Term, depth: usize, succ_ctor: &str) -> Option<Cow<'a, Term>> {
    let mut cur = Cow::Borrowed(value);
    for _ in 0..depth {
        cur = match cur {
            Cow::Borrowed(t) => match t {
                _ if sym_parts(t)
                    .map(|(c, f)| c == succ_ctor && f.len() == 1)
                    .unwrap_or(false) =>
                {
                    let (_, f) = sym_parts(t).unwrap();
                    Cow::Borrowed(&f[0])
                }
                Term::Succ(a) => Cow::Borrowed(&**a),
                Term::Lit(n) if *n > 0 => Cow::Owned(Term::Lit(n - 1)),
                _ => return None,
            },
            // A numeral that was peeled once is a numeral and not a successor, so
            // the loop reads at most one owned term and never borrows from it.
            Cow::Owned(t) => match t {
                Term::Lit(n) if n > 0 => Cow::Owned(Term::Lit(n - 1)),
                _ => return None,
            },
        };
    }
    Some(cur)
}

/// `n + 1` as a numeral, or the refusal the reducer gives when the numeral is past
/// the largest one it can hold.
fn next_numeral(n: u128) -> Result<Term, Error> {
    n.checked_add(1)
        .map(Term::Lit)
        .ok_or(Error::Refused(String::from(
            "normalize: a numeral is past the largest one",
        )))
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
            S::Ident(name) if params.iter().any(|p| p == name) => Ok(Ty::Param(String::from(name.as_str()))),
            S::Ident(name) if name == "Nat" => Ok(Ty::Nat),
            S::Ident(name) => Ok(Ty::Named(String::from(name.as_str()), Vec::new())),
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
            return Err(String::from("only an `inductive` declaration is a signature"));
        }
        let Some(name) = declaration.name.as_deref() else {
            return Err(String::from("an inductive declaration needs a name"));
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
                params.push(String::from(p.as_str()));
            }
        }
        let mut ctors = Vec::new();
        for ctor in &declaration.ctors {
            ctors.push(Ctor {
                name: String::from(ctor.name.as_str()),
                args: {
                    // `| c : A -> B -> I` is two argument types and a result, and
                    // the result has to be the type itself: a constructor of `I`
                    // makes an `I`, not something else.
                    let mut args = Vec::new();
                    let mut current = &ctor.ty;
                    while let crate::source::Term::Arrow(a, b) = current {
                        args.push(Ty::of_source(a, name, &params)?);
                        current = b;
                    }
                    if Ty::of_source(current, name, &params)? != Ty::SelfType {
                        return Err(format!(
                            "the type of `{}` does not end in `{name}`, so it is not a constructor of `{name}`",
                            ctor.name
                        ));
                    }
                    args
                },
            });
        }
        Ok(Signature { name: String::from(name), params, ctors })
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
        name: String::from("NatD"),
        params: Vec::new(),
        ctors: vec![
            Ctor {
                name: String::from("zero"),
                args: Vec::new(),
            },
            Ctor {
                name: String::from("succ"),
                args: vec![Ty::SelfType],
            },
        ],
    })?;
    // The constructors are the kernel's own numerals: `zero` is `0` and `succ`
    // is `S`, so the bodies below are written in `Lit` and `Succ` and the
    // arithmetic rules apply to what they produce.
    let one = Term::Succ(Box::new(Term::Lit(0)));
    let fact = |e: Term| Term::sym("fact", vec![e]);
    // The variable is minted where it is used: `n` is a name, and every term that
    // carries it is its own.
    let n = || Term::var("n");
    let succ_n = Term::Succ(Box::new(n()));
    env.define(Fn {
        name: String::from("fact"),
        params: Vec::new(),
        ind: String::from("NatD"),
        cases: vec![
            Case {
            depth: 0,
                ctor: String::from("zero"),
                binders: Vec::new(),
                body: one,
            },
            Case {
            depth: 0,
                ctor: String::from("succ"),
                binders: vec![String::from("n")],
                body: succ_n * fact(n()),
            },
        ],
    })?;
    Ok(env)
}

/// The heading `show::report` prints this module under.
pub const LABEL: &str = "derived by computation";

#[cfg(test)]
mod tests {
    use crate::sym::intern;
    use super::*;
    use crate::defs::Defs;

    /// A constructor may not take a name the kernel already reads as something.
    ///
    /// `inductive Foo | add : Foo` passes every other check in `check`: the name is a
    /// name, it is declared once, and it takes no argument that could be negative. It
    /// is still wrong, because `add` is the kernel's addition and `identity` is
    /// polynomial in it - so the same word would be a constructor in a goal and an
    /// arithmetic function in a proof, and the proof would be one nobody could replay.
    #[test]
    fn a_constructor_named_after_a_kernel_function_is_refused() {
        let sig = Signature {
            name: "Foo".into(),
            params: vec![],
            ctors: vec![Ctor { name: "add".into(), args: vec![] }],
        };
        let refused = sig.check(&[]).expect_err("`add` is the kernel's");
        assert!(refused.contains("kernel already uses"), "{refused}");
    }

    /// The same for a name the definition table owns.
    #[test]
    fn a_constructor_named_after_a_definition_is_refused() {
        let sig = Signature {
            name: "Foo".into(),
            params: vec![],
            ctors: vec![Ctor { name: "Le".into(), args: vec![] }],
        };
        let refused = sig.check(&[]).expect_err("`Le` is a proposition in the table");
        assert!(refused.contains("in the table"), "{refused}");
    }

    /// And a name the kernel does not own still passes, so the check is not a blanket
    /// refusal of every constructor.
    #[test]
    fn a_constructor_the_kernel_does_not_own_passes() {
        let sig = Signature {
            name: "Foo".into(),
            params: vec![],
            ctors: vec![
                Ctor { name: "nil".into(), args: vec![] },
                Ctor { name: "cons".into(), args: vec![Ty::SelfType] },
            ],
        };
        sig.check(&[]).expect("`nil` and `cons` are nobody else's");
    }

    fn sym(name: &str, args: Vec<Term>) -> Term {
        Term::sym(name, args)
    }
    fn nil() -> Term {
        sym("nil", vec![])
    }
    fn cons(a: Term, l: Term) -> Term {
        sym("cons", vec![a, l])
    }
    fn append(ys: Term, xs: Term) -> Term {
        sym("append", vec![ys, xs])
    }
    fn length(xs: Term) -> Term {
        sym("length", vec![xs])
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

    /// The case principle refuses a premise that is not the case it belongs to.
    ///
    /// `induction_on` reads `p[0]` and `all n. p -> p[S n]`. The rule in the tree is
    /// at one variable over the naturals, so what an induction on `List` used to
    /// check is checked here instead: a base that is not the body at zero, and a
    /// step that is not the body's implication at the successor, are refused by
    /// name rather than accepted because they happen to typecheck.
    #[test]
    fn the_case_principle_refuses_a_premise_that_is_not_its_case() {
        use crate::kernel::{self, Term};
        let env = crate::kernel::Env::nat();
        let p = Prop::Eq(Term::var("n"), Term::var("n"));
        let base = kernel::refl(&env, &Term::lit(0)).expect("0 = 0, the body at zero");

        let wrong_base = kernel::refl(&env, &Term::succ(Term::lit(0))).expect("S 0 = S 0");
        let refused = kernel::induction_on(&env, "n", &p, &wrong_base, &base)
            .expect_err("a base that is not the body at zero");
        assert!(
            format!("{refused:?}").contains("not the body at zero"),
            "the refusal names the premise: {refused:?}"
        );

        let refused = kernel::induction_on(&env, "n", &p, &base, &base)
            .expect_err("a step that is not the case at the successor");
        assert!(
            format!("{refused:?}").contains("not a universal"),
            "the refusal names the shape: {refused:?}"
        );

        // And the two premises the rule does read close the theorem.
        let ih = kernel::assume(&env, &p).expect("assume the body at n");
        let at_succ = kernel::refl(&env, &Term::succ(Term::var("n"))).expect("S n = S n");
        let carried = kernel::and_intro(&env, &ih, &at_succ).expect("carry the hypothesis");
        let read_back = kernel::and_elim_right(&env, &carried).expect("read the goal back out");
        let arrow = kernel::imp_intro(&env, &p, &read_back).expect("discharge");
        let step = kernel::all_intro(&env, "n", &arrow).expect("generalise the step");
        let theorem = kernel::induction_on(&env, "n", &p, &base, &step).expect("the case principle");
        assert_eq!(theorem.concl(), &Prop::All(intern("n"), Box::new(p)));
        assert!(theorem.hyps().is_empty(), "the hypothesis is discharged");
    }

    #[test]
    fn a_type_with_no_constructor_is_refused() {
        let empty = Signature {
            name: "Void".into(),
            params: vec![],
            ctors: vec![],
        };
        let err = empty.check(&[]).unwrap_err();
        assert!(err.contains("Void") && err.contains("no constructor"), "{err}");
        let mut env = Env::new();
        assert!(env.declare(empty).is_err(), "the environment refuses it too");
    }

    /// A proposition is not a constructor argument.
    ///
    /// The case for a constructor that took one would have to quantify over
    /// propositions, and this language binds variables of the natural sort only, so
    /// the type would be declared and never eliminated.
    #[test]
    fn a_proposition_argument_is_refused() {
        let bad = Signature {
            name: "Witness".into(),
            params: vec![],
            ctors: vec![Ctor {
                name: "mk".into(),
                args: vec![Ty::Prop],
            }],
        };
        let err = bad.check(&[]).unwrap_err();
        assert!(err.contains("Witness") && err.contains("Prop"), "{err}");
        let mut env = Env::new();
        assert!(env.declare(bad).is_err(), "the environment refuses it too");
    }

    /// The same for a quotient, and for a proposition under an arrow: the field
    /// and the codomain are the same refusal, because the case is written the same
    /// way at both.
    #[test]
    fn a_quotient_argument_is_refused() {
        let bad = Signature {
            name: "Class".into(),
            params: vec![],
            ctors: vec![Ctor {
                name: "mk".into(),
                args: vec![Ty::Quot(Box::new(Ty::Nat), "eq".into())],
            }],
        };
        let err = bad.check(&[]).unwrap_err();
        assert!(err.contains("Class") && err.contains("Quot"), "{err}");
        let under_arrow = Signature {
            name: "High".into(),
            params: vec![],
            ctors: vec![Ctor {
                name: "mk".into(),
                args: vec![Ty::Arrow(Box::new(Ty::Nat), Box::new(Ty::Prop))],
            }],
        };
        let err = under_arrow.check(&[]).unwrap_err();
        assert!(err.contains("High") && err.contains("Prop"), "{err}");
    }

    /// The two refusals are narrow: a type with one nullary constructor, and a
    /// constructor that takes a function to a natural, are both declared as they
    /// were before.
    #[test]
    fn the_two_refusals_do_not_reach_a_type_the_layer_can_use() {
        let unit = Signature {
            name: "Unit".into(),
            params: vec![],
            ctors: vec![Ctor {
                name: "tt".into(),
                args: vec![],
            }],
        };
        unit.check(&[])
            .expect("a type with one nullary constructor is a type");
        let function = Signature {
            name: "Fn1".into(),
            params: vec![],
            ctors: vec![Ctor {
                name: "mk".into(),
                args: vec![Ty::Arrow(Box::new(Ty::Nat), Box::new(Ty::Nat))],
            }],
        };
        function
            .check(&[])
            .expect("a function from the naturals is a constructor argument");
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
    fn a_definition_that_names_itself_is_still_refused() {
        assert!(Defs::parse("f | x | f(x)").is_err());
        assert!(Defs::parse("f | x | g(x)\ng | x | f(x)").is_err());
    }

    /// The one place a numeral is built past the largest one: the successor of
    /// `u128::MAX` has no numeral, and `normalize` refuses instead of wrapping.

    #[test]
    fn names_do_not_collide() {
        let mut env = Env::new();
        env.declare(list()).unwrap();
        assert!(env.declare(list()).is_err());
        let mut shadow = length_fn();
        shadow.name = "List".into();
        assert!(env.define(shadow).is_err());
    }


    /// An application of a declared constructor is a term of the inductive layer.
    ///
    /// `check_term` asks the environment whether the name is declared and at what
    /// arity: `cons` at two arguments and `nil` at none are exactly what `list`
    /// declares, so the term is the layer's own and not a definition call.
    #[test]
    fn a_constructor_application_is_a_term_of_the_inductive_layer() {
        let mut env = Env::new();
        env.declare(list()).unwrap();
        env.check_term(&cons(Term::var("a"), nil()))
            .expect("`cons(a, nil)` names two declared constructors at the arity they are declared at");
    }

    /// `normalize` unfolds a definition: the case that matches the value is the
    /// body the call stands for, and the parameters are substituted into it.
    ///
    /// The environment is built by hand rather than with `list_env`, so this test
    /// is about `normalize` and not about the checks `define` runs.
    #[test]
    fn normalize_unfolds_a_definition() {
        let env = Env { sigs: vec![list()], fns: vec![append_fn()], ..Env::default() };
        assert_eq!(
            env.normalize(&append(nil(), nil())).expect("`append` of two empty lists normalises"),
            nil(),
            "the `nil` case of `append` is its second argument, so the call is `nil`"
        );
    }
    /// Induction at a variable of a declared type, which this kernel can state only
    /// now that a binder carries a type: the conclusion is an `AllTy`.
    ///
    /// The motive is `xs = xs` because what the rule claims is about the cases and the
    /// arrows between them, not about the motive. The step at `cons` is closed - the
    /// induction hypothesis is the arrow's premise - and the rule reads the arrows in
    /// the declaration's order.
    #[test]
    fn induction_on_a_variable_of_a_declared_type() {
        use crate::kernel::{self, Term, VarCase};
        let mut data = Env::new();
        data.declare(list()).expect("the list type");
        let mut env = crate::kernel::Env::nat();
        for (name, arity) in [("nil", 0usize), ("cons", 2)] {
            env.fns.insert(
                String::from(name),
                crate::kernel::FnDef {
                    params: (0..arity).map(|at| format!("_{at}")).collect(),
                    rec: 0,
                    clauses: Vec::new(),
                },
            );
        }
        let var = "xs";
        let motive = Prop::Eq(Term::var(var), Term::var(var));

        let at_nil = kernel::identity(&env, &Prop::Eq(nil(), nil())).expect("`nil = nil`");
        let at_cons = kernel::identity(
            &env,
            &Prop::Eq(
                cons(Term::var("a"), Term::var("xs")),
                cons(Term::var("a"), Term::var("xs")),
            ),
        )
        .expect("`cons(a, xs) = cons(a, xs)`");
        let cons_step = kernel::imp_intro(&env, &motive, &at_cons).expect("the step at `cons`");
        assert!(
            cons_step.hyps().is_empty(),
            "a case is closed: its induction hypothesis is an arrow in its conclusion"
        );

        let cases = vec![
            VarCase { ctor: "nil".into(), binders: vec![], thm: &at_nil },
            VarCase {
                ctor: "cons".into(),
                binders: vec!["a".into(), "xs".into()],
                thm: &cons_step,
            },
        ];
        let theorem =
            kernel::elim_var(&env, &data, "List", var, &motive, &cases).expect("the principle");
        let expected = Prop::AllTy(intern("xs"), intern("List"), Box::new(motive));
        assert_eq!(
            theorem.concl(),
            &expected,
            "the principle concludes the universal over the typed binder"
        );
        assert!(theorem.hyps().is_empty(), "the cases are closed and so is the result");
    }

    /// A case that carries its induction hypothesis as a hypothesis instead of an arrow
    /// is refused: that shape proves the universal from the motive at the very variable
    /// it binds.
    #[test]
    fn a_case_that_assumes_its_induction_hypothesis_is_refused() {
        use crate::kernel::{self, Term, VarCase};
        let mut data = Env::new();
        data.declare(list()).expect("the list type");
        let mut env = crate::kernel::Env::nat();
        for (name, arity) in [("nil", 0usize), ("cons", 2)] {
            env.fns.insert(
                String::from(name),
                crate::kernel::FnDef {
                    params: (0..arity).map(|at| format!("_{at}")).collect(),
                    rec: 0,
                    clauses: Vec::new(),
                },
            );
        }
        let var = "xs";
        let motive = Prop::Eq(Term::var(var), Term::var(var));
        let at_nil = kernel::identity(&env, &Prop::Eq(nil(), nil())).expect("`nil = nil`");
        let ih = kernel::assume(&env, &motive).expect("the motive at the tail");
        let at_cons = kernel::identity(
            &env,
            &Prop::Eq(
                cons(Term::var("a"), Term::var("xs")),
                cons(Term::var("a"), Term::var("xs")),
            ),
        )
        .expect("`cons(a, xs) = cons(a, xs)`");
        let open = kernel::and_intro(&env, &ih, &at_cons).expect("carry the hypothesis");
        let open = kernel::and_elim_right(&env, &open).expect("read the goal back out");
        let cases = vec![
            VarCase { ctor: "nil".into(), binders: vec![], thm: &at_nil },
            VarCase { ctor: "cons".into(), binders: vec!["a".into(), "xs".into()], thm: &open },
        ];
        let refused = kernel::elim_var(&env, &data, "List", var, &motive, &cases)
            .expect_err("an open case is not an induction step");
        let message = format!("{refused:?}");
        assert!(
            message.contains("not closed"),
            "the refusal names the shape it refused: {message}"
        );
    }

    /// The cases of a type, and the motive at a closed value of it.
    ///
    /// The statement is deliberately small - `xs = xs` - because what the rule claims is
    /// about *which* case is used where, not about the motive: the value is
    /// `cons(0, cons(1, nil))`, the case at `cons` is the one that applies, and the
    /// hypothesis it asks for at its tail is the same rule at `cons(1, nil)`, which is
    /// the same rule at `nil`. Without the rule the two cases say nothing about a value
    /// with two constructors in it.
    #[test]
    fn a_case_split_on_a_closed_value_uses_the_cases() {
        use crate::kernel::{self, ClosedCase, Term};
        let mut data = Env::new();
        data.declare(list()).expect("the list type");
        let mut env = crate::kernel::Env::nat();
        // The constructors are terms of the environment the rule is given: a name the
        // kernel cannot look up is a term it refuses, and a type's constructors are
        // exactly the names a case split on that type needs.
        for (name, arity) in [("nil", 0usize), ("cons", 2)] {
            env.fns.insert(
                String::from(name),
                crate::kernel::FnDef {
                    params: (0..arity).map(|at| format!("_{at}")).collect(),
                    rec: 0,
                    clauses: Vec::new(),
                },
            );
        }
        let var = "xs";
        let motive = Prop::Eq(Term::var(var), Term::var(var));

        let at_nil = Prop::Eq(nil(), nil());
        let nil_case = kernel::identity(&env, &at_nil).expect("`nil = nil`");
        let ih = kernel::assume(&env, &motive).expect("the motive at the tail");
        let at_cons = Prop::Eq(
            cons(Term::var("a"), Term::var("xs")),
            cons(Term::var("a"), Term::var("xs")),
        );
        let closed = kernel::identity(&env, &at_cons).expect("`cons(a, xs) = cons(a, xs)`");
        let carried = kernel::and_intro(&env, &ih, &closed).expect("carry the hypothesis");
        let cons_case = kernel::and_elim_right(&env, &carried).expect("read the goal back out");

        let cases = vec![
            ClosedCase { ctor: "nil".into(), binders: vec![], thm: &nil_case },
            ClosedCase {
                ctor: "cons".into(),
                binders: vec!["a".into(), "xs".into()],
                thm: &cons_case,
            },
        ];
        let two = || cons(Term::lit(0), cons(Term::lit(1), nil()));
        let theorem = kernel::elim_closed(&env, &data, "List", var, &motive, &cases, &two())
            .expect("the two cases at a value with two constructors");
        assert_eq!(
            theorem.concl(),
            &Prop::Eq(two(), two()),
            "the conclusion is the motive at the term"
        );
        assert!(
            theorem.hyps().is_empty(),
            "every hypothesis the cases asked for is discharged"
        );
    }

    /// A variable is not a closed value, and the refusal says which rule has it instead.
    ///
    /// It used to say the typed binder had not arrived yet. It has: `elim_var` concludes
    /// `forall xs : T. P(xs)` from one case per constructor, and a refusal that points at
    /// the rule that does the job is worth more than one that points at a gap that closed.
    #[test]
    fn a_variable_is_refused_by_name_and_not_by_shape() {
        use crate::kernel::{self, ClosedCase, Term};
        let data = factorial_env().expect("the type");
        let env = crate::kernel::Env::nat();
        let motive = Prop::Eq(Term::var("n"), Term::var("n"));
        let zero = kernel::identity(&env, &Prop::Eq(Term::lit(0), Term::lit(0))).expect("0 = 0");
        let cases = vec![ClosedCase { ctor: "zero".into(), binders: vec![], thm: &zero }];
        let refused =
            kernel::elim_closed(&env, &data, "NatD", "n", &motive, &cases, &Term::var("n"))
                .expect_err("a variable is not a closed value");
        let message = format!("{refused:?}");
        assert!(
            message.contains("elim_var") && message.contains("closed-value arm"),
            "the refusal names the rule that eliminates a variable: {message}"
        );
    }

    /// A term that does not reduce to a constructor is refused, and the refusal names
    /// the shape.
    ///
    /// `NatD`'s constructors are `zero` and `succ`, and they build the kernel's numerals,
    /// so `S 0` is read as `succ(zero)`. What is not read is a term whose shape no
    /// constructor builds: `0 + 0` normalizes to a numeral that is nobody's application.
    /// One normalization, then a refusal. A variable is the other refusal and it has its
    /// own test - it is refused by name, and before this rule looks at any shape.
    #[test]
    fn a_term_no_constructor_builds_is_refused() {
        use crate::kernel::{self, ClosedCase, Term};
        let data = factorial_env().expect("the type");
        let env = crate::kernel::Env::nat();
        let motive = Prop::Eq(Term::var("n"), Term::var("n"));
        let zero = kernel::identity(&env, &Prop::Eq(Term::lit(0), Term::lit(0))).expect("0 = 0");
        let cases = vec![ClosedCase { ctor: "zero".into(), binders: vec![], thm: &zero }];
        let refused = kernel::elim_closed(
            &env,
            &data,
            "NatD",
            "n",
            &motive,
            &cases,
            &Term::add(Term::lit(0), Term::lit(0)),
        )
        .expect_err("not a value this rule reads");
        let message = format!("{refused:?}");
        assert!(
            message.contains("does not normalize to a constructor"),
            "the refusal names the shape: {message}"
        );
    }

    /// A case at the wrong statement is refused: the rule reads the cases, it does not
    /// trust them.
    #[test]
    fn a_case_that_concludes_something_else_is_refused() {
        use crate::kernel::{self, ClosedCase, Term};
        let data = factorial_env().expect("the type");
        let env = crate::kernel::Env::nat();
        let motive = Prop::Eq(Term::add(Term::lit(0), Term::var("n")), Term::var("n"));
        let wrong = Prop::Eq(Term::succ(Term::lit(0)), Term::lit(0));
        let case = kernel::assume(&env, &wrong).expect("the wrong statement, assumed");
        let cases = vec![ClosedCase { ctor: "zero".into(), binders: vec![], thm: &case }];
        let refused =
            kernel::elim_closed(&env, &data, "NatD", "n", &motive, &cases, &Term::lit(0))
                .expect_err("a case at the wrong statement");
        assert!(
            format!("{refused:?}").contains("does not conclude the motive"),
            "{refused:?}"
        );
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

    fn s(t: Term) -> Term {
        Term::sym("s", vec![t])
    }

    fn call(f: &str, args: Vec<Term>) -> Term {
        Term::sym(f, args)
    }

    fn env_with(f: Fn) -> Result<Env, String> {
        let mut env = Env::new();
        env.declare(nat())?;
        env.define(f)?;
        Ok(env)
    }

    /// `half(0) = 0`, `half(1) = 0`, `half(s(s(n))) = s(half(n))`.
    fn half() -> Fn {
        Fn {
            name: "half".into(),
            params: vec![],
            ind: "N".into(),
            cases: vec![
                Case { depth: 0, ctor: "z".into(), binders: vec![], body: Term::sym("z", vec![]) },
                Case { depth: 1, ctor: "z".into(), binders: vec![], body: Term::sym("z", vec![]) },
                Case {
                    depth: 1,
                    ctor: "s".into(),
                    binders: vec!["n".into()],
                    body: s(call("half", vec![Term::var("n")])),
                },
            ],
        }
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
        f.cases[1] = Case { depth: 0, ctor: "z".into(), binders: vec![], body: Term::sym("z", vec![]) };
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
                body: Term::sym("z", vec![]),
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
    fn a_call_on_a_name_that_is_not_bound_is_refused() {
        let mut f = half();
        f.cases[2].body = s(call("half", vec![Term::var("m")]));
        let err = env_with(f).unwrap_err();
        assert!(err.contains("not bound by the case"), "{err}");
    }

    /// A recursive call carries the parameters it was given and descends into one
    /// of the constructor's recursive arguments.
    ///
    /// `check_body` reads the calls out of the body with `self_calls`, and the
    /// arity is the first thing it asks: `half` eliminates one value and takes no
    /// parameters, so a call with two arguments is not a call of it.
    #[test]
    fn a_recursive_call_with_the_wrong_number_of_arguments_is_refused() {
        let mut f = half();
        f.cases[2].body = s(call("half", vec![Term::var("n"), Term::var("n")]));
        let err = f.check(&nat()).unwrap_err();
        assert!(err.contains("takes 1 argument(s), given 2"), "{err}");
    }

    /// The other half of the same check: a call at the right arity on a term that
    /// is not the constructor's recursive argument does not descend, so the
    /// recursion is not one the kernel can see terminate.
    #[test]
    fn a_recursive_call_that_does_not_descend_is_refused() {
        let mut f = half();
        f.cases[2].body = s(call("half", vec![s(Term::var("n"))]));
        let err = f.check(&nat()).unwrap_err();
        assert!(err.contains("does not descend"), "{err}");
    }
}
