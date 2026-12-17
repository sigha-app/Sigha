//! Definitions: notation, not truth.
//!
//! A definition names a term. `double | x | x + x` says that wherever
//! `double(a)` is written, the term meant is `a + a`. It adds no axiom: the
//! kernel has no rule for `Term::App`, and `mk` refuses a theorem that still
//! mentions one, so a name cannot reach a proof. `expand` rewrites every
//! application to the body it names, and what the kernel then checks is the
//! expansion. `peano::TRUSTED` does not grow.
//!
//! Nothing in this module is trusted. The table is data, `expand` is total
//! because `parse` refuses everything that could make it partial (a duplicate
//! name, an arity it cannot match, a free variable that is not a parameter, a
//! name that mentions itself, a cycle between two names), and the one check
//! that a name never reaches a theorem is the kernel's own, in `mk`.
//!
//! What is deliberately missing: recursion. A recursive body would make
//! `f(a) = body[x := a]` an equation mentioning `f` on the right, which is not
//! something the kernel can unfold and re-check, so `parse` refuses a body that
//! mentions its own name instead of accepting a definition it cannot unfold.

use crate::chain;
use crate::kernel::{self, Term, Prop};
use crate::term_ops::{add_parts, mul_parts, sym_parts, apply_parts};

/// One definition: a name, its parameters, and the term it stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Def {
    pub name: String,
    pub params: Vec<String>,
    pub body: Term,
}

/// A definition whose body is a proposition.
///
/// The table above holds terms, because a name that stands for a term is what an
/// arithmetic proof needs. A name that stands for a proposition is the other
/// half: `def positive (n : Nat) : Prop := 0 < n` is notation for a statement,
/// and `positive(3)` is that statement. It is not a rule either - the kernel
/// never sees the name, and `expand_prop_name` writes the body out before the
/// prover is asked anything.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PropDef {
    pub name: String,
    pub params: Vec<String>,
    pub body: Prop,
}

/// A checked table of definitions.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Defs {
    defs: Vec<Def>,
    props: Vec<PropDef>,
}

impl Defs {
    /// Read a definition file. One definition per line,
    /// `name | parameters | body`, with `#` comments and blank lines ignored.
    /// An optional `defs:` header line is accepted so the format can also sit
    /// in a chain.
    pub fn parse(text: &str) -> Result<Defs, String> {
        let mut table = Defs::default();
        for (i, raw) in text.lines().enumerate() {
            let at = i + 1;
            let line = raw.trim();
            if line.is_empty() || line.starts_with('#') || line == "defs:" {
                continue;
            }
            let f: Vec<&str> = line.split('|').map(str::trim).collect();
            if f.len() != 3 {
                return Err(format!(
                    "line {}: a definition is `name | parameters | body`, found `{}`",
                    at, line
                ));
            }
            let name = f[0];
            let params: Vec<String> = f[1].split_whitespace().map(str::to_string).collect();
            let body = chain::term_of(f[2]).map_err(|e| format!("line {}: {}", at, e))?;
            table
                .insert(Def { name: name.to_string(), params, body })
                .map_err(|e| format!("line {}: {}", at, e))?;
        }
        if table.defs.is_empty() {
            return Err("no definitions".into());
        }
        Ok(table)
    }

    /// Add one row to the table, refusing a row that would make the table
    /// unexpandable.
    ///
    /// The same checks `parse` applies to a file, in the same order and with the
    /// same words, because a row written by the elaborator and a row read from a
    /// definition file have to be the same kind of thing. `parse` adds the line
    /// number to these messages and this does not: a row built from a source
    /// declaration has a span, not a line in a definition file.
    pub fn insert(&mut self, def: Def) -> Result<(), String> {
        if !is_name(&def.name) {
            return Err(format!("`{}` is not a definition name", def.name));
        }
        if self.defs.iter().any(|d| d.name == def.name) {
            return Err(format!("`{}` is defined twice", def.name));
        }
        for (k, p) in def.params.iter().enumerate() {
            if !is_name(p) {
                return Err(format!(
                    "`{}` has `{}` as a parameter, which is not a name",
                    def.name, p
                ));
            }
            if def.params[..k].contains(p) {
                return Err(format!("`{}` lists `{}` twice", def.name, p));
            }
        }
        if let Some(v) = free_outside(&def.body, &def.params) {
            return Err(format!(
                "the body of `{}` mentions `{}`, which is not one of its parameters",
                def.name, v
            ));
        }
        if let Some(v) = called(&def.body).into_iter().find(|c| *c == def.name) {
            return Err(format!(
                "`{}` mentions itself: `{}` is recursion, which this reader does not unfold",
                def.name, v
            ));
        }
        self.defs.push(def);
        if let Err(error) = self.check_acyclic() {
            self.defs.pop();
            return Err(error);
        }
        Ok(())
    }

    /// Add one proposition-valued definition, with the same checks a term one
    /// gets: a name, parameters that are names and not repeated, a body that
    /// mentions nothing outside them, and no self-reference.
    pub fn insert_prop(&mut self, def: PropDef) -> Result<(), String> {
        if !is_name(&def.name) {
            return Err(format!("`{}` is not a definition name", def.name));
        }
        if self.defs.iter().any(|d| d.name == def.name) || self.props.iter().any(|d| d.name == def.name) {
            return Err(format!("`{}` is defined twice", def.name));
        }
        for (k, p) in def.params.iter().enumerate() {
            if !is_name(p) {
                return Err(format!(
                    "`{}` has `{}` as a parameter, which is not a name",
                    def.name, p
                ));
            }
            if def.params[..k].contains(p) {
                return Err(format!("`{}` lists `{}` twice", def.name, p));
            }
        }
        for v in crate::peano::free_vars(&def.body) {
            if !def.params.contains(&v) {
                return Err(format!(
                    "the body of `{}` mentions `{}`, which is not one of its parameters",
                    def.name, v
                ));
            }
        }
        if called_in_prop(&def.body).contains(&def.name) {
            return Err(format!(
                "`{}` mentions itself: `{}` is recursion, which this reader does not unfold",
                def.name, def.name
            ));
        }
        self.props.push(def);
        Ok(())
    }

    /// The proposition-valued definition with this name.
    pub fn proposition(&self, name: &str) -> Option<&PropDef> {
        self.props.iter().find(|d| d.name == name)
    }

    /// What `name(args)` means, as a proposition.
    pub fn expand_prop_name(&self, name: &str, args: &[Term]) -> Result<Prop, String> {
        let def = self
            .proposition(name)
            .ok_or_else(|| format!("`{}` is not a proposition-valued definition", name))?;
        if def.params.len() != args.len() {
            return Err(format!(
                "`{}` takes {} parameter(s), given {}",
                name,
                def.params.len(),
                args.len()
            ));
        }
        let mut body = def.body.clone();
        for (param, argument) in def.params.iter().zip(args.iter()) {
            body = crate::recorder::subst(&body, param, argument)
                .map_err(|_| format!("the body of `{}` could not be substituted", name))?;
        }
        Ok(body)
    }

    /// Read a definition file from disk.
    pub fn read(path: &str) -> Result<Defs, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {}", path, e))?;
        Defs::parse(&text)
    }

    pub fn get(&self, name: &str) -> Option<&Def> {
        self.defs.iter().find(|d| d.name == name)
    }

    pub fn names(&self) -> Vec<&str> {
        self.defs.iter().map(|d| d.name.as_str()).collect()
    }

    /// Every name must expand to a body without names, so the call graph has to
    /// be acyclic. `f | x | g(x)` and `g | x | f(x)` is refused here, not at
    /// expansion time where it would only show up as a stack overflow.
    fn check_acyclic(&self) -> Result<(), String> {
        // 0 = unvisited, 1 = on the path, 2 = done
        let mut mark: Vec<u8> = vec![0; self.defs.len()];
        fn visit(t: &Defs, i: usize, mark: &mut Vec<u8>, path: &mut Vec<String>) -> Result<(), String> {
            match mark[i] {
                2 => return Ok(()),
                1 => {
                    path.push(t.defs[i].name.clone());
                    return Err(format!(
                        "these definitions call each other in a circle: {}",
                        path.join(" -> ")
                    ));
                }
                _ => {}
            }
            mark[i] = 1;
            path.push(t.defs[i].name.clone());
            for c in called(&t.defs[i].body) {
                if let Some(j) = t.defs.iter().position(|d| d.name == c) {
                    visit(t, j, mark, path)?;
                }
            }
            path.pop();
            mark[i] = 2;
            Ok(())
        }
        for i in 0..self.defs.len() {
            let mut path = Vec::new();
            visit(self, i, &mut mark, &mut path)?;
        }
        Ok(())
    }

    /// Rewrite every application to the body it names.
    ///
    /// Total for a table `parse` accepted: a name is defined, the arity matches,
    /// and the call graph is acyclic. The kernel is what checks the result, so a
    /// wrong body cannot make anything provable, it only makes the expansion say
    /// something else.
    pub fn expand(&self, e: &Term) -> Result<Term, String> {
        match e {
            // A declared constructor is not a definition, so there is nothing to
            // unfold: it expands to itself.
            Term::Name(_) | Term::Var(_) | Term::Lit(_) => { sigha_base::law!(catchall); Ok(e.clone()) },
            Term::Succ(a) => Ok(Term::Succ(Box::new(self.expand(a)?))),
            _ if add_parts(e).is_some() => { let (a, c) = add_parts(e).unwrap(); Ok(Term::add(self.expand(a)?, self.expand(c)?)) },
            _ if mul_parts(e).is_some() => { let (a, c) = mul_parts(e).unwrap(); Ok(Term::mul(self.expand(a)?, self.expand(c)?)) },
            _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); Ok(Term::apply(self.expand(f)?, args.iter().map(|a| self.expand(a)).collect::<Result<Vec<Term>, String>>()?)) },
            _ if sym_parts(e).is_some() => { let (f, args) = sym_parts(e).unwrap(); Ok(Term::sym(f.clone(), args.iter()
                    .map(|a| self.expand(a))
                    .collect::<Result<_, _>>()?)) },
            Term::App(head, args) => {
                // Only a name can be applied: the head is a declared constructor
                // or a variable standing for a definition.
                let f = match head.as_ref() {
                    Term::Name(n) => n.clone(),
                    Term::Var(v) => v.clone(),
                    _ => return Err("a term is applied, and only a name can be".to_string()),
                };
                let def = self
                    .get(&f)
                    .ok_or_else(|| format!("`{f}` is not a definition"))?;
                if def.params.len() != args.len() {
                    return Err(format!(
                        "`{}` takes {} parameter(s), given {}",
                        f,
                        def.params.len(),
                        args.len()
                    ));
                }
                let args: Vec<Term> = args
                    .iter()
                    .map(|a| self.expand(a))
                    .collect::<Result<_, _>>()?;
                let expanded = self.expand(&def.body)?;
                // One pass over the body for every parameter together. `Term` has
                // no binders, so nothing is captured either way; what a single pass
                // keeps is that an argument mentioning another parameter's name is
                // not rewritten by that parameter's own pass.
                let bind: std::collections::BTreeMap<String, Term> = def
                    .params
                    .iter()
                    .cloned()
                    .zip(args.iter().cloned())
                    .collect();
                Ok(kernel::subst_term(&expanded, &bind))
            }
        }
    }

    /// `expand` on a proposition, including under a binder.
    pub fn expand_prop(&self, p: &Prop) -> Result<Prop, String> {
        Ok(match p {
            // The old shapes - `AllOf`, `Le`, `ZEq`, `Pow` - have no arm: they are not
            // variants of this kernel's `Prop`, so there is nothing to match. A
            // definition is a name bound to what it declares, and expanding one never
            // needed to know which of them it would have been.
            Prop::Eq(a, c) => Prop::Eq(self.expand(a)?, self.expand(c)?),
            Prop::Call(name, args) => {
                let mut out = Vec::new();
                for a in args {
                    out.push(self.expand(a)?);
                }
                Prop::Call(name.clone(), out)
            }
            Prop::Or(p, q) => Prop::Or(
                Box::new(self.expand_prop(p)?),
                Box::new(self.expand_prop(q)?),
            ),
            Prop::And(p, q) => Prop::And(
                Box::new(self.expand_prop(p)?),
                Box::new(self.expand_prop(q)?),
            ),
            Prop::False => Prop::False,
            Prop::Imp(p, q) => Prop::Imp(
                Box::new(self.expand_prop(p)?),
                Box::new(self.expand_prop(q)?),
            ),
            Prop::All(x, body) => Prop::All(x.clone(), Box::new(self.expand_prop(body)?)),
            Prop::Exists(x, body) => Prop::Exists(x.clone(), Box::new(self.expand_prop(body)?)),
        })
    }

    /// Parse a term written with names and return what it means.
    pub fn term(&self, s: &str) -> Result<Term, String> {
        let e = chain::term_of(s)?;
        self.expand(&e)
    }

    /// Parse a proposition written with names and return what it means.
    pub fn equation(&self, s: &str) -> Result<Prop, String> {
        let p = chain::prop_of(s)?;
        self.expand_prop(&p)
    }
}

/// Every definition name a proposition mentions.
fn called_in_prop(p: &Prop) -> Vec<String> {
    let mut out = Vec::new();
    fn go(p: &Prop, out: &mut Vec<String>) {
        match p {
            Prop::Eq(a, c) => {
                out.extend(called(a));
                out.extend(called(c));
            }
            Prop::Imp(a, c) | Prop::Or(a, c) | Prop::And(a, c) => {
                go(a, out);
                go(c, out);
            }
            Prop::All(_, body) | Prop::Exists(_, body) => go(body, out),
            Prop::Call(name, args) => {
                out.push(name.clone());
                for a in args {
                    out.extend(called(a));
                }
            }
            Prop::False => {}
        }
    }
    go(p, &mut out);
    out
}

/// A name the reader accepts: letters, digits and `_`, not starting with a
/// digit, and not the bare wildcard `_` the chain format uses for a witness.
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

/// The first free variable of the body that is not one of `params`.
fn free_outside(e: &Term, params: &[String]) -> Option<String> {
    match e {
        // A declared constructor is not a free variable.
        Term::Name(_) => None,
        Term::Var(v) => {
            if params.iter().any(|p| p == v) {
                None
            } else {
                Some(v.clone())
            }
        }
        Term::Lit(_) => { sigha_base::law!(catchall); None },
        Term::Succ(a) => free_outside(a, params),
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, c) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); free_outside(a, params).or_else(|| free_outside(c, params)) },
        // The head is walked as well: a head that is a variable can be free.
        Term::App(head, args) => {
            free_outside(head, params).or_else(|| args.iter().find_map(|a| free_outside(a, params)))
        }
        _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); 
            free_outside(f, params).or_else(|| args.iter().find_map(|a| free_outside(a, params)))
        }
    }
}

/// Every definition name the term calls, in the order they appear.
fn called(e: &Term) -> Vec<String> {
    let mut out = Vec::new();
    fn go(e: &Term, out: &mut Vec<String>) {
        match e {
            Term::Var(_) | Term::Lit(_) | Term::Name(_) => {}
            Term::Succ(a) => go(a, out),
            // A call is the one shape that names something: the head is the name
            // being called, and the arguments are walked for calls of their own.
            // Matching `App` unguarded and recursing into the head alone would
            // report that a definition whose body is a single call calls nothing,
            // and an empty list reads as a fact.
            Term::App(head, args) => {
                match head.as_ref() {
                    // `add` and `mul` are the kernel's own calls and not
                    // definitions: they are what `add_parts` reads, and pushing
                    // them would make every sum look like a call to a definition.
                    Term::Name(n) if n == "add" || n == "mul" => {}
                    Term::Name(n) | Term::Var(n) => out.push(n.clone()),
                    other => go(other, out),
                }
                for a in args {
                    go(a, out);
                }
            }
            _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, c) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); go(a, out);
                go(c, out);
            }
            _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); 
                go(f, out);
                for a in args {
                    go(a, out);
                }
            }
        }
    }
    go(e, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A body that is one call names that call.
    ///
    /// This is the test that would have caught `called` returning an empty list for
    /// a definition whose whole body is `double(a)`: the `Term::App` arm recursed
    /// into the head and the arguments and pushed nothing, so the call graph said
    /// the definition calls nothing, and an empty list reads as a fact.
    #[test]
    fn a_body_that_is_one_call_names_that_call() {
        let body = Term::App(
            Box::new(Term::Name("double".to_string())),
            vec![Term::var("a")],
        );
        assert_eq!(called(&body), vec!["double".to_string()]);
    }
}
