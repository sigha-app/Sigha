//! Definitions: notation, not truth.
//!
//! A definition names a term. `double | x | x + x` says that wherever
//! `double(a)` is written, the term meant is `a + a`. It adds no axiom: the
//! kernel has no rule for `Term::App`, and `mk` refuses a theorem that still
//! mentions one, so a name cannot reach a proof. `expand` rewrites every
//! application to the body it names, and what the kernel then checks is the
//! expansion. the kernel's rule list does not grow.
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

use crate::sym::Sym;
use crate::sym::intern;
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

/// The body with every binder that would capture a substituted name renamed.
///
/// The capture is real: `Le(k, k)` puts the argument `k` where the body
/// `exists k. a + k = b` has its own binder, and substituting there would lose the
/// free `k` and keep the bound one. Refusing was the first answer and it refused a
/// true statement - `forall k. Le(k, k)` is the order at itself. Renaming the binder
/// is what the term level already does for `Lam` (`kernel::subst_under_binder`), so
/// the two substitutions now agree: neither changes the meaning of what it reads.
fn avoid_capture_in_prop(p: Prop, bind: &std::collections::BTreeMap<String, Term>) -> Prop {
    fn go(p: Prop, bind: &std::collections::BTreeMap<String, Term>) -> Prop {
        match p {
            Prop::All(x, b) => under_binder(x, *b, Prop::All, bind),
            Prop::AllTy(x, t, b) => {
                let (name, body) = if captures(x.as_str(), bind) {
                    let fresh = fresh_name(x.as_str(), &b, bind);
                    let body = rename_bound(*b, x.as_str(), &fresh);
                    (intern(&fresh), body)
                } else {
                    (x, *b)
                };
                Prop::AllTy(name, t, Box::new(go(body, bind)))
            }
            Prop::Exists(x, b) => under_binder(x, *b, Prop::Exists, bind),
            Prop::Eq(a, b) => Prop::Eq(a, b),
            Prop::Imp(a, b) => Prop::Imp(Box::new(go(*a, bind)), Box::new(go(*b, bind))),
            Prop::And(a, b) => Prop::And(Box::new(go(*a, bind)), Box::new(go(*b, bind))),
            Prop::Or(a, b) => Prop::Or(Box::new(go(*a, bind)), Box::new(go(*b, bind))),
            Prop::False => Prop::False,
            Prop::Call(n, args) => Prop::Call(n, args),
        }
    }

    /// One binder: the name renamed when the substitution would capture it, and
    /// the variant the caller carried in rather than one read back off `p`.
    ///
    /// The two arms above are the whole of the binder cases, so a third binder
    /// variant - a typed `forall x : T` - is a new arm there and a compile error,
    /// and not a `_` here that rebuilds it as `Exists`. That is the difference
    /// between a language extension and a silent change of meaning: this function
    /// runs on every proposition that a definition's parameters are substituted
    /// into, and `forall` turning into `exists` is a theorem about the wrong
    /// statement.
    fn under_binder(
        x: Sym,
        b: Prop,
        rebuild: fn(Sym, Box<Prop>) -> Prop,
        bind: &std::collections::BTreeMap<String, Term>,
    ) -> Prop {
        let (name, body) = if captures(x.as_str(), bind) {
            let fresh = fresh_name(x.as_str(), &b, bind);
            let body = rename_bound(b, x.as_str(), &fresh);
            (intern(&fresh), body)
        } else {
            (x, b)
        };
        rebuild(name, Box::new(go(body, bind)))
    }

    go(p, bind)
}

/// Whether substituting `bind` under the binder `name` would capture it.
fn captures(name: &str, bind: &std::collections::BTreeMap<String, Term>) -> bool {
    bind.contains_key(name) || bind.values().any(|t| crate::kernel::mentions(t, name))
}

/// A name nothing in the body, the binding, or the binder's own scope uses.
///
/// The apostrophe is the same one `avoid_capture` adds at the term level, so a
/// reader who has seen `k'` in a reduction sees the same shape here.
fn fresh_name(name: &str, body: &Prop, bind: &std::collections::BTreeMap<String, Term>) -> String {
    let mut fresh = format!("{name}'");
    while crate::kernel::mentions_prop(body, &fresh)
        || bind.keys().any(|k| *k == fresh)
        || bind.values().any(|t| crate::kernel::mentions(t, &fresh))
    {
        fresh.push('\'');
    }
    fresh
}

/// Every free occurrence of `from` in `p` renamed to `to`, stopping at a binder that
/// shadows the name.
fn rename_bound(p: Prop, from: &str, to: &str) -> Prop {
    match p {
        Prop::All(x, b) if x == from => Prop::All(x, b),
        Prop::AllTy(x, t, b) if x == from => Prop::AllTy(x, t, b),
        Prop::AllTy(x, t, b) => Prop::AllTy(x, t, Box::new(rename_bound(*b, from, to))),
        Prop::Exists(x, b) if x == from => Prop::Exists(x, b),
        Prop::All(x, b) => Prop::All(x, Box::new(rename_bound(*b, from, to))),
        Prop::Exists(x, b) => Prop::Exists(x, Box::new(rename_bound(*b, from, to))),
        Prop::Eq(a, b) => Prop::Eq(rename_term(a, from, to), rename_term(b, from, to)),
        Prop::Imp(a, b) => Prop::Imp(
            Box::new(rename_bound(*a, from, to)),
            Box::new(rename_bound(*b, from, to)),
        ),
        Prop::And(a, b) => Prop::And(
            Box::new(rename_bound(*a, from, to)),
            Box::new(rename_bound(*b, from, to)),
        ),
        Prop::Or(a, b) => Prop::Or(
            Box::new(rename_bound(*a, from, to)),
            Box::new(rename_bound(*b, from, to)),
        ),
        Prop::False => Prop::False,
        Prop::Call(n, args) => {
            Prop::Call(n, args.into_iter().map(|a| rename_term(a, from, to)).collect())
        }
    }
}

fn rename_term(t: Term, from: &str, to: &str) -> Term {
    match t {
        Term::Var(n) if n == from => Term::Var(intern(to)),
        Term::Var(n) => Term::Var(n),
        Term::Lit(n) => Term::Lit(n),
        Term::Name(n) => Term::Name(n),
        Term::Succ(a) => Term::Succ(Box::new(rename_term(*a, from, to))),
        Term::Neg(a) => Term::Neg(Box::new(rename_term(*a, from, to))),
        Term::Sub(a, b) => Term::Sub(
            Box::new(rename_term(*a, from, to)),
            Box::new(rename_term(*b, from, to)),
        ),
        Term::Lam(n, a) if n.as_str() == from => Term::Lam(n, a),
        Term::Lam(n, a) => Term::Lam(n, Box::new(rename_term(*a, from, to))),
        Term::App(f, args) => Term::App(
            Box::new(rename_term(*f, from, to)),
            args.into_iter().map(|a| rename_term(a, from, to)).collect(),
        ),
    }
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

/// `def!`: one definition, registered where it is written.
///
/// The three words of the framework are `def`, `theorem` and `shape`, and this is the
/// base of them. One word and two forms, and the separator is the whole difference:
///
/// ```ignore
/// // `=` a term: `twice(a)` is the term `a + a`, and `expand` rewrites it away.
/// def!(defs, "twice", ["a"] = Term::add(Term::var("a"), Term::var("a")));
/// // `:=` a proposition: `even(n)` is the statement `exists k. n = 2*k`, and
/// // `expand_prop_name` writes it out before the prover is asked anything.
/// def!(defs, "even", ["n"] := even_body(&Term::var("n")));
/// ```
///
/// Both are notation and neither is an axiom: the kernel never sees the name, and what
/// it checks is what the name expands to. Both go through the door a definition file
/// goes through - `insert` for a term and `insert_prop` for a proposition - so a name
/// that is not a name, a parameter repeated, a body that mentions something outside its
/// parameters and a definition that mentions itself are refused here exactly as they are
/// for a file. A macro that built the struct and pushed it would skip all four.
#[macro_export]
macro_rules! def {
    ($defs:expr, $name:literal, [$($param:literal),*] = $body:expr) => {
        $defs
            .insert($crate::defs::Def {
                name: $name.to_string(),
                params: vec![$($param.to_string()),*],
                body: $body,
            })
            .expect("a term definition written by the macro is one `insert` accepts")
    };
    ($defs:expr, $name:literal, [$($param:literal),*] := $body:expr) => {
        $defs
            .insert_prop($crate::defs::PropDef {
                name: $name.to_string(),
                params: vec![$($param.to_string()),*],
                body: $body,
            })
            .expect("a proposition definition written by the macro is one `insert_prop` accepts")
    };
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
        for v in crate::show::free_vars(&def.body) {
            if !def.params.contains(&v) {
                return Err(format!(
                    "the body of `{}` mentions `{}`, which is not one of its parameters",
                    def.name, v
                ));
            }
        }
        if called_in_prop(&def.body).contains(&def.name.as_str()) {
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

    /// The most definitions one name may unfold through before the reader refuses.
    ///
    /// A body may name another definition, and that one a third: `PrimeNat` is written
    /// with `Dvd`, `Gcd` with `Dvd` twice, `Composite` with the order. Unfolding them
    /// in turn is what keeps one body in one place, and the bound is what stops a
    /// circle: sixteen is deeper than any definition in this tree by an order of
    /// magnitude, and a chain that reaches it is a mistake and not a proof.
    pub const EXPAND_DEPTH: usize = 16;

    /// What `name(args)` means, as a proposition: the body with every call inside it
    /// unfolded in turn, so what comes back names no definition at all.
    pub fn expand_prop_name(&self, name: &str, args: &[Term]) -> Result<Prop, String> {
        let mut path: Vec<String> = Vec::new();
        self.expand_prop_call(name, args, &mut path)
    }

    /// One call, then the calls its body makes, down the chain.
    ///
    /// `path` is the names already being unfolded, innermost last. It is both the
    /// circle check and the depth count: a name already on the path is a circle, and
    /// a path of [`Self::EXPAND_DEPTH`] is a chain too deep to be meant.
    fn expand_prop_call(
        &self,
        name: &str,
        args: &[Term],
        path: &mut Vec<String>,
    ) -> Result<Prop, String> {
        if path.len() >= Self::EXPAND_DEPTH {
            path.push(name.to_string());
            return Err(format!(
                "these definitions nest deeper than {}: {}",
                Self::EXPAND_DEPTH,
                path.join(" -> ")
            ));
        }
        if path.iter().any(|n| n == name) {
            path.push(name.to_string());
            return Err(format!(
                "these definitions call each other in a circle: {}",
                path.join(" -> ")
            ));
        }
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
        // One substitution with every parameter bound, not one per parameter.
        // Sequentially, a parameter that a later argument happens to spell is
        // rewritten by that argument: `NormZ(b1, y, 0, 0, n)` substitutes `b1 := b1`,
        // then `y := y`, and the `y` the second step was meant to put in is replaced
        // by the first step's `b1` - the statement unfolds to a different one and
        // nothing says so. `subst_prop` reads the body once against the whole binding,
        // so an argument is never rewritten by the substitution that put it there.
        let bind: std::collections::BTreeMap<String, Term> = def
            .params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        // A binder of the body that is also an argument's name is renamed, not
        // refused: `Le(k, k)` is `exists k. k + k = b` with `k` going in for `b`, and
        // the order is a definition, so the statement is true and the capture is the
        // expansion's problem to avoid. `subst_term` already renames a `Lam` binder
        // for the same reason; this is the proposition-level half of that rule.
        let body = avoid_capture_in_prop(def.body.clone(), &bind);
        let body = crate::kernel::subst_prop(&body, &bind)
            .map_err(|_| format!("the body of `{}` could not be substituted", name))?;
        path.push(name.to_string());
        let unfolded = self.expand_prop_calls_in(body, path);
        path.pop();
        unfolded
    }

    /// Every call in a proposition, replaced by what it means.
    ///
    /// A call of a name the table does not hold is left alone: it is not a definition,
    /// and refusing it here would be this reader answering a question the kernel asks
    /// - what a proposition means is the kernel's, and an unexpanded name is refused
    ///   there by name. A call of a name the table does hold is unfolded, with its own
    ///   arguments expanded first, so a nested call is reached through the same door.
    fn expand_prop_calls_in(&self, p: Prop, path: &mut Vec<String>) -> Result<Prop, String> {
        Ok(match p {
            Prop::Call(name, args) => {
                let args: Vec<Term> = args
                    .into_iter()
                    .map(|a| self.expand(&a))
                    .collect::<Result<_, _>>()?;
                if self.proposition(name.as_str()).is_some() {
                    self.expand_prop_call(name.as_str(), &args, path)?
                } else {
                    Prop::Call(name, args)
                }
            }
            Prop::Eq(a, b) => Prop::Eq(self.expand(&a)?, self.expand(&b)?),
            Prop::Imp(a, b) => Prop::Imp(
                Box::new(self.expand_prop_calls_in(*a, path)?),
                Box::new(self.expand_prop_calls_in(*b, path)?),
            ),
            Prop::And(a, b) => Prop::And(
                Box::new(self.expand_prop_calls_in(*a, path)?),
                Box::new(self.expand_prop_calls_in(*b, path)?),
            ),
            Prop::Or(a, b) => Prop::Or(
                Box::new(self.expand_prop_calls_in(*a, path)?),
                Box::new(self.expand_prop_calls_in(*b, path)?),
            ),
            Prop::All(x, b) => Prop::All(x, Box::new(self.expand_prop_calls_in(*b, path)?)),
            Prop::AllTy(x, t, b) => {
                Prop::AllTy(x, t, Box::new(self.expand_prop_calls_in(*b, path)?))
            }
            Prop::Exists(x, b) => {
                Prop::Exists(x, Box::new(self.expand_prop_calls_in(*b, path)?))
            }
            Prop::False => Prop::False,
        })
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

    /// Every proposition-valued definition, in the order they were registered.
    pub fn propositions(&self) -> &[PropDef] {
        &self.props
    }

    /// Every name must expand to a body without names, so the call graph has to
    /// be acyclic. `f | x | g(x)` and `g | x | f(x)` is refused here, not at
    /// expansion time where it would only show up as a stack overflow.
    fn check_acyclic(&self) -> Result<(), String> {
        // 0 = unvisited, 1 = on the path, 2 = done
        let mut mark: Vec<u8> = vec![0; self.defs.len()];
        fn visit<'a>(
            t: &'a Defs,
            i: usize,
            mark: &mut Vec<u8>,
            path: &mut Vec<&'a str>,
        ) -> Result<(), String> {
            match mark[i] {
                2 => return Ok(()),
                1 => {
                    path.push(t.defs[i].name.as_str());
                    return Err(format!(
                        "these definitions call each other in a circle: {}",
                        path.join(" -> ")
                    ));
                }
                _ => {}
            }
            mark[i] = 1;
            path.push(t.defs[i].name.as_str());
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
            Term::Neg(a) => Ok(Term::Neg(Box::new(self.expand(a)?))),
            Term::Sub(a, b) => Ok(Term::Sub(Box::new(self.expand(a)?), Box::new(self.expand(b)?))),
            Term::Lam(n, a) => Ok(Term::Lam(*n, Box::new(self.expand(a)?))),
            _ if add_parts(e).is_some() => { let (a, c) = add_parts(e).unwrap(); Ok(Term::add(self.expand(a)?, self.expand(c)?)) },
            _ if mul_parts(e).is_some() => { let (a, c) = mul_parts(e).unwrap(); Ok(Term::mul(self.expand(a)?, self.expand(c)?)) },
            _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); Ok(Term::apply(self.expand(f)?, args.iter().map(|a| self.expand(a)).collect::<Result<Vec<Term>, String>>()?)) },
            // A name that is not a definition is a constructor or a declared
            // function, and there is nothing to unfold: it expands to itself with its
            // arguments expanded. A name that IS a definition falls through to the
            // `Term::App` arm below, which is the one that unfolds it. The guard used
            // to catch every name-headed application, so the arm below was unreachable
            // and a definition call came back as itself - a definition nobody could
            // expand is a name the kernel refuses, and the refusal named the call and
            // not this match.
            _ if sym_parts(e).is_some() && self.get(sym_parts(e).unwrap().0).is_none() => {
                let (f, args) = sym_parts(e).unwrap();
                Ok(Term::sym(f, args.iter().map(|a| self.expand(a)).collect::<Result<_, _>>()?))
            },
            Term::App(head, args) => {
                // Only a name can be applied: the head is a declared constructor
                // or a variable standing for a definition.
                let f: &str = match head.as_ref() {
                    Term::Name(n) => n.as_str(),
                    Term::Var(v) => v.as_str(),
                    _ => return Err("a term is applied, and only a name can be".to_string()),
                };
                let def = self
                    .get(f)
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
        // The one copy: this reader is handed a borrow and owes back an owned
        // proposition, and a proposition that names no definition comes back as
        // itself. Everything below the door moves what it was given.
        self.expand_prop_owned(p.clone())
    }

    /// `expand_prop` on a proposition the caller hands over.
    fn expand_prop_owned(&self, p: Prop) -> Result<Prop, String> {
        Ok(match p {
            // The old shapes - `AllOf`, `Le`, `ZEq`, `Pow` - have no arm: they are not
            // variants of this kernel's `Prop`, so there is nothing to match. A
            // definition is a name bound to what it declares, and expanding one never
            // needed to know which of them it would have been.
            Prop::Eq(a, c) => Prop::Eq(self.expand(&a)?, self.expand(&c)?),
            Prop::Call(name, args) => {
                let mut out = Vec::new();
                for a in args {
                    out.push(self.expand(&a)?);
                }
                Prop::Call(name, out)
            }
            Prop::Or(p, q) => Prop::Or(
                Box::new(self.expand_prop_owned(*p)?),
                Box::new(self.expand_prop_owned(*q)?),
            ),
            Prop::And(p, q) => Prop::And(
                Box::new(self.expand_prop_owned(*p)?),
                Box::new(self.expand_prop_owned(*q)?),
            ),
            Prop::False => Prop::False,
            Prop::Imp(p, q) => Prop::Imp(
                Box::new(self.expand_prop_owned(*p)?),
                Box::new(self.expand_prop_owned(*q)?),
            ),
            Prop::All(x, body) => Prop::All(x, Box::new(self.expand_prop_owned(*body)?)),
            Prop::AllTy(x, t, body) => {
                Prop::AllTy(x, t, Box::new(self.expand_prop_owned(*body)?))
            }
            Prop::Exists(x, body) => Prop::Exists(x, Box::new(self.expand_prop_owned(*body)?)),
        })
    }

    /// Parse a term written with names and return what it means.
    pub fn term(&self, s: &str) -> Result<Term, String> {
        let e = chain::term_of(s)?;
        self.expand(&e)
    }

}

/// Every definition name a proposition mentions.
fn called_in_prop(p: &Prop) -> Vec<&str> {
    let mut out = Vec::new();
    fn go<'a>(p: &'a Prop, out: &mut Vec<&'a str>) {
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
            Prop::AllTy(_, _, body) => go(body, out),
            Prop::Call(name, args) => {
                out.push(name.as_str());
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
fn free_outside<'a>(e: &'a Term, params: &[String]) -> Option<&'a str> {
    fn go<'a>(e: &'a Term, params: &[String], bound: &mut Vec<&'a str>) -> Option<&'a str> {
        match e {
            // A declared constructor is not a free variable.
            Term::Name(_) => { sigha_base::law!(catchall); None },
            Term::Var(v) => {
                if params.iter().any(|p| p.as_str() == v.as_str()) || bound.contains(&v.as_str()) {
                    None
                } else {
                    Some(v.as_str())
                }
            }
            Term::Lit(_) => { sigha_base::law!(catchall); None },
            Term::Succ(a) => go(a, params, bound),
            Term::Neg(a) => go(a, params, bound),
            Term::Sub(a, b) => go(a, params, bound).or_else(|| go(b, params, bound)),
            Term::Lam(n, a) => {
                // The binder is bound inside its body, so it is not free there. The
                // stack holds borrows of the binders on the way down: a list of owned
                // names would have been a copy of what the terms already say.
                bound.push(n.as_str());
                let out = go(a, params, bound);
                bound.pop();
                out
            }
            _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, c) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); go(a, params, bound).or_else(|| go(c, params, bound)) },
            // The head is walked as well: a head that is a variable can be free.
            Term::App(head, args) => {
                go(head, params, bound).or_else(|| args.iter().find_map(|a| go(a, params, bound)))
            }
        }
    }
    go(e, params, &mut Vec::new())
}

/// Every definition name the term calls, in the order they appear.
fn called(e: &Term) -> Vec<&str> {
    let mut out = Vec::new();
    fn go<'a>(e: &'a Term, out: &mut Vec<&'a str>) {
        match e {
            Term::Var(_) | Term::Lit(_) | Term::Name(_) => {}
            Term::Succ(a) => go(a, out),
            Term::Neg(a) => go(a, out),
            Term::Sub(a, b) => { go(a, out); go(b, out) }
            Term::Lam(_, a) => go(a, out),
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
                    Term::Name(n) | Term::Var(n) => out.push(n.as_str()),
                    other => go(other, out),
                }
                for a in args {
                    go(a, out);
                }
            }
        }
    }
    go(e, &mut out);
    out
}

/// `DivMod(a, k, q, r, w)`: `a = q*k + r` together with `S(r) + w = k`.
///
/// A definition and not a rule of the kernel: division with remainder is the
/// conjunction of its two equations, and `divmod_intro`, `divmod_eq` and
/// `divmod_lt` below are `and_intro` and the two eliminations. The five
/// arguments stay in the same order, so a statement written against the old
/// relation reads the same way - `show` printed it as the conjunction already.
pub fn divmod(a: &Term, k: &Term, q: &Term, r: &Term, w: &Term) -> Prop {
    // The one builder here that takes terms and not names: `artifact` asks it about a
    // `DivMod` whose quotient and remainder are already terms, and a term the two
    // equations both name has to be written twice in the body that is handed back.
    Prop::And(
        Box::new(Prop::Eq(a.clone(), (q.clone() * k.clone()) + r.clone())),
        Box::new(Prop::Eq(Term::Succ(Box::new(r.clone())) + w.clone(), k.clone())),
    )
}

/// `In(a, b, k)`: `k` sits in the interval from `a` up to `b`, and both ends are
/// written witnesses: `a + i = k` says `k` is at or above `a`, and `k + j = b`
/// says `k` is at or below `b`. No comparison appears, which is the shape every
/// statement in this tree takes.
pub fn in_interval(a: &str, b: &str, k: &str) -> Prop {
    let t = Term::var;
    Prop::And(
        Box::new(Prop::Exists(intern("i"),
            Box::new(Prop::Eq(Term::add(t(a), Term::var("i")), t(k))),
        )),
        Box::new(Prop::Exists(intern("j"),
            Box::new(Prop::Eq(Term::add(t(k), Term::var("j")), t(b))),
        )),
    )
}

/// `SumOf(a, n, s)`: the sum `a + (a+1) + ... + (a+n)` is `s`, written DOUBLED
/// so that no division appears: `2*s = 2*(n+1)*a + n*(n+1)`. The two recursion
/// clauses are theorems over this body, not clauses of a definition, because a
/// definition here is one proposition and has no second clause.
pub fn sum_of(a: &str, n: &str, s: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(
        Term::lit(2) * t(s),
        Term::lit(2) * (Term::succ(t(n)) * t(a)) + (t(n) * Term::succ(t(n))),
    )
}

/// `ProdOf(a, n, s)`: the product `a * (a+1) * ... * (a+n-1)` is `s`.
///
/// THE PRODUCT HAS NO CLOSED FORM AND `SumOf` DOES, and that is the whole
/// difference between the two rows: the sum is one proposition over the numerals,
/// the product is the clause table `prod` in the kernel's environment, and this row
/// names the term that table defines. THE COUNT IS n AND NOT n+1: `SumOf` sums the
/// term at `n` and this does not, because `Fact` needs n factors and the term
/// language has no truncated subtraction to write `n-1` with. `prod(a, 0)` is one,
/// which is the empty product and not a special case.
pub fn prod_of(a: &str, n: &str, s: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(s), Term::call("prod", vec![t(a), t(n)]))
}

/// `Fact(n, s)`: `s` is `n!`, which is `ProdOf(1, n, s)` - the product of the first
/// `n` numbers, and one at zero because the product is empty there.
pub fn fact(n: &str, s: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(s), Term::call("prod", vec![Term::lit(1), t(n)]))
}

/// `Dvd(d, n)`: `d` divides `n`, as `exists q. d*q = n`.
pub fn dvd(d: &str, n: &str) -> Prop {
    let t = Term::var;
    Prop::Exists(intern("q"),
        Box::new(Prop::Eq(t(d) * Term::var("q"), t(n))),
    )
}

/// `Gcd(d, a, b)`: `d` is the greatest common divisor of `a` and `b`.
///
/// Three conjuncts and no quantifier over `d`: `d` divides both, and every `e`
/// that divides both divides no more than `d`. The bound on `e` is written as the
/// equation `e + w = d`, the same shape `Le` has, because this surface carries a
/// comparison as a written witness rather than as a relation.
///
/// `d` is a parameter and not a binder inside the body so that a statement can
/// name the divisor it is about: uniqueness (`Gcd(d, a, b)` and `Gcd(d', a, b)`
/// give `d = d'`) and every theorem about a named gcd are statements about `d`,
/// and an `exists` inside the definition would have to be opened again at each
/// one. Existence is the theorem `gcd_exists`, stated as `exists d. Gcd(d, a, b)`.
///
/// What this does not say: nothing at `a = b = 0`. Every `e` divides zero, so no
/// `d` is greatest there and the relation is false at that pair, which is why the
/// existence theorem carries `a > 0 \/ b > 0`.
pub fn gcd(d: &str, a: &str, b: &str) -> Prop {
    let t = Term::var;
    let divides = |e: &str| Prop::And(Box::new(dvd(e, a)), Box::new(dvd(e, b)));
    Prop::And(
        Box::new(divides(d)),
        Box::new(Prop::All(intern("e"),
            Box::new(Prop::Imp(
                Box::new(divides("e")),
                Box::new(Prop::Exists(intern("w"),
                    Box::new(Prop::Eq(Term::var("e") + Term::var("w"), t(d))),
                )),
            )),
        )),
    )
}

/// `PrimeNat(p)`: `p` is at least two and every divisor of `p` is `1` or `p`.
///
/// The `forall` is OUTERMOST because the surface refuses a `forall` as a conjunct
/// (`Goal("missing `)`")`), and `Dvd` stays an existential inside the arrow's
/// premise because the divisor relation is not a term. The body is the shape
/// `two_is_prime` was hand-written in, with `p` for `2` and `d` and `q` bound here
/// instead of hoisted.
pub fn prime_nat(p: &str) -> Prop {
    let t = Term::var;
    Prop::All(intern("d"),
        Box::new(Prop::And(
            Box::new(Prop::Exists(intern("k"),
                Box::new(Prop::Eq(Term::lit(2) + Term::var("k"), t(p))),
            )),
            Box::new(Prop::Imp(
                Box::new(dvd("d", p)),
                Box::new(Prop::Or(
                    Box::new(Prop::Eq(Term::var("d"), Term::lit(1))),
                    Box::new(Prop::Eq(Term::var("d"), t(p))),
                )),
            )),
        )),
    )
}

/// `lt(a, b, k)` is `a < b`: `S(a) + k = b`.
///
/// The same proposition the tree wrote by hand as a `Le` with a witness -
/// `eisenstein::three_lt_four` at `eisenstein.rs:653` is one place - with a name.
pub fn lt(a: &str, b: &str, k: &str) -> Prop {
    let t = Term::var;
    // `S a <= b (witness k)` is the equation `S a + k = b`. The witness is
    // written, so the statement is the equation and not the existential.
    Prop::Eq(Term::add(Term::succ(t(a)), t(k)), t(b))
}

/// `NormNat(a, b, k, n)`: `k` is the distance between `a` and `b`, and `n` is
/// `a² − ab + b²` written without a subtraction.
///
/// The distance is one of the two directions, `b + k = a` or `a + k = b`, and the
/// value is `k*k + a*b`, which is `(a − b)² + ab` with the difference standing in
/// as the witness. At `a = b` both directions hold at `k = 0` and both give the
/// same value, which is what `norm_nat_unique` turns into one value per pair.
pub fn norm_nat(a: &str, b: &str, k: &str, n: &str) -> Prop {
    Prop::And(Box::new(apart(a, b, k)), Box::new(value(a, b, k, n)))
}

/// `NormZ(a1, b1, a2, b2, n)`: the norm of the point `(a1 - b1, a2 - b2)`, with the
/// subtraction carried as a pair of naturals rather than as a negative number.
///
/// `x = a1 - b1` and `y = a2 - b2`, and the value is `x*x - x*y + y*y`. Expanded,
/// the positive terms are `a1*a1 + b1*b1 + a2*a2 + b2*b2 + a1*b2 + b1*a2` and the
/// negative ones are `2*a1*b1 + a1*a2 + b1*b2 + 2*a2*b2`, so the value is written
/// the way this tree writes every value it cannot name as a term: one equation
/// between two sums of naturals, `n + negative = positive`. A pair `(a, b)` is the
/// signed coordinate `a - b`, which is the shape the integers already have here,
/// and the two coordinates are a pair of pairs.
pub fn norm_z(a1: &str, b1: &str, a2: &str, b2: &str, n: &str) -> Prop {
    let t = Term::var;
    let positive = (t(a1) * t(a1))
        + (t(b1) * t(b1))
        + ((t(a2) * t(a2)) + (t(b2) * t(b2)))
        + ((t(a1) * t(b2)) + (t(b1) * t(a2)));
    let negative = (Term::lit(2) * (t(a1) * t(b1)))
        + ((t(a1) * t(a2)) + (t(b1) * t(b2)))
        + (Term::lit(2) * (t(a2) * t(b2)));
    Prop::Eq(t(n) + negative, positive)
}

/// `EisMul(a, c, x)`: the product of the two signed pairs `a` and `c` is `x`.
///
/// A NAME FOR THE TWO EQUATIONS `signed_pair_product` ALREADY STATES, and not a
/// new capability: the coordinates of the product are written the same way that
/// entry writes them, one equation per coordinate, `positive + x` against
/// `negative + x`. Nothing here computes; a caller that needs the product opens
/// the relation's two equations.
///
/// What it does not say: it is not a function. The surface has no functions, so
/// the product is a relation with the result as a parameter, and every use that
/// wants the result names it.
pub fn eis_mul(a: [&str; 4], c: [&str; 4], x: [&str; 4]) -> Prop {
    let t = Term::var;
    let real = Prop::Eq(
        t(x[0])
            + (t(a[0]) * t(c[1]) + t(a[1]) * t(c[0]) + t(a[2]) * t(c[2]) + t(a[3]) * t(c[3])),
        (t(a[0]) * t(c[0]) + t(a[1]) * t(c[1]) + t(a[2]) * t(c[3]) + t(a[3]) * t(c[2]))
            + t(x[1]),
    );
    let omega = Prop::Eq(
        t(x[2])
            + (t(a[0]) * t(c[3])
                + t(a[1]) * t(c[2])
                + t(a[2]) * t(c[1])
                + t(a[3]) * t(c[0])
                + t(a[2]) * t(c[2])
                + t(a[3]) * t(c[3])),
        (t(a[0]) * t(c[2])
            + t(a[1]) * t(c[3])
            + t(a[2]) * t(c[0])
            + t(a[3]) * t(c[1])
            + t(a[2]) * t(c[3])
            + t(a[3]) * t(c[2]))
            + t(x[3]),
    );
    Prop::And(Box::new(real), Box::new(omega))
}

/// `DvdEis(d, a)`: the pair `d` divides the pair `a`.
///
/// The quotient is four coordinates the relation does not name, which is the same
/// shape `Dvd` has on the naturals: `exists q. d*q = a`, with the product written
/// by [`eis_mul`] because it is a relation and not a term.
pub fn dvd_eis(d: [&str; 4], a: [&str; 4]) -> Prop {
    let q = ["q1p", "q1m", "q2p", "q2m"];
    Prop::Exists(intern("q1p"),
        Box::new(Prop::Exists(intern("q1m"),
            Box::new(Prop::Exists(intern("q2p"),
                Box::new(Prop::Exists(intern("q2m"),
                    Box::new(eis_mul(d, q, a)),
                )),
            )),
        )),
    )
}

/// `GcdEis(d, a, b)`: `d` is a greatest common divisor of the pairs `a` and `b`.
///
/// THE GREATEST IS BY NORM AND NOT BY AN EQUATION, and that is the one place this
/// differs from `Gcd` on the naturals. There `e + w = d` says `e` is no larger
/// than `d`, because a natural is its own size. Here the divisor is defined only
/// up to a unit - `d`, `omega*d` and `omega^2*d` all divide the same pairs and are
/// all as great - so an equation would pick one of the three and be false of the
/// other two. The order that is invariant is the norm: `ne <= nd`.
///
/// The comparison is `exists k. ne + k = nd`, which is `Le`, so the statement
/// stays in the positive fragment and no negation appears.
pub fn gcd_eis(d: [&str; 4], a: [&str; 4], b: [&str; 4]) -> Prop {
    let e = ["e1p", "e1m", "e2p", "e2m"];
    let greatest = Prop::All(intern("e1p"),
        Box::new(Prop::All(intern("e1m"),
            Box::new(Prop::All(intern("e2p"),
                Box::new(Prop::All(intern("e2m"),
                    Box::new(Prop::Imp(
                        Box::new(dvd_eis(e, a)),
                        Box::new(Prop::Imp(
                            Box::new(dvd_eis(e, b)),
                            Box::new(Prop::Exists(intern("ne"),
                                Box::new(Prop::Exists(intern("nd"),
                                    Box::new(Prop::And(
                                        Box::new(norm_z(e[0], e[1], e[2], e[3], "ne")),
                                        Box::new(Prop::And(
                                            Box::new(norm_z(d[0], d[1], d[2], d[3], "nd")),
                                            Box::new(le(Term::var("ne"), Term::var("nd"))),
                                        )),
                                    )),
                                )),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    );
    Prop::And(
        Box::new(dvd_eis(d, a)),
        Box::new(Prop::And(Box::new(dvd_eis(d, b)), Box::new(greatest))),
    )
}

/// `GcdEisDiv(d, a, b)`: `d` divides both pairs and every common divisor divides `d`.
///
/// This is the divisibility-greatest form, and it is the one the UFD chain consumes:
/// Euclid's lemma needs exactly two facts about a gcd - that it divides both, and
/// that every common divisor divides it - because `g = a*s + b*t` turns `p | a*b`
/// and `p | a` into `p | b`. A norm comparison buys nothing there.
///
/// [`gcd_eis`] states the other form, greatest by norm, and its doc comment records
/// why the norm is the invariant: `d`, `omega*d` and `omega^2*d` all divide the same
/// pairs and are all as great, so no equation can pick one of the three. That is also
/// why this form has to be a second definition rather than a rewriting of that one -
/// neither is stronger, they are different statements about the same object, and the
/// divisibility form is the one that survives the three associates without choosing.
///
/// It is true at the zero pair with `d = 0`, and that is the reason a statement over
/// it needs no exclusion. The two forms part company exactly there: the order form's
/// third conjunct `e <= d` becomes FALSE at `d = 0`, because `e | 0` holds for every
/// `e` while `e <= 0` holds only at `e = 0`, so `(0, 0)` has no greatest common divisor
/// in that form at all - which is what `gcd_exists`'s exclusion premise is for. This
/// form's third conjunct `c | d` becomes VACUOUS at `d = 0`, because `c | 0` is true for
/// every `c`, so the implication holds for every `c` without choosing anything.
pub fn gcd_eis_div(d: [&str; 4], a: [&str; 4], b: [&str; 4]) -> Prop {
    let c = ["c1p", "c1m", "c2p", "c2m"];
    Prop::And(
        Box::new(dvd_eis(d, a)),
        Box::new(Prop::And(
            Box::new(dvd_eis(d, b)),
            Box::new(Prop::All(intern("c1p"),
                Box::new(Prop::All(intern("c1m"),
                    Box::new(Prop::All(intern("c2p"),
                        Box::new(Prop::All(intern("c2m"),
                            Box::new(Prop::Imp(
                                Box::new(Prop::And(
                                    Box::new(dvd_eis(c, a)),
                                    Box::new(dvd_eis(c, b)),
                                )),
                                Box::new(dvd_eis(c, d)),
                            )),
                        )),
                    )),
                )),
            )),
        )),
    )
}

/// `EisMulZ(a1, a2, c1, c2, x1, x2)`: the product of the two integer points
/// `(a1, a2)` and `(c1, c2)` is the integer point `(x1, x2)`.
///
/// The pair is the coordinate itself and not a difference of two naturals, which
/// is what `EisMul` takes: there each coordinate is `p - m` and the product is
/// written between parts. Here the ring is `Z[omega]` with `omega^2 = -omega - 1`,
/// so the two coordinates of the product are
/// `x1 = a1*c1 - a2*c2` and `x2 = a1*c2 + a2*c1 - a2*c2`, and each is one
/// equation the caller can substitute. Nothing computes: the result is a
/// parameter, the same way `EisMul`'s is.
pub fn eis_mul_z(a1: &str, a2: &str, c1: &str, c2: &str, x1: &str, x2: &str) -> Prop {
    let t = Term::var;
    let real = Prop::Eq(
        t(x1),
        (t(a1) * t(c1)) + Term::Neg(Box::new(t(a2) * t(c2))),
    );
    let omega = Prop::Eq(
        t(x2),
        ((t(a1) * t(c2)) + (t(a2) * t(c1))) + Term::Neg(Box::new(t(a2) * t(c2))),
    );
    Prop::And(Box::new(real), Box::new(omega))
}

/// `DvdEisZ(d1, d2, a1, a2)`: the point `d` divides the point `a`.
///
/// `exists q1 q2. EisMulZ(d, q, a)`, which is the same shape `Dvd` has on the
/// naturals and the same shape `DvdEis` has on the parts.
pub fn dvd_eis_z(d1: &str, d2: &str, a1: &str, a2: &str) -> Prop {
    Prop::Exists(intern("q1"),
        Box::new(Prop::Exists(intern("q2"),
            Box::new(eis_mul_z(d1, d2, "q1", "q2", a1, a2)),
        )),
    )
}

/// `GcdEisDivZ(d1, d2, a1, a2, b1, b2)`: `d` is a greatest common divisor of the
/// two points `a` and `b`.
///
/// The greatest is by divisibility and not by norm: every common divisor of `a`
/// and `b` divides `d`. That is the shape `Gcd` has on the naturals, and it is
/// the one a gcd step needs, because the step's work is carrying `d | a` and
/// `d | b` across `b = q*a + r`.
pub fn gcd_eis_div_z(
    d1: &str,
    d2: &str,
    a1: &str,
    a2: &str,
    b1: &str,
    b2: &str,
) -> Prop {
    Prop::And(
        Box::new(dvd_eis_z(d1, d2, a1, a2)),
        Box::new(Prop::And(
            Box::new(dvd_eis_z(d1, d2, b1, b2)),
            Box::new(Prop::All(intern("e1"),
                Box::new(Prop::All(intern("e2"),
                    Box::new(Prop::Imp(
                        Box::new(Prop::And(
                            Box::new(dvd_eis_z("e1", "e2", a1, a2)),
                            Box::new(dvd_eis_z("e1", "e2", b1, b2)),
                        )),
                        Box::new(dvd_eis_z("e1", "e2", d1, d2)),
                    )),
                )),
            )),
        )),
    )
}

/// `WedgeV(a1, a2, b1, b2, v)`: the wedge of the two integer points `(a1, a2)` and
/// `(b1, b2)` is `v`, with `v = a1*b2 - a2*b1`.
///
/// THE VALUE IS SOLVED FOR, and that is the whole design. Written as a pair of parts
/// (`v + a2*b1 = a1*b2 + n`, the shape `Det2` has) the three laws cannot be proved: each is a
/// rearrangement of the defining equation, and no tactic in the tree moves a term across an
/// equation in the orientation the rearranged form needs. Written with the value alone on the
/// left, `subst v = ...` applies directly and all three laws are polynomial identities.
/// Measured on the pair form: antisymmetry refused at `subst`. On this form: antisymmetry 6/13,
/// `a /\ a = 0` 3/7, bilinearity 8/15.
///
/// This is a definition and not an axiom: the laws are theorems about the coordinate formula,
/// proved once and cited downstream, so Cramer does not re-expand the determinant each time.
pub fn wedge_v(a1: &str, a2: &str, b1: &str, b2: &str, v: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(
        t(v),
        (t(a1) * t(b2)) + Term::Neg(Box::new(t(a2) * t(b1))),
    )
}

/// `Composite(n)`: `n` is a product of two numbers greater than one.
///
/// The two factors are existentials, and each bound is `S(1) <= a` - `1 < a`
/// written as `2 <= a`, which is the only order this surface has. The product is
/// the equation `n = a*b` and not a term, so the definition states what `n` is
/// without naming a factor as a function of `n`.
pub fn composite(n: &str) -> Prop {
    let t = Term::var;
    let two = || Term::succ(Term::lit(1));
    Prop::Exists(intern("a"),
        Box::new(Prop::Exists(intern("b"),
            Box::new(Prop::And(
                Box::new(le(two(), t("a"))),
                Box::new(Prop::And(
                    Box::new(le(two(), t("b"))),
                    Box::new(Prop::Eq(t(n), t("a") * t("b"))),
                )),
            )),
        )),
    )
}

/// `b + k = a or a + k = b`: `k` is the distance between the two coordinates.
fn apart(a: &str, b: &str, k: &str) -> Prop {
    let t = Term::var;
    Prop::Or(
        Box::new(Prop::Eq(t(b) + t(k), t(a))),
        Box::new(Prop::Eq(t(a) + t(k), t(b))),
    )
}

/// `n = k*k + a*b`: the value half of the relation.
fn value(a: &str, b: &str, k: &str, n: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(n), (t(k) * t(k)) + (t(a) * t(b)))
}


/// `Det2(a, b, c, d, p, n)`: the determinant of the 2x2 `[[a, b], [c, d]]` as the
/// pair `(p, n)`.
///
/// `p` is the positive part `a*d` and `n` is the negative part `b*c`, which is the
/// one signed shape this tree gives a value it cannot write as a term: `p - n` is
/// `a*d - b*c`, and a subtraction is never a term here. The two rows name the parts
/// instead of relating them by a difference, so a proof can substitute `p` and `n`
/// away and be left with the polynomial - which is what the multiplicativity entry
/// does, and what a difference `p + b*c = a*d + n` would not let it do.
pub fn det2(a: &str, b: &str, c: &str, d: &str, p: &str, n: &str) -> Prop {
    let t = Term::var;
    conj(vec![
        Prop::Eq(t(p), t(a) * t(d)),
        Prop::Eq(t(n), t(b) * t(c)),
    ])
}

/// `Det3(a, b, c, d, e, f, g, h, i, p, n)`: the determinant of the 3x3 as a pair.
///
/// The six terms of the permutation sum, three with a plus and three with a minus:
/// `p` is `a*e*i + b*f*g + c*d*h` and `n` is `c*e*g + b*d*i + a*f*h`. The three
/// positives are the even permutations `(1,2,3)`, `(2,3,1)`, `(3,1,2)` and the three
/// negatives are the odd ones `(3,2,1)`, `(2,1,3)`, `(1,3,2)`, written out rather
/// than indexed because the surface has no lists and `n` is fixed.
pub fn det3(m: [&str; 9], p: &str, n: &str) -> Prop {
    let t = Term::var;
    let [a, b, c, d, e, f, g, h, i] = m;
    let positive = (t(a) * t(e) * t(i)) + (t(b) * t(f) * t(g)) + (t(c) * t(d) * t(h));
    let negative = (t(c) * t(e) * t(g)) + (t(b) * t(d) * t(i)) + (t(a) * t(f) * t(h));
    conj(vec![Prop::Eq(t(p), positive), Prop::Eq(t(n), negative)])
}

/// `IsRho2(r, a, b, c)`: the covering radius squared of the binary form `[a, b, c]`
/// in the positive reduced spelling `0 <= b <= a <= c`, as a relation and not as a
/// value.
///
/// THE DOMAIN IS PART OF THE CLAIM, AND IT IS NOT `|b| <= a <= c`. Measured on 356
/// reduced forms, with the covering radius taken as the largest circumradius over
/// the lattice's own Delaunay triangles and not from this equation: it holds at all
/// 156 forms with `b > 0` and all 44 with `b = 0`, and it FAILS at all 156 with
/// `b < 0` - at `[1, -1, 1]`, which is Z[w] in its own basis, `rho^2 = 1/3` while
/// the right-hand side reads `1*1*3 = 3`. It also fails outside `b <= a`: `[1, 3, 3]`
/// has `b > a` and the equation claims `r = 1` where the covering radius squared is
/// `1/3`, which is 15 of the 55 non-reduced forms with `b >= 0` measured.
///
/// WHY, AND WHAT THE OTHER SPELLINGS ARE: `0, u, v` is the Delaunay triangle only
/// when `b >= 0`, and it is a Delaunay triangle at all only when `b <= a` (it is
/// acute exactly then, and its circumcircle is empty exactly then - measured on all
/// 442 reduced triples and broken on the non-reduced ones). At `b < 0` the Delaunay
/// triangle is `0, u, u+v` and the right-hand side is `a*c*(a+b+c)`, which is
/// `a*c*(a+c-|b|)`; the absolute value is not a term here, so the `b < 0` case has
/// no spelling in these four letters at all. It does have one in the triangle's
/// squared sides: with `z` the squared third side - `z = a+c-b` for `b > 0`,
/// `z = a+c` for `b = 0`, `z = a+c+b` for `b < 0` - the sentence is `r*D = a*c*z`
/// with `D = 4*a*c - (a+c-z)^2` in all three, and the square is what removes the
/// sign.
///
/// `r*(4*a*c - b*b) = a*c*(a+c-b)` is the law's own sentence with `rho^2` on the
/// left and multiplied out, so it needs no division and no symbol the term language
/// does not have. It is NOTATION for that equation: it adds no rule, the kernel
/// never sees the name, and it cannot make anything true that the equation does not
/// already say.
///
/// WHAT IT DOES NOT BUY: `4*a*c - b*b = k*c*(a+c-b)` with `k*rho^2 = a` is not
/// derivable from it. That step needs multiplicative cancellation - from `a > 0`
/// and `a*x = a*y` conclude `x = y` - and the kernel has additive cancellation and
/// no multiplicative one, so the law stays a statement about the numbers a proof
/// already holds and not a theorem about `rho^2` as a name.
pub fn is_rho2(r: &str, a: &str, b: &str, c: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(
        t(r) * ((Term::Lit(4) * t(a) * t(c)) + Term::Neg(Box::new(t(b) * t(b)))),
        t(a) * t(c) * (t(a) + t(c) + Term::Neg(Box::new(t(b)))),
    )
}

/// `IsKcz(k, a, c, z)`: the dimension-law ratio read off a Delaunay triangle's
/// squared sides, with the triangle's third side `z` as a variable and no `b`
/// anywhere in the statement.
///
/// `k*c*z = 4*a*c - (a+c-z)^2`, together with `z <= a+c`. The square is what
/// removes the sign: `a+c-z` is `b` for `b >= 0` and `-b` for `b < 0`, and its
/// square is `b*b` either way, so one identity covers both signs and only the
/// spelling of `z` changes - `z = a+c-b` for `b > 0` (the `u-v` side), `z = a+c`
/// for `b = 0`, `z = a+c+b` for `b < 0` (the `u+v` side). `4*a*c - (a+c-z)^2` is
/// the form's `4*a*c - b*b`, the discriminant `D`, at every one of the three.
///
/// THE DOMAIN IS A CONJUNCT AND NOT A NOTE, because `z <= a+c` is exactly the
/// condition that the triple is a non-obtuse triangle, which is exactly the
/// condition that it is a Delaunay triangle of some lattice: measured, all 442
/// reduced triples have `0, u, v` acute with an empty circumcircle, and a triple
/// with `z > a+c` has its circumcentre outside itself and is never Delaunay. The
/// other two conditions - `a <= c <= z` - are the naming convention of the three
/// sides and are not written here.
///
/// WHAT IT DOES NOT BUY: `k = lambda1^2/rho^2`. The identity is arithmetic in
/// `(a, c, z)` and `k`; it says nothing about the covering radius, because
/// `rho` is a maximum over Delaunay cells and `lambda1` a minimum over the
/// lattice, and neither is a term in this language. The entries that use this
/// name carry `a = lambda1^2` as a hypothesis they never spend, so a reader sees
/// what is assumed instead of reading it into the identity.
pub fn is_kcz(k: &str, a: &str, c: &str, z: &str) -> Prop {
    let t = Term::var;
    let b = || t(a) + t(c) + Term::Neg(Box::new(t(z)));
    conj(vec![
        le(t(z), t(a) + t(c)),
        Prop::Eq(
            t(k) * t(c) * t(z),
            (Term::Lit(4) * t(a) * t(c)) + Term::Neg(Box::new(b() * b())),
        ),
    ])
}

/// `Mul2(a, b, c, d, e, f, g, h, r11, r12, r21, r22)`: the product of two 2x2
/// matrices, entry by entry.
///
/// `[[a, b], [c, d]] * [[e, f], [g, h]] = [[r11, r12], [r21, r22]]`, each `r` named
/// by the sum that makes it. The product is a relation and not a term because the
/// surface has no matrix: a caller that needs the product's entries to be `subst`ed
/// or `rewrite`d needs them as names, and a sum written inline cannot be either.
pub fn mul2(left: [&str; 4], right: [&str; 4], out: [&str; 4]) -> Prop {
    let t = Term::var;
    let [a, b, c, d] = left;
    let [e, f, g, h] = right;
    let [r11, r12, r21, r22] = out;
    conj(vec![
        Prop::Eq(t(r11), t(a) * t(e) + t(b) * t(g)),
        Prop::Eq(t(r12), t(a) * t(f) + t(b) * t(h)),
        Prop::Eq(t(r21), t(c) * t(e) + t(d) * t(g)),
        Prop::Eq(t(r22), t(c) * t(f) + t(d) * t(h)),
    ])
}

/// `Mul3(a..i, j..r, r11..r33)`: the product of two 3x3 matrices, entry by entry.
///
/// The same relation one size up: each entry of the product is the sum of three
/// products, named rather than written, for the reason `Mul2` gives. Nine entries
/// and nine names, which is why the row has twenty-seven parameters and the
/// statement that cites it is long even though nothing in it is hard.
pub fn mul3(left: [&str; 9], right: [&str; 9], out: [&str; 9]) -> Prop {
    let t = Term::var;
    let [a, b, c, d, e, f, g, h, i] = left;
    let [j, k, l, m, n, o, p, q, r] = right;
    let [r11, r12, r13, r21, r22, r23, r31, r32, r33] = out;
    conj(vec![
        Prop::Eq(t(r11), t(a) * t(j) + t(b) * t(m) + t(c) * t(p)),
        Prop::Eq(t(r12), t(a) * t(k) + t(b) * t(n) + t(c) * t(q)),
        Prop::Eq(t(r13), t(a) * t(l) + t(b) * t(o) + t(c) * t(r)),
        Prop::Eq(t(r21), t(d) * t(j) + t(e) * t(m) + t(f) * t(p)),
        Prop::Eq(t(r22), t(d) * t(k) + t(e) * t(n) + t(f) * t(q)),
        Prop::Eq(t(r23), t(d) * t(l) + t(e) * t(o) + t(f) * t(r)),
        Prop::Eq(t(r31), t(g) * t(j) + t(h) * t(m) + t(i) * t(p)),
        Prop::Eq(t(r32), t(g) * t(k) + t(h) * t(n) + t(i) * t(q)),
        Prop::Eq(t(r33), t(g) * t(l) + t(h) * t(o) + t(i) * t(r)),
    ])
}

/// `Adj2(a, b, c, d, p11, n11, p12, n12, p21, n21, p22, n22)`: the adjugate of the
/// 2x2 as four signed pairs.
///
/// `adj([[a, b], [c, d]]) = [[d, -b], [-c, a]]`, and a negative entry is the pair
/// with its parts exchanged: `-b` is `(0, b)`. The cofactors are written out - the
/// entry `(i, j)` is the cofactor at `(j, i)`, which is the transpose that makes
/// `A*adj(A) = det(A)*I` hold rather than `A*C = det*I` at the cofactor matrix.
pub fn adj2(left: [&str; 4], out: [&str; 4]) -> Prop {
    let t = Term::var;
    let [a, b, c, d] = left;
    let [p11, n12, n21, p22] = out;
    conj(vec![
        Prop::Eq(t(p11), t(d)),
        Prop::Eq(t(n12), t(b)),
        Prop::Eq(t(n21), t(c)),
        Prop::Eq(t(p22), t(a)),
    ])
}

/// `Adj3(a..i, p11, n11, ..., p33, n33)`: the adjugate of the 3x3 as nine signed
/// pairs, each a 2x2 determinant with its cofactor sign.
///
/// `adj_ij` is the cofactor at `(j, i)`: the 2x2 minor with the other row and column
/// removed, and the sign `(i+j)` even puts the minor's product first and the odd
/// puts it second. Nothing is subtracted: a negative cofactor is the pair with the
/// two products exchanged.
pub fn adj3(m: [&str; 9], parts: [&str; 18]) -> Prop {
    let t = Term::var;
    let [a, b, c, d, e, f, g, h, i] = m;
    let [p11, n11, p12, n12, p13, n13, p21, n21, p22, n22, p23, n23, p31, n31, p32, n32, p33, n33] = parts;
    conj(vec![
        Prop::Eq(t(p11), t(e) * t(i)),
        Prop::Eq(t(n11), t(f) * t(h)),
        Prop::Eq(t(p12), t(c) * t(h)),
        Prop::Eq(t(n12), t(b) * t(i)),
        Prop::Eq(t(p13), t(b) * t(f)),
        Prop::Eq(t(n13), t(c) * t(e)),
        Prop::Eq(t(p21), t(f) * t(g)),
        Prop::Eq(t(n21), t(d) * t(i)),
        Prop::Eq(t(p22), t(a) * t(i)),
        Prop::Eq(t(n22), t(c) * t(g)),
        Prop::Eq(t(p23), t(c) * t(d)),
        Prop::Eq(t(n23), t(a) * t(f)),
        Prop::Eq(t(p31), t(d) * t(h)),
        Prop::Eq(t(n31), t(e) * t(g)),
        Prop::Eq(t(p32), t(b) * t(g)),
        Prop::Eq(t(n32), t(a) * t(h)),
        Prop::Eq(t(p33), t(a) * t(e)),
        Prop::Eq(t(n33), t(b) * t(d)),
    ])
}

/// `Sq a b` is the equation `b = a * a`.
///
/// A relation and not a function. The definition table holds propositions - the
/// signature is `Vec<(&str, Vec<&str>, Prop)>` - so a square cannot be a term
/// here, and stating it as the equation is what the table can carry. The term
/// form, `sq a := a * a`, would need a term-level expansion in the checker and
/// there is none.
pub fn sq(a: &str, b: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(b), Term::mul(t(a), t(a)))
}

/// `Sub a b c` is the equation `a = b + c`: `c` is what is left of `a` after `b`.
///
/// Stated additively and not as a subtraction. The kernel's `Term::Sub` is a
/// function on the naturals that answers `0` when the second argument is the
/// larger, so a definition written `c = a - b` would carry "`b` is at most `a`" as
/// a side condition on every use, and a use that forgot it would be true for the
/// wrong reason. `a = b + c` says the same thing about the numbers and says
/// nothing about their order: when `b` is larger there is no such `c`, so the
/// statement is false rather than silently zero.
pub fn sub(a: &str, b: &str, c: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(a), Term::add(t(b), t(c)))
}

/// `Neg a b` is the equation `a + b = 0`: `b` is the negative of `a`.
///
/// An equation between naturals, for the reason `Sub` is one: a `Term::Neg` is a
/// sign and not a number - `Lit` never carries one - so a statement that has to
/// write a negative value down writes the pair that sums to zero.
pub fn neg(a: &str, b: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(Term::add(t(a), t(b)), Term::zero())
}

/// `ChSame(a, b, c, d)`: the two channel pairs carry the same number, `a - b = c - d`.
///
/// THE OWNER'S DECISION, 26 December 2026: a number is carried by two channels, a
/// positive one and a negative one, and the pair `(a, b)` IS the number `a - b`.
/// Subtraction is then addition on the other channel and is total - there is no
/// truncation at zero, because a pair never has to name a value that is not there.
/// This row is the representation's equality, and it is stated WITHOUT a subtraction
/// on purpose: `a - b = c - d` holds exactly when `a + d = c + b`, and the second
/// form is an equation between two sums of naturals, which is the only shape this
/// tree can decide. `Sub` says the same thing about ONE value (`a = b + v`, which is
/// this row at `c = v`, `d = 0`) and refuses when the value is negative; this row
/// does not refuse, which is the whole of what the decision buys.
pub fn ch_same(a: &str, b: &str, c: &str, d: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(a) + t(d), t(c) + t(b))
}

/// `ChAdd(a, b, c, d, e, f)`: `(a - b) + (c - d) = e - f`.
///
/// The channels add one per side - the positives with the positives and the
/// negatives with the negatives - and the result is written as the pair `(e, f)`
/// and not as a value, because a value would need a subtraction to name. Expanded,
/// the equation is `(a + c) + f = e + (b + d)`: the right side's negative channel is
/// added to the left, which is the same move `ChSub` makes with the sides crossed.
pub fn ch_add(a: &str, b: &str, c: &str, d: &str, e: &str, f: &str) -> Prop {
    let t = Term::var;
    Prop::Eq((t(a) + t(c)) + t(f), t(e) + (t(b) + t(d)))
}

/// `ChSub(a, b, c, d, e, f)`: `(a - b) - (c - d) = e - f`.
///
/// THE ROW THE DECISION IS ABOUT. Subtracting the pair `(c, d)` is adding the pair
/// `(d, c)` - the second pair with its channels swapped - so the equation is
/// `ChAdd(a, b, d, c, e, f)` written out: `(a + d) + f = e + (b + c)`. Nothing here
/// asks for `c <= d` or for `b <= a`: the four channels are naturals and the
/// equation is satisfiable for every pair of pairs, which is `ch_sub_is_total`.
pub fn ch_sub(a: &str, b: &str, c: &str, d: &str, e: &str, f: &str) -> Prop {
    let t = Term::var;
    Prop::Eq((t(a) + t(d)) + t(f), t(e) + (t(b) + t(c)))
}

/// `ChMul(a, b, c, d, e, f)`: `(a - b) * (c - d) = e - f`.
///
/// The product of two pairs is the pair of the two cross sums: the positive channel
/// is `a*c + b*d` and the negative one is `a*d + b*c`, because a negative times a
/// negative is a positive. Written as one equation, `(a*c + b*d) + f = e + (a*d + b*c)`,
/// so the product never puts a difference inside a product - which is the shape the
/// library recorded as unwritable in `normz_plus_basis` and `eisenstein_signed_norm_multiplicative`.
pub fn ch_mul(a: &str, b: &str, c: &str, d: &str, e: &str, f: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(
        (t(a) * t(c) + t(b) * t(d)) + t(f),
        t(e) + (t(a) * t(d) + t(b) * t(c)),
    )
}

/// `Ord(a, k, d)`: `d` is the multiplicative order of `a` modulo `k` - the least
/// exponent above zero whose power has remainder one.
///
/// THE RANK IS THE ONE PIECE OF THE RESIDUE CALCULUS THAT IS NOT A COMPUTATION: the
/// exponentiation is `divmod_pow_step` and its square, the inverse is Bezout's, and
/// both say what happens at ONE exponent. What tells a prime from a composite is that
/// the units' exponents have a least element, and `divmod_pow_least` already produces
/// that element - it produces it as four conjuncts and no name. This row is the name,
/// and it is the statement the tripartite classification needs to write.
///
/// THE THREE CLAUSES ARE THE DEFINITION AND NOT THREE THEOREMS: `0 < d` (an order is
/// never the empty exponent, which is why the modulus needs room - `divmod_pow_zero`
/// is one at every modulus, so without the bound every order would be zero), the power
/// at `d` has remainder one, and no exponent between zero and `d` has remainder one.
/// The last clause is the whole of the "least" and the one a search cannot state about
/// itself, which is what `divmod_pow_least`'s note records.
///
/// WHAT IT DOES NOT SAY: nothing about existence. A unit has an order because its
/// powers repeat among finitely many remainders, and that is not proved anywhere in
/// this tree - `ord_exists` gives one only from an exponent already known to return
/// one, and the existence for a unit of `Z/n` is Euler's theorem, which needs `phi`
/// and a counting argument this library does not have.
pub fn ord(a: &str, k: &str, d: &str) -> Prop {
    let t = Term::var;
    Prop::And(
        Box::new(Prop::Exists(intern("t"),
            Box::new(Prop::Eq(Term::succ(Term::lit(0)) + Term::var("t"), t(d))))),
        Box::new(ord_tail(a, k, d)),
    )
}

/// `OrdTail(a, k, d)`: the two clauses of [`ord`] that carry the exponent - the power
/// at `d` has remainder one, and nothing below `d` does.
///
/// A SECOND ROW AND NOT A NESTING INSIDE ONE: `and_left` and `and_right` name the
/// conjunction they split, and a conjunction that only exists inside another one has
/// no name to give them - measured, the split refuses with "no hypothesis is the
/// conjunction ..." and prints the body it wanted. Naming the tail is what makes the
/// two clauses reachable, and it is what `ord_is_least` and `ord_power_is_one` are
/// written against.
pub fn ord_tail(a: &str, k: &str, d: &str) -> Prop {
    let t = Term::var;
    let one = || Term::lit(1);
    let power_is_one = |at: &str, q: &str, w: &str| {
        Prop::Exists(intern(q),
            Box::new(Prop::Exists(intern(w),
                Box::new(divmod(
                    &Term::pow(t(a), t(at)),
                    &t(k),
                    &Term::var(q),
                    &one(),
                    &Term::var(w),
                )),
            )),
        )
    };
    let below = |e: &str| {
        Prop::Exists(intern("t1"),
            Box::new(Prop::Eq(Term::succ(t(e)) + Term::var("t1"), t(d))))
    };
    let least = Prop::All(intern("e"),
        Box::new(Prop::Imp(
            Box::new(Prop::Exists(intern("t"),
                Box::new(Prop::Eq(Term::succ(Term::lit(0)) + Term::var("t"), t("e"))))),
            Box::new(Prop::Imp(
                Box::new(below("e")),
                Box::new(Prop::Imp(
                    Box::new(power_is_one("e", "q1", "w1")),
                    Box::new(Prop::False),
                )),
            )),
        )),
    );
    Prop::And(Box::new(power_is_one(d, "q0", "w0")), Box::new(least))
}

/// The conjunction of a list, right-nested.
///
/// The shape a definition with more than one equation has, built in one place so
/// the rows read as a list and not as a tree of `Prop::And`. An empty list is not a
/// case: every row here states at least one equation.
fn conj(mut parts: Vec<Prop>) -> Prop {
    let last = parts.pop().expect("a definition states at least one equation");
    parts.into_iter().rev().fold(last, |rest, part| {
        Prop::And(Box::new(part), Box::new(rest))
    })
}

/// `ExpRep(g, n, v)`: the exponent `n` carried as the value it names, `v = g^n`.
///
/// THE REPRESENTATION IS THE PAIR `(g, n)` READ AS `g^n`, and the third parameter is
/// how a surface without product types writes it down: the pair is the two arguments
/// and the value is the equation. `pow` is already a kernel table - `pow(a, 0) = 1`
/// and `pow(a, S(k)) = pow(a, k) * a` - so the representation adds no recursion and
/// no rule; what it adds is a name a statement can be written at, and every law of
/// the representation is then a law about `pow`. The product in the representation is
/// the sum in the exponent, which is the entry `pow_add`.
pub fn exp_rep(g: &str, n: &str, v: &str) -> Prop {
    Prop::Eq(
        Term::var(v),
        Term::call("pow", vec![Term::var(g), Term::var(n)]),
    )
}

/// The definitions a statement may name, one row each.
///
/// A definition is a function that builds a proposition from names, and this is
/// the table a script reads: `DivMod(a, k, q, r, w)` in a `goal:` line is the
/// conjunction written out, and the kernel never sees the name. One row per
/// definition a statement would want to name, so the row and the builder cannot
/// disagree - the body is the builder applied to the row's own parameters.
///
/// What is not here: a helper that only one module's proof uses, and a builder of
/// a `Term` rather than of a `Prop` (the chain reader's), which a statement names
/// by writing the term.
pub fn table() -> Defs {
    let v = Term::var;
    let mut table = Defs::default();
    // `Le` IS WRITTEN WITH THE FRAMEWORK'S OWN WORD. The row and the name are one
    // line, and the body is the `le` below - it stays a function because four other
    // definitions in this table call it, and a body copied into four rows is four
    // bodies that can drift. The registration is what moved: `insert_prop` refuses a
    // name that is not a name, a parameter repeated, a body that reaches outside its
    // parameters and a definition that mentions itself, and the macro is the door
    // every other definition will come through.
    def!(table, "Le", ["a", "b"] := le(v("a"), v("b")));
    // `ClauseEq(d, l)` is the last factor of the clause gadget: the Skolem bit `d` of a
    // clause's first two literals, times the third literal's complement. Written as a
    // definition and not spelled out at each site because the gadget's statement is read
    // eight times - once per point of `{0,1}^3` - and eight copies of a product is eight
    // places for the third literal to be the wrong one.
    def!(table, "ClauseEq", ["d", "l"] = v("d") * (Term::lit(1) + v("l")));
    // `NormZ` is the norm of a signed point, written as the equation the surface can
    // state: `n + negative = positive`, the two halves spelled out because a
    // subtraction is not a term the kernel reads. The body stays the `norm_z`
    // function for the reason `Le`'s stays: `GcdEisDiv` calls it twice.
    def!(
        table,
        "NormZ",
        ["a1", "b1", "a2", "b2", "n"] := norm_z("a1", "b1", "a2", "b2", "n")
    );
    // `Below(m, n)` is `m < n` in the spelling the strong step uses: `exists k. S m + k
    // = n`. Unlike `Le` and `NormZ` this body has no other caller, so the function that
    // built it is gone and the row is the one place it is written.
    def!(
        table,
        "Below",
        ["m", "n"] := Prop::Exists(intern("k"),
            Box::new(Prop::Eq(Term::succ(v("m")) + Term::var("k"), v("n")))
        )
    );
    // `PowDiff(x, a, n, q)`: `x^n - a^n = q*(x - a)`, written additively because a
    // difference is not a term - `x^n + a*q = a^n + x*q`. The degree is the parameter
    // `n`, so one row is the family at every degree and the theorem is one induction.
    //
    // A NOTE FOR THE PROOF THAT USES IT, because the direct shape does not close and
    // the refusal reads like a broken kernel: `rewrite` finds an equation's left side
    // as a SUBTERM, and the induction hypothesis `x^n + a*q = a^n + x*q` is not a
    // subterm of `x*x^n + a*x*q`. Regroup the goal first - one `have` per spelling,
    // each closed by `identity`, with the hypothesis rewriting the bracket - and join
    // the spellings with `trans`, newest two at a time. `pow_diff_factors` is that
    // script; a direct `identity` at the end refuses with the two sides one polynomial
    // apart and nothing says the grouping was the step that was missing.
    def!(
        table,
        "PowDiff",
        ["x", "a", "n", "q"] := Prop::Eq(
            Term::call("pow", vec![v("x"), v("n")]) + v("a") * v("q"),
            Term::call("pow", vec![v("a"), v("n")]) + v("x") * v("q")
        )
    );
    // `Antideriv(n, f, x)`: `f` is the antiderivative of `x^n` at `x`, as the relation
    // `(n+1)*f = x^(n+1)`. A RELATION AND NOT A FUNCTION, and the reason is not taste:
    // `x^(n+1)` is not divisible by `n+1` at every `x`, so `f = x^(n+1)/(n+1)` is not a
    // natural and the quotient does not exist to be named. Stated this way the
    // statement carries no division, and the theorem that uses it never divides.
    def!(
        table,
        "Antideriv",
        ["n", "f", "x"] := Prop::Eq(
            Term::succ(v("n")) * v("f"),
            Term::call("pow", vec![v("x"), Term::succ(v("n"))])
        )
    );
    // `DualMul(a,b,c,d,e,f,p,q,r)`: the product of two triples is this triple, with the
    // three channels written out. THE TRUNCATION IS IN THIS BODY AND IT IS A CHOICE:
    // the third channel is `a*f + b*e + c*d`, and the term `b*f` is not there. With
    // `eps^3 = 0` the coefficient of `eps^3` vanishes, so `b*f` never reaches the
    // product; that absence is the whole of the nilpotence. Nothing in this tree states
    // it as a sentence - there is no `eps` term, so `eps*eps = 0` is not writable - and
    // a reader who wants to know what the object is reads this row rather than a clause
    // body in the kernel. The triples are not a type: they are three naturals passed as
    // three arguments, because the language has no tuple term.
    def!(
        table,
        "DualMul",
        ["a", "b", "c", "d", "e", "f", "p", "q", "r"] := Prop::And(
            Box::new(Prop::Eq(v("p"), v("a") * v("d"))),
            Box::new(Prop::And(
                Box::new(Prop::Eq(v("q"), v("a") * v("e") + v("b") * v("d"))),
                Box::new(Prop::Eq(
                    v("r"),
                    v("a") * v("f") + v("b") * v("e") + v("c") * v("d")
                ))
            ))
        )
    );
    // `DualAdd`: the same row for the sum, which is the operation `dual3_embedding`
    // checks the embedding against. Written as a relation and not as a function for the
    // reason the triples are not a type: a function returns one term, and this returns
    // three.
    def!(
        table,
        "DualAdd",
        ["a", "b", "c", "d", "e", "f", "p", "q", "r"] := Prop::And(
            Box::new(Prop::Eq(v("p"), v("a") + v("d"))),
            Box::new(Prop::And(
                Box::new(Prop::Eq(v("q"), v("b") + v("e"))),
                Box::new(Prop::Eq(v("r"), v("c") + v("f")))
            ))
        )
    );
    let rows: Vec<(&str, Vec<&str>, Prop)> = vec![
        (
            "DivMod",
            vec!["a", "k", "q", "r", "w"],
            divmod(&v("a"), &v("k"), &v("q"), &v("r"), &v("w")),
        ),
        ("Lt", vec!["a", "b", "k"], lt("a", "b", "k")),
        ("Sq", vec!["a", "b"], sq("a", "b")),
        (
            "Sub",
            vec!["a", "b", "c"],
            sub("a", "b", "c"),
        ),
        ("Neg", vec!["a", "b"], neg("a", "b")),
        (
            "ChSame",
            vec!["a", "b", "c", "d"],
            ch_same("a", "b", "c", "d"),
        ),
        (
            "ChAdd",
            vec!["a", "b", "c", "d", "e", "f"],
            ch_add("a", "b", "c", "d", "e", "f"),
        ),
        (
            "ChSub",
            vec!["a", "b", "c", "d", "e", "f"],
            ch_sub("a", "b", "c", "d", "e", "f"),
        ),
        (
            "Ord",
            vec!["a", "k", "d"],
            ord("a", "k", "d"),
        ),
        (
            "OrdTail",
            vec!["a", "k", "d"],
            ord_tail("a", "k", "d"),
        ),
        (
            "ChMul",
            vec!["a", "b", "c", "d", "e", "f"],
            ch_mul("a", "b", "c", "d", "e", "f"),
        ),
        (
            "ProdOf",
            vec!["a", "n", "s"],
            prod_of("a", "n", "s"),
        ),
        ("Fact", vec!["n", "s"], fact("n", "s")),
        ("Dvd", vec!["d", "n"], dvd("d", "n")),
        (
            "In",
            vec!["a", "b", "k"],
            in_interval("a", "b", "k"),
        ),
        (
            "SumOf",
            vec!["a", "n", "s"],
            sum_of("a", "n", "s"),
        ),
        (
            "Gcd",
            vec!["d", "a", "b"],
            gcd("d", "a", "b"),
        ),
        ("PrimeNat", vec!["p"], prime_nat("p")),
        ("Composite", vec!["n"], composite("n")),
        (
            "Max2",
            vec!["a", "b", "m"],
            max2("a", "b", "m"),
        ),
        (
            "ZeroOrSucc",
            vec!["n"],
            crate::induction::zero_or_succ(&v("n")),
        ),
        (
            "NormNat",
            vec!["a", "b", "k", "n"],
            norm_nat("a", "b", "k", "n"),
        ),
        (
            "EisMul",
            vec![
                "a1p", "a1m", "a2p", "a2m", "c1p", "c1m", "c2p", "c2m", "x1p", "x1m", "x2p",
                "x2m",
            ],
            eis_mul(
                ["a1p", "a1m", "a2p", "a2m"],
                ["c1p", "c1m", "c2p", "c2m"],
                ["x1p", "x1m", "x2p", "x2m"],
            ),
        ),
        (
            "DvdEis",
            vec!["d1p", "d1m", "d2p", "d2m", "a1p", "a1m", "a2p", "a2m"],
            dvd_eis(
                ["d1p", "d1m", "d2p", "d2m"],
                ["a1p", "a1m", "a2p", "a2m"],
            ),
        ),
        (
            "GcdEis",
            vec![
                "d1p", "d1m", "d2p", "d2m", "a1p", "a1m", "a2p", "a2m", "b1p", "b1m", "b2p",
                "b2m",
            ],
            gcd_eis(
                ["d1p", "d1m", "d2p", "d2m"],
                ["a1p", "a1m", "a2p", "a2m"],
                ["b1p", "b1m", "b2p", "b2m"],
            ),
        ),
        (
            "GcdEisDiv",
            vec![
                "d1p", "d1m", "d2p", "d2m", "a1p", "a1m", "a2p", "a2m", "b1p", "b1m", "b2p",
                "b2m",
            ],
            gcd_eis_div(
                ["d1p", "d1m", "d2p", "d2m"],
                ["a1p", "a1m", "a2p", "a2m"],
                ["b1p", "b1m", "b2p", "b2m"],
            ),
        ),
        (
            "EisMulZ",
            vec!["a1", "a2", "c1", "c2", "x1", "x2"],
            eis_mul_z(
                "a1", "a2", "c1", "c2", "x1", "x2",
            ),
        ),
        (
            "DvdEisZ",
            vec!["d1", "d2", "a1", "a2"],
            dvd_eis_z("d1", "d2", "a1", "a2"),
        ),
        (
            "GcdEisDivZ",
            vec!["d1", "d2", "a1", "a2", "b1", "b2"],
            gcd_eis_div_z(
                "d1", "d2", "a1", "a2", "b1", "b2",
            ),
        ),
        (
            "WedgeV",
            vec!["a1", "a2", "b1", "b2", "v"],
            wedge_v("a1", "a2", "b1", "b2", "v"),
        ),
        ("Apart", vec!["a", "b", "k"], apart("a", "b", "k")),
        (
            "Value",
            vec!["a", "b", "k", "n"],
            value("a", "b", "k", "n"),
        ),
        (
            "DoubledArea",
            vec!["b", "h", "A2"],
            doubled_area("b", "h", "A2"),
        ),
        (
            "R1",
            vec!["A", "N", "cx", "r1"],
            r1("A", "N", "cx", "r1"),
        ),
        (
            "R2",
            vec!["B", "N", "cy", "r2"],
            r2("B", "N", "cy", "r2"),
        ),
        (
            "Det2",
            vec!["a", "b", "c", "d", "p", "n"],
            det2("a", "b", "c", "d", "p", "n"),
        ),
        (
            "ExpRep",
            vec!["g", "n", "v"],
            exp_rep("g", "n", "v"),
        ),
        (
            "Det3",
            vec!["a", "b", "c", "d", "e", "f", "g", "h", "i", "p", "n"],
            det3(
                ["a", "b", "c", "d", "e", "f", "g", "h", "i"],
                "p",
                "n",
            ),
        ),
        (
            "IsRho2",
            vec!["r", "a", "b", "c"],
            is_rho2("r", "a", "b", "c"),
        ),
        (
            "IsKcz",
            vec!["k", "a", "c", "z"],
            is_kcz("k", "a", "c", "z"),
        ),
        (
            "Mul2",
            vec![
                "a", "b", "c", "d", "e", "f", "g", "h", "r11", "r12", "r21", "r22",
            ],
            mul2(
                ["a", "b", "c", "d"],
                ["e", "f", "g", "h"],
                ["r11", "r12", "r21", "r22"],
            ),
        ),
        (
            "Mul3",
            vec![
                "a", "b", "c", "d", "e", "f", "g", "h", "i",
                "j", "k", "l", "m", "n", "o", "p", "q", "r",
                "r11", "r12", "r13", "r21", "r22", "r23", "r31", "r32", "r33",
            ],
            mul3(
                ["a", "b", "c", "d", "e", "f", "g", "h", "i"],
                ["j", "k", "l", "m", "n", "o", "p", "q", "r"],
                ["r11", "r12", "r13", "r21", "r22", "r23", "r31", "r32", "r33"],
            ),
        ),
        (
            "Adj2",
            vec!["a", "b", "c", "d", "p11", "n12", "n21", "p22"],
            adj2(
                ["a", "b", "c", "d"],
                ["p11", "n12", "n21", "p22"],
            ),
        ),
        (
            "Adj3",
            vec![
                "a", "b", "c", "d", "e", "f", "g", "h", "i",
                "p11", "n11", "p12", "n12", "p13", "n13",
                "p21", "n21", "p22", "n22", "p23", "n23",
                "p31", "n31", "p32", "n32", "p33", "n33",
            ],
            adj3(
                ["a", "b", "c", "d", "e", "f", "g", "h", "i"],
                ["p11", "n11", "p12", "n12", "p13", "n13", "p21", "n21", "p22", "n22", "p23", "n23", "p31", "n31", "p32", "n32", "p33", "n33"],
            ),
        ),
    ];
    for (name, params, body) in rows {
        table
            .insert_prop(PropDef {
                name: name.to_string(),
                params: params.into_iter().map(str::to_string).collect(),
                body,
            })
            .expect("the table's own rows are well formed");
    }
    table
}

/// `a <= b`, as `exists k. a + k = b`.
pub fn le(a: Term, b: Term) -> Prop {
    Prop::Exists(intern("k"),
        Box::new(Prop::Eq(a + Term::var("k"), b)),
    )
}

/// `Max2(a, b, m)`: `m` is the greater of `a` and `b`.
///
/// A relation and not a function, because this term language has no function
/// terms: a value written as a name applied to arguments would have to reduce,
/// and nothing in the kernel reduces a name except the environment's clauses,
/// which are definitions and not this. The two facts a caller wants are the two
/// halves of the body, and both are stated there: `m` is one of the two, so it is
/// attained, and both are `<= m`, so it is an upper bound. Neither half is a
/// definition in disguise - a body that only said `m = a \/ m = b` would be a
/// choice and not a maximum, and a body that only said the two bounds would be
/// satisfied by anything above both.
///
/// Why a maximum is wanted at all: the covering radius of a lattice is the
/// greatest distance from the origin to a vertex of its Voronoi cell, the vertex
/// set is finite, and for a rational Gram matrix every vertex is rational. So the
/// covering bound is a maximum over a finite list, and this row is the primitive
/// that list is folded with - `Max2` nested, one level per element, so no list
/// type and no recursion is needed. `m` is the outer one at each level: the
/// nesting is `Max2(a, Max2(b, ...), m)` and the laws below compose with it.
pub fn max2(a: &str, b: &str, m: &str) -> Prop {
    let t = Term::var;
    Prop::And(
        Box::new(Prop::Or(
            Box::new(Prop::Eq(t(m), t(a))),
            Box::new(Prop::Eq(t(m), t(b))),
        )),
        Box::new(Prop::And(Box::new(le(t(a), t(m))), Box::new(le(t(b), t(m))))),
    )
}

/// `DoubledArea(b, h, A2)`: `A2 = b*h`, the doubled area of a right triangle.
///
/// The row names the doubled quantity and not the area: at `b = h = 1` no natural
/// `A` satisfies `2*A = b*h`, so a row that named `A` would name a value that does
/// not always exist.
pub fn doubled_area(b: &str, h: &str, a2: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(a2), t(b) * t(h))
}

/// `R1(A, N, cx, r1)`: `r1 + N*cx = A`, the real coordinate of the remainder after
/// the corner `cx` is taken at the denominator `N`.
///
/// A definition and not a statement: with `r1` free the equation names it, so it
/// cannot be false. The imaginary coordinate is the same equation and carries no
/// slack of its own - the slack in this family is `DivMod`'s `w`.
pub fn r1(a: &str, n: &str, cx: &str, r1: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(r1) + (t(n) * t(cx)), t(a))
}

/// `R2(B, N, cy, r2)`: `r2 + N*cy = B`, the imaginary coordinate of the remainder.
pub fn r2(b: &str, n: &str, cy: &str, r2: &str) -> Prop {
    let t = Term::var;
    Prop::Eq(t(r2) + (t(n) * t(cy)), t(b))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The body a call expands to is the body with every parameter replaced at once.
    ///
    /// `R | a, b | a = b` called as `R(b, a)` is `b = a`, and a substitution done one
    /// parameter at a time gets it wrong in a way nothing reports: `a := b` puts a
    /// `b` in, and `b := a` then rewrites that `b` as well, so the call unfolds to
    /// `b = b`. That is the defect
    /// `NormZ(b1, y, 0, 0, n)` showed, and the statement it silently rewrote.
    #[test]
    fn a_parameter_named_by_a_later_argument_is_not_rewritten_by_it() {
        let mut table = Defs::default();
        table
            .insert_prop(PropDef {
                name: "R".to_string(),
                params: vec!["a".to_string(), "b".to_string()],
                body: Prop::Eq(Term::var("a"), Term::var("b")),
            })
            .expect("the row is well formed");
        let expanded = table
            .expand_prop_name("R", &[Term::var("b"), Term::var("a")])
            .expect("the call expands");
        assert_eq!(
            expanded,
            Prop::Eq(Term::var("b"), Term::var("a")),
            "`R(b, a)` is `b = a`, not `b = b`"
        );
    }

    /// And the ordinary call still expands, so the fix is a substitution and not a
    /// refusal: `R(a, b)` is the body itself.
    #[test]
    fn the_plain_call_still_expands() {
        let mut table = Defs::default();
        table
            .insert_prop(PropDef {
                name: "R".to_string(),
                params: vec!["a".to_string(), "b".to_string()],
                body: Prop::Eq(Term::var("a"), Term::var("b")),
            })
            .expect("the row is well formed");
        let expanded = table
            .expand_prop_name("R", &[Term::var("a"), Term::var("b")])
            .expect("the call expands");
        assert_eq!(expanded, Prop::Eq(Term::var("a"), Term::var("b")));
    }

    /// `def!` with `=` writes a term definition, and the name expands to its body.
    ///
    /// The point of the test is the arm and not the table: a macro that wrote the
    /// struct itself would register a row `insert` refuses, and this is the call that
    /// shows the row went through the same door a definition file uses.
    #[test]
    fn the_macro_writes_a_term_definition() {
        let mut table = Defs::default();
        def!(table, "twice", ["a"] = Term::add(Term::var("a"), Term::var("a")));
        let call = Term::call("twice", vec![Term::var("a")]);
        assert_eq!(
            table.expand(&call).expect("the call expands"),
            Term::add(Term::var("a"), Term::var("a")),
            "`twice(a)` is `a + a`"
        );
        assert_eq!(table.names(), vec!["twice"]);
    }

    /// `def!` with `:=` writes a proposition-valued definition, and a call of it is the
    /// body with its parameters replaced - one substitution for all of them, the same
    /// rule the file format gets.
    #[test]
    fn the_macro_writes_a_proposition_definition() {
        let mut table = Defs::default();
        def!(table, "R", ["a", "b"] := Prop::Eq(Term::var("a"), Term::var("b")));
        assert_eq!(
            table
                .expand_prop_name("R", &[Term::var("b"), Term::var("a")])
                .expect("the call expands"),
            Prop::Eq(Term::var("b"), Term::var("a")),
            "`R(b, a)` is `b = a`"
        );
        assert!(table.get("R").is_none(), "a proposition is not a term definition");
    }

    /// A body that names another definition unfolds through it.
    ///
    /// This is what keeps one body in one place: `PrimeNat` is written with `Dvd`,
    /// `Gcd` with `Dvd` twice, and the reader unfolds the inner name instead of every
    /// outer body carrying a copy of it. What comes back names no definition at all,
    /// which is what the kernel reads.
    #[test]
    fn a_definition_inside_a_definition_unfolds() {
        let mut table = Defs::default();
        def!(table, "Zero", ["n"] := Prop::Eq(Term::var("n"), Term::zero()));
        def!(
            table,
            "IsZero",
            ["m"] := Prop::Call(intern("Zero"), vec![Term::var("m")])
        );
        let m = Term::var("m");
        assert_eq!(
            table
                .expand_prop_name("IsZero", std::slice::from_ref(&m))
                .expect("the call unfolds"),
            Prop::Eq(m, Term::zero()),
            "`IsZero(m)` is `m = 0`, and no name is left in it"
        );
    }

    /// `Le` is in the table and expands to the order, written by the macro.
    ///
    /// The row used to be one line of the vector the table is read from; it is a
    /// `def!` now, and this is the statement that the two are the same row: the name,
    /// the parameters, and the proposition a call of it unfolds to.
    #[test]
    fn the_table_registers_le_through_the_macro() {
        let table = table();
        let definition = table.proposition("Le").expect("`Le` is a definition");
        assert_eq!(definition.params, vec!["a".to_string(), "b".to_string()]);
        assert_eq!(
            table
                .expand_prop_name("Le", &[Term::var("a"), Term::var("b")])
                .expect("the call expands"),
            Prop::Exists(intern("k"),
                Box::new(Prop::Eq(Term::var("a") + Term::var("k"), Term::var("b")))
            ),
            "`Le(a, b)` is `exists k. a + k = b`"
        );
    }

    /// Every definition in the table unfolds to a proposition with no name left in it.
    ///
    /// A name the reader cannot unfold is a name the kernel refuses, so this is the
    /// property the whole table has to have: after `expand_prop_name`, no `Prop::Call`
    /// of a definition survives. It is the guard that makes a body allowed to name its
    /// neighbour - the body is written once and unfolded here, and a circle or a chain
    /// past the bound is a failure on the row that has it.
    #[test]
    fn every_definition_unfolds_to_a_proposition_with_no_name_in_it() {
        let table = table();
        assert!(table.propositions().len() > 30, "the table is not empty");
        for definition in table.propositions() {
            let args: Vec<Term> = definition.params.iter().map(|p| Term::var(p)).collect();
            let unfolded = table
                .expand_prop_name(&definition.name, &args)
                .unwrap_or_else(|e| panic!("`{}` does not unfold: {e}", definition.name));
            assert!(
                names_nothing(&table, &unfolded),
                "`{}` still names a definition after unfolding: {unfolded:?}",
                definition.name
            );
        }
    }

    /// Whether a proposition names no definition anywhere inside it.
    ///
    /// `add(a, k)` is an application and not a definition: the environment gives `add`
    /// its clauses and the kernel reduces it, and `expand` leaves it as it is. What the
    /// reader owes the kernel is that no name the *table* holds survives, so the test
    /// asks the table and not the shape of the term.
    fn names_nothing(table: &Defs, p: &Prop) -> bool {
        match p {
            Prop::Call(..) => false,
            Prop::Eq(a, b) => !names_a_definition(table, a) && !names_a_definition(table, b),
            Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
                names_nothing(table, a) && names_nothing(table, b)
            }
            Prop::All(_, b) | Prop::Exists(_, b) => names_nothing(table, b),
            Prop::AllTy(_, _, b) => names_nothing(table, b),
            Prop::False => true,
        }
    }

    /// Whether a term applies a name the table holds.
    fn names_a_definition(table: &Defs, t: &Term) -> bool {
        match t {
            Term::App(head, args) => {
                let defined = match head.as_ref() {
                    Term::Name(n) => {
                        table.get(n.as_str()).is_some() || table.proposition(n.as_str()).is_some()
                    }
                    _ => false,
                };
                defined || names_a_definition(table, head) || args.iter().any(|a| names_a_definition(table, a))
            }
            Term::Succ(a) | Term::Neg(a) => names_a_definition(table, a),
            Term::Sub(a, b) => names_a_definition(table, a) || names_a_definition(table, b),
            Term::Lam(_, a) => names_a_definition(table, a),
            Term::Var(_) | Term::Lit(_) | Term::Name(_) => false,
        }
    }
}
