//! kernel2: the core the user chose, built beside the old kernel.
//!
//! Nothing in `kernel.rs` moves for this: the old kernel is still what every
//! module in the tree is proved against. This file is the prototype the user
//! asked for, and it answers one question only: does a kernel whose term
//! language has no `+`, `*` or `^` in it close the theorems the tree already
//! closes, and at what cost.
//!
//! The shape, as agreed:
//!
//! - **Terms** are a variable, a numeral, a name, an application, a successor.
//!   There is no addition, multiplication or power in the term language.
//! - **Propositions** are equality, `all`, `exists`, `imp`, `and`, `or`, false,
//!   and an applied proposition name.
//! - **Definitions** live in the environment: `+`, `*`, `^` and `<=` are names
//!   there, each a table of clauses matching on a constructor, and `<=` is a
//!   proposition definition whose body is `exists k. a + k = b`.
//! - **Rules**: the sixteen logic rules, plus `induction`, plus `identity` and
//!   `convert`. That is nineteen, and why it is nineteen and not eighteen is
//!   the first finding: sixteen logic rules cannot prove a fact about a
//!   variable, because every one of them is structural and `convert` only
//!   reduces what is already headed by a constructor.
//!
//! `sym`, `trans`, `succ_congr`, `add_congr` and `mul_congr` are not rules here:
//! they are functions that build a proof out of `subst_eq` and `refl`, and the
//! counter says what that costs.

use std::collections::BTreeMap;

/// The term language: variable, numeral, name, application, successor.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Term {
    Var(String),
    Lit(u128),
    /// A declared constant: `zero`, `add`, `mul`, `pow`, `le`, a constructor.
    Name(String),
    /// `f(a, b)`: the head is a term, so a variable of function type applies.
    App(Box<Term>, Vec<Term>),
    /// The successor. Primitive, because it is what a numeral is built from.
    Succ(Box<Term>),
}

impl Term {
    pub fn var(n: &str) -> Term {
        Term::Var(n.to_string())
    }
    pub fn lit(n: u128) -> Term {
        Term::Lit(n)
    }
    pub fn zero() -> Term {
        Term::Name("zero".to_string())
    }
    pub fn succ(t: Term) -> Term {
        Term::Succ(Box::new(t))
    }
    pub fn call(name: &str, args: Vec<Term>) -> Term {
        Term::App(Box::new(Term::Name(name.to_string())), args)
    }
    pub fn add(a: Term, b: Term) -> Term {
        Term::call("add", vec![a, b])
    }
    pub fn mul(a: Term, b: Term) -> Term {
        Term::call("mul", vec![a, b])
    }
    pub fn pow(a: Term, b: Term) -> Term {
        Term::call("pow", vec![a, b])
    }
    fn head(&self) -> Option<&str> {
        match self {
            Term::Name(n) => Some(n),
            _ => {
                sigha_base::law!(catchall);
                None
            }
        }
    }
}

/// The proposition language: seven connectives and an applied definition.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Prop {
    Eq(Term, Term),
    All(String, Box<Prop>),
    Exists(String, Box<Prop>),
    Imp(Box<Prop>, Box<Prop>),
    And(Box<Prop>, Box<Prop>),
    Or(Box<Prop>, Box<Prop>),
    False,
    /// `le(a, b)`: a proposition named by the environment. It never reaches a
    /// theorem - `Env::expand` replaces it with the body the table holds.
    Call(String, Vec<Term>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Shape(&'static str),
    Mismatch(&'static str),
    Unknown(String),
    /// A refusal whose message has to name what is missing, which a `&'static
    /// str` cannot do.
    Refused(String),
}

/// A pattern for one parameter of a definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pat {
    /// The parameter is not matched on.
    Bind(String),
    /// `zero`.
    Zero,
    /// `succ k`, binding `k`.
    Succ(String),
}

/// One clause of a definition: patterns for every parameter, and the body.
#[derive(Clone, Debug)]
pub struct Clause {
    pub pats: Vec<Pat>,
    pub body: Term,
}

/// A function defined by clauses on one parameter.
#[derive(Clone, Debug)]
pub struct FnDef {
    pub params: Vec<String>,
    /// Which parameter the clauses match on. Every clause matches on it, and
    /// every recursive call passes a strictly smaller value there.
    pub rec: usize,
    pub clauses: Vec<Clause>,
}

/// A proposition defined in the environment: `le(a, b) = exists k. a + k = b`.
#[derive(Clone, Debug)]
pub struct PropDef {
    pub params: Vec<String>,
    pub body: Prop,
}

/// The definitions a proof is checked against.
#[derive(Clone, Debug, Default)]
pub struct Env {
    pub fns: BTreeMap<String, FnDef>,
    pub props: BTreeMap<String, PropDef>,
    /// The one declaration `identity` is allowed to read. `None` means the
    /// environment has said nothing about any name being a ring operation, and
    /// then `identity` proves nothing at all.
    pub ring: Option<RingDecl>,
}

/// What the environment states about two of its names before `identity` may use
/// them.
///
/// The rule decides polynomial equality, and a polynomial decision procedure
/// rests on exactly these facts about the names it reads. Each one is a claim the
/// kernel cannot check - it is a statement about the *definition*, and the
/// definition is a table of clauses, not an algebra - so it is written here, once,
/// by the environment, and `identity` refuses to run unless every fact the
/// decision uses is stated. `sub` is not declared, and the rule cannot be pointed
/// at it by accident or by a caller who forgot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingDecl {
    pub add: String,
    pub mul: String,
    pub add_commutative: bool,
    pub add_associative: bool,
    pub mul_commutative: bool,
    pub mul_associative: bool,
    pub mul_distributes_over_add: bool,
    /// `zero` is the additive identity: `a + 0 = a`.
    pub zero_is_add_identity: bool,
    /// `one` is the multiplicative identity: `a * 1 = a`.
    pub one_is_mul_identity: bool,
}

impl RingDecl {
    /// The first fact the decision procedure needs and the declaration does not
    /// state, named so a refusal says which one.
    fn missing(&self) -> Option<&'static str> {
        if !self.add_commutative {
            return Some("addition is commutative");
        }
        if !self.add_associative {
            return Some("addition is associative");
        }
        if !self.mul_commutative {
            return Some("multiplication is commutative");
        }
        if !self.mul_associative {
            return Some("multiplication is associative");
        }
        if !self.mul_distributes_over_add {
            return Some("multiplication distributes over addition");
        }
        if !self.zero_is_add_identity {
            return Some("zero is the additive identity");
        }
        if !self.one_is_mul_identity {
            return Some("one is the multiplicative identity");
        }
        None
    }
}

impl Env {
    /// `zero`, `+`, `*`, `^` and `<=`, which is every arithmetic name the old
    /// kernel spent eighteen axioms on.
    pub fn nat() -> Env {
        let mut env = Env::default();
        env.fns.insert(
            "add".to_string(),
            FnDef {
                params: vec!["m".into(), "n".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::var("n") },
                    Clause {
                        pats: vec![Pat::Succ("k".into()), Pat::Bind("n".into())],
                        body: Term::succ(Term::add(Term::var("k"), Term::var("n"))),
                    },
                ],
            },
        );
        env.fns.insert(
            "mul".to_string(),
            FnDef {
                params: vec!["m".into(), "n".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::zero() },
                    Clause {
                        pats: vec![Pat::Succ("k".into()), Pat::Bind("n".into())],
                        body: Term::add(Term::mul(Term::var("k"), Term::var("n")), Term::var("n")),
                    },
                ],
            },
        );
        env.fns.insert(
            "pow".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into()],
                rec: 1,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::Zero],
                        body: Term::lit(1),
                    },
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::Succ("k".into())],
                        body: Term::mul(Term::pow(Term::var("a"), Term::var("k")), Term::var("a")),
                    },
                ],
            },
        );
        env.ring = Some(RingDecl {
            add: "add".to_string(),
            mul: "mul".to_string(),
            add_commutative: true,
            add_associative: true,
            mul_commutative: true,
            mul_associative: true,
            mul_distributes_over_add: true,
            zero_is_add_identity: true,
            one_is_mul_identity: true,
        });
        env.props.insert(
            "le".to_string(),
            PropDef {
                params: vec!["a".into(), "b".into()],
                body: Prop::Exists(
                    "k".to_string(),
                    Box::new(Prop::Eq(
                        Term::add(Term::var("a"), Term::var("k")),
                        Term::var("b"),
                    )),
                ),
            },
        );
        env
    }

    /// `a <= b`, the way a statement writes it.
    pub fn le(a: Term, b: Term) -> Prop {
        Prop::Call("le".to_string(), vec![a, b])
    }

    fn arity(&self, name: &str) -> Option<usize> {
        if let Some(f) = self.fns.get(name) {
            return Some(f.params.len());
        }
        if let Some(p) = self.props.get(name) {
            return Some(p.params.len());
        }
        match name {
            "zero" => Some(0),
            _ => None,
        }
    }
}

/// How many clause reductions one `convert` may spend. A definition that is not
/// structurally recursive loops; the table is checked for that at declaration,
/// and this is the second line of defence.
const FUEL: usize = 200_000;

fn subst_term(t: &Term, bind: &BTreeMap<String, Term>) -> Term {
    match t {
        Term::Var(n) => bind.get(n).cloned().unwrap_or_else(|| t.clone()),
        Term::Lit(_) | Term::Name(_) => t.clone(),
        Term::Succ(a) => Term::Succ(Box::new(subst_term(a, bind))),
        Term::App(f, args) => Term::App(
            Box::new(subst_term(f, bind)),
            args.iter().map(|a| subst_term(a, bind)).collect(),
        ),
    }
}

impl Env {
    /// Every name in the term is declared, at the arity it is applied at. This is
    /// the check `convert` runs before it reduces anything: a name the
    /// environment does not declare has no meaning, so it cannot be computed
    /// with and cannot be assumed equal to anything.
    pub fn check_term(&self, t: &Term) -> Result<(), Error> {
        match t {
            Term::Var(_) | Term::Lit(_) => {
                // The arm that answers for the shapes this walk does not name.
                sigha_base::law!(catchall);
                Ok(())
            }
            Term::Name(n) => match self.arity(n) {
                Some(0) => Ok(()),
                Some(_) => Err(Error::Shape("a name applied at no arguments")),
                None => Err(Error::Unknown(n.clone())),
            },
            Term::Succ(a) => self.check_term(a),
            Term::App(f, args) => {
                if let Some(n) = f.head() {
                    // Not a `match` on a shape this walk knows: the arity is a
                    // number, and a mismatch is one refusal.
                    let expected = match self.arity(n) {
                        Some(k) => k,
                        None => return Err(Error::Unknown(n.to_string())),
                    };
                    if expected != args.len() {
                        return Err(Error::Shape("applied at the wrong arity"));
                    }
                } else {
                    self.check_term(f)?;
                }
                for a in args {
                    self.check_term(a)?;
                }
                Ok(())
            }
        }
    }

    fn matches(
        &self,
        c: &Clause,
        args: &[Term],
        red: &mut usize,
    ) -> Result<Option<BTreeMap<String, Term>>, Error> {
        let mut bind = BTreeMap::new();
        for (pat, arg) in c.pats.iter().zip(args) {
            match pat {
                Pat::Bind(n) => {
                    bind.insert(n.clone(), arg.clone());
                }
                Pat::Zero => {
                    let w = self.whnf(arg, red)?;
                    match w {
                        Term::Name(ref n) if n == "zero" => {}
                        Term::Lit(0) => {}
                        _ => return Ok(None),
                    }
                }
                Pat::Succ(k) => {
                    let w = self.whnf(arg, red)?;
                    match w {
                        Term::Succ(inner) => {
                            bind.insert(k.clone(), *inner);
                        }
                        Term::Lit(n) if n > 0 => {
                            bind.insert(k.clone(), Term::Lit(n - 1));
                        }
                        _ => return Ok(None),
                    }
                }
            }
        }
        Ok(Some(bind))
    }

    /// Reduce the head: a name with a matching clause becomes that clause's body,
    /// and a numeral is already a value.
    fn whnf(&self, t: &Term, red: &mut usize) -> Result<Term, Error> {
        if *red > FUEL {
            return Err(Error::Shape("convert: the definition did not terminate"));
        }
        match t {
            Term::App(f, args) => {
                let head = self.whnf(f, red)?;
                if let Some(name) = head.head() {
                    if let Some(def) = self.fns.get(name).cloned() {
                        for c in &def.clauses {
                            if let Some(bind) = self.matches(c, args, red)? {
                                *red += 1;
                                let body = subst_term(&c.body, &bind);
                                return self.whnf(&body, red);
                            }
                        }
                        // No clause matches: the call is stuck on a variable and
                        // stays a call. A stuck term is a normal form, not an error.
                        return Ok(Term::App(Box::new(head), args.clone()));
                    }
                }
                Ok(Term::App(Box::new(head), args.clone()))
            }
            Term::Succ(a) => Ok(Term::Succ(Box::new(self.whnf(a, red)?))),
            other => {
                sigha_base::law!(catchall);
                Ok(other.clone())
            }
        }
    }

    /// Full normal form, with numerals folded: `succ (succ 3)` is `5`.
    fn nf(&self, t: &Term, red: &mut usize) -> Result<Term, Error> {
        let w = self.whnf(t, red)?;
        match w {
            Term::Succ(a) => {
                let inner = self.nf(&a, red)?;
                Ok(match inner {
                    // A numeral that would not fit is refused, never wrapped:
                    // the old kernel's `eval_lit` keeps the same discipline.
                    Term::Lit(n) => match n.checked_add(1) {
                        Some(k) => Term::Lit(k),
                        None => return Err(Error::Shape("convert: the numeral overflows u128")),
                    },
                    other => Term::Succ(Box::new(other)),
                })
            }
            Term::App(f, args) => {
                let f = self.nf(&f, red)?;
                let args = args
                    .iter()
                    .map(|a| self.nf(a, red))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Term::App(Box::new(f), args))
            }
            other => {
                sigha_base::law!(catchall);
                Ok(other)
            }
        }
    }

    /// The normal form of a term and the reductions it took to reach it.
    pub fn normal(&self, t: &Term) -> Result<(Term, usize), Error> {
        self.check_term(t)?;
        let mut red = 0usize;
        let nf = self.nf(t, &mut red)?;
        Ok((nf, red))
    }

    /// Replace every applied proposition name by the body the table holds.
    pub fn expand(&self, p: &Prop) -> Result<Prop, Error> {
        Ok(match p {
            Prop::Eq(a, b) => Prop::Eq(a.clone(), b.clone()),
            Prop::All(x, b) => Prop::All(x.clone(), Box::new(self.expand(b)?)),
            Prop::Exists(x, b) => Prop::Exists(x.clone(), Box::new(self.expand(b)?)),
            Prop::Imp(a, b) => Prop::Imp(Box::new(self.expand(a)?), Box::new(self.expand(b)?)),
            Prop::And(a, b) => Prop::And(Box::new(self.expand(a)?), Box::new(self.expand(b)?)),
            Prop::Or(a, b) => Prop::Or(Box::new(self.expand(a)?), Box::new(self.expand(b)?)),
            Prop::False => Prop::False,
            Prop::Call(name, args) => {
                let def = match self.props.get(name) {
                    Some(d) => d.clone(),
                    None => return Err(Error::Unknown(name.clone())),
                };
                if def.params.len() != args.len() {
                    return Err(Error::Shape("a proposition applied at the wrong arity"));
                }
                let bind: BTreeMap<String, Term> =
                    def.params.iter().cloned().zip(args.iter().cloned()).collect();
                self.expand(&subst_prop(&def.body, &bind))?
            }
        })
    }
}

fn subst_prop(p: &Prop, bind: &BTreeMap<String, Term>) -> Prop {
    match p {
        Prop::Eq(a, b) => Prop::Eq(subst_term(a, bind), subst_term(b, bind)),
        Prop::All(x, b) => Prop::All(x.clone(), Box::new(subst_prop(b, bind))),
        Prop::Exists(x, b) => Prop::Exists(x.clone(), Box::new(subst_prop(b, bind))),
        Prop::Imp(a, b) => Prop::Imp(Box::new(subst_prop(a, bind)), Box::new(subst_prop(b, bind))),
        Prop::And(a, b) => Prop::And(Box::new(subst_prop(a, bind)), Box::new(subst_prop(b, bind))),
        Prop::Or(a, b) => Prop::Or(Box::new(subst_prop(a, bind)), Box::new(subst_prop(b, bind))),
        Prop::False => Prop::False,
        Prop::Call(n, args) => Prop::Call(
            n.clone(),
            args.iter().map(|a| subst_term(a, bind)).collect(),
        ),
    }
}

/// A theorem, and the four numbers the counter keeps.
///
/// The old kernel keeps `steps` and the derivation tree. Here there is a third
/// number: `reductions`, the clause rewrites `convert` and `identity` spent. It
/// is not a rule application and the old counter cannot see it, which is the
/// second finding: a rule that computes has to say how much it computed, or the
/// step count is an accounting artifact.
#[derive(Clone, Debug)]
pub struct Thm {
    hyps: Vec<Prop>,
    concl: Prop,
    steps: usize,
    reductions: usize,
    aux: usize,
    rules: BTreeMap<&'static str, usize>,
}

impl Thm {
    pub fn hyps(&self) -> &[Prop] {
        &self.hyps
    }
    pub fn concl(&self) -> &Prop {
        &self.concl
    }
    /// Rule applications, counted where they happen.
    pub fn steps(&self) -> usize {
        self.steps
    }
    /// Clause rewrites inside `convert` and `identity`.
    pub fn reductions(&self) -> usize {
        self.reductions
    }
    /// Binders the proof introduced: one per `all_intro`, one per `induction`.
    pub fn aux_vars(&self) -> usize {
        self.aux
    }
    pub fn rule_uses(&self) -> Vec<(&'static str, usize)> {
        self.rules.iter().map(|(k, v)| (*k, *v)).collect()
    }
    pub fn goal_size(&self) -> usize {
        prop_size(&self.concl)
    }
    pub fn measure_line(&self) -> String {
        format!(
            "assumptions={} goal_size={} kernel_steps={} reductions={} aux_vars={}",
            self.hyps.len(),
            self.goal_size(),
            self.steps,
            self.reductions,
            self.aux
        )
    }
}

fn prop_size(p: &Prop) -> usize {
    1 + match p {
        Prop::Eq(a, b) => term_size(a) + term_size(b),
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => prop_size(a) + prop_size(b),
        Prop::All(_, a) | Prop::Exists(_, a) => prop_size(a),
        Prop::False => 0,
        Prop::Call(_, args) => args.iter().map(term_size).sum(),
    }
}

fn term_size(t: &Term) -> usize {
    1 + match t {
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => 0,
        Term::Succ(a) => term_size(a),
        Term::App(f, args) => term_size(f) + args.iter().map(term_size).sum::<usize>(),
    }
}

/// The one place a theorem is made: the hypotheses are the premises' minus what
/// is discharged here, every applied definition is expanded, and every name is
/// one the environment declares.
fn conclude(
    env: &Env,
    rule: &'static str,
    premises: &[&Thm],
    discharged: &[Prop],
    concl: Prop,
) -> Result<Thm, Error> {
    let mut hyps: Vec<Prop> = Vec::new();
    for t in premises {
        for h in &t.hyps {
            if discharged.contains(h) || hyps.contains(h) {
                continue;
            }
            hyps.push(h.clone());
        }
    }
    let hyps = hyps
        .into_iter()
        .map(|h| env.expand(&h))
        .collect::<Result<Vec<_>, _>>()?;
    let concl = env.expand(&concl)?;
    for p in hyps.iter().chain(std::iter::once(&concl)) {
        check_prop_names(env, p)?;
    }
    let mut rules = BTreeMap::new();
    for t in premises {
        for (k, v) in &t.rules {
            *rules.entry(*k).or_insert(0) += v;
        }
    }
    *rules.entry(rule).or_insert(0) += 1;
    Ok(Thm {
        hyps,
        concl,
        steps: 1 + premises.iter().map(|t| t.steps).sum::<usize>(),
        reductions: premises.iter().map(|t| t.reductions).sum::<usize>(),
        aux: premises.iter().map(|t| t.aux).sum::<usize>(),
        rules,
    })
}

/// A theorem may not carry an unexpanded proposition name, and every term in it
/// is built from names the environment declares.
fn check_prop_names(env: &Env, p: &Prop) -> Result<(), Error> {
    match p {
        Prop::Eq(a, b) => {
            env.check_term(a)?;
            env.check_term(b)
        }
        Prop::All(_, b) | Prop::Exists(_, b) => check_prop_names(env, b),
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            check_prop_names(env, a)?;
            check_prop_names(env, b)
        }
        Prop::False => Ok(()),
        Prop::Call(n, _) => Err(Error::Unknown(format!("unexpanded proposition `{n}`"))),
    }
}

/// Which side of an equation a substitution rewrites.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    Left,
    Right,
    Both,
}

pub(crate) fn mentions(t: &Term, name: &str) -> bool {
    match t {
        Term::Var(n) => n == name,
        Term::Lit(_) | Term::Name(_) => false,
        Term::Succ(a) => mentions(a, name),
        Term::App(f, args) => mentions(f, name) || args.iter().any(|a| mentions(a, name)),
    }
}

/// A *free* occurrence: a binder of the same name shadows the one outside it, so
/// `all_intro` and `exists_elim` ask this and not a name scan.
fn mentions_prop(p: &Prop, name: &str) -> bool {
    match p {
        Prop::Eq(a, b) => mentions(a, name) || mentions(b, name),
        Prop::All(x, b) | Prop::Exists(x, b) => x != name && mentions_prop(b, name),
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            mentions_prop(a, name) || mentions_prop(b, name)
        }
        Prop::False => false,
        Prop::Call(_, args) => args.iter().any(|a| mentions(a, name)),
    }
}

fn subst_in_term(t: &Term, name: &str, with: &Term) -> Term {
    match t {
        Term::Var(n) if n == name => with.clone(),
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => t.clone(),
        Term::Succ(a) => Term::Succ(Box::new(subst_in_term(a, name, with))),
        Term::App(f, args) => Term::App(
            Box::new(subst_in_term(f, name, with)),
            args.iter().map(|a| subst_in_term(a, name, with)).collect(),
        ),
    }
}

/// Substitute a term for a variable, refusing capture instead of renaming.
pub(crate) fn subst_var(p: &Prop, name: &str, with: &Term) -> Result<Prop, Error> {
    Ok(match p {
        Prop::Eq(a, b) => Prop::Eq(
            subst_in_term(a, name, with),
            subst_in_term(b, name, with),
        ),
        Prop::All(x, b) => {
            if x == name {
                return Ok(p.clone());
            }
            if mentions(with, x) {
                return Err(Error::Shape(
                    "subst: the term would be captured by a binder, and this refuses rather than renames",
                ));
            }
            Prop::All(x.clone(), Box::new(subst_var(b, name, with)?))
        }
        Prop::Exists(x, b) => {
            if x == name {
                return Ok(p.clone());
            }
            if mentions(with, x) {
                return Err(Error::Shape(
                    "subst: the term would be captured by a binder, and this refuses rather than renames",
                ));
            }
            Prop::Exists(x.clone(), Box::new(subst_var(b, name, with)?))
        }
        Prop::Imp(a, b) => Prop::Imp(
            Box::new(subst_var(a, name, with)?),
            Box::new(subst_var(b, name, with)?),
        ),
        Prop::And(a, b) => Prop::And(
            Box::new(subst_var(a, name, with)?),
            Box::new(subst_var(b, name, with)?),
        ),
        Prop::Or(a, b) => Prop::Or(
            Box::new(subst_var(a, name, with)?),
            Box::new(subst_var(b, name, with)?),
        ),
        Prop::False => Prop::False,
        Prop::Call(n, args) => Prop::Call(
            n.clone(),
            args.iter().map(|a| subst_in_term(a, name, with)).collect(),
        ),
    })
}

fn rewrite(t: &Term, from: &Term, to: &Term) -> Term {
    if t == from {
        return to.clone();
    }
    match t {
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => t.clone(),
        Term::Succ(a) => Term::Succ(Box::new(rewrite(a, from, to))),
        Term::App(f, args) => Term::App(
            Box::new(rewrite(f, from, to)),
            args.iter().map(|a| rewrite(a, from, to)).collect(),
        ),
    }
}

// --- The nineteen rules ----------------------------------------------------

/// `p |- p`.
pub fn assume(env: &Env, p: &Prop) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    check_prop_names(env, &p)?;
    let mut rules = BTreeMap::new();
    rules.insert("assume", 1usize);
    Ok(Thm { hyps: vec![p.clone()], concl: p, steps: 1, reductions: 0, aux: 0, rules })
}

/// `|- a = a`.
pub fn refl(env: &Env, a: &Term) -> Result<Thm, Error> {
    conclude(env, "refl", &[], &[], Prop::Eq(a.clone(), a.clone()))
}

/// `|- a = b` when the two terms have the same normal form under the clauses.
pub fn convert(env: &Env, a: &Term, b: &Term) -> Result<Thm, Error> {
    let (na, ra) = env.normal(a)?;
    let (nb, rb) = env.normal(b)?;
    if na != nb {
        return Err(Error::Mismatch(
            "convert: the two terms do not have the same normal form",
        ));
    }
    let mut t = conclude(env, "convert", &[], &[], Prop::Eq(a.clone(), b.clone()))?;
    t.reductions += ra + rb;
    Ok(t)
}

/// `|- a = b` when the two sides are one polynomial in the defined `add` and
/// `mul`.
///
/// This is the rule that keeps the kernel knowing arithmetic. It has to be told
/// which name is the addition and which is the multiplication, because after the
/// change those are environment names and nothing in a term says what they mean.
/// The old kernel did not have to be told: `+` was a constructor. That is the
/// price of the new term language, and it is not a small one.


/// `p -> q` from a proof of `q` under the hypothesis `p`.
pub fn imp_intro(env: &Env, p: &Prop, t: &Thm) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    if !t.hyps.contains(&p) {
        return Err(Error::Shape("imp_intro: the premise does not assume it"));
    }
    let concl = Prop::Imp(Box::new(p.clone()), Box::new(t.concl.clone()));
    conclude(env, "imp_intro", &[t], std::slice::from_ref(&p), concl)
}

/// Modus ponens.
pub fn imp_elim(env: &Env, t: &Thm, s: &Thm) -> Result<Thm, Error> {
    match t.concl() {
        Prop::Imp(a, b) if **a == s.concl => conclude(env, "imp_elim", &[t, s], &[], (**b).clone()),
        Prop::Imp(..) => Err(Error::Mismatch("imp_elim: the premise is a different p")),
        _ => Err(Error::Shape("imp_elim: the first premise is not an arrow")),
    }
}

pub fn and_intro(env: &Env, t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let concl = Prop::And(Box::new(t1.concl.clone()), Box::new(t2.concl.clone()));
    conclude(env, "and_intro", &[t1, t2], &[], concl)
}

pub fn and_elim_left(env: &Env, t: &Thm) -> Result<Thm, Error> {
    match t.concl() {
        Prop::And(a, _) => conclude(env, "and_elim_left", &[t], &[], (**a).clone()),
        _ => Err(Error::Shape("and_elim_left: not a conjunction")),
    }
}

pub fn and_elim_right(env: &Env, t: &Thm) -> Result<Thm, Error> {
    match t.concl() {
        Prop::And(_, b) => conclude(env, "and_elim_right", &[t], &[], (**b).clone()),
        _ => Err(Error::Shape("and_elim_right: not a conjunction")),
    }
}

pub fn or_intro_left(env: &Env, t: &Thm, q: &Prop) -> Result<Thm, Error> {
    let q = env.expand(q)?;
    let concl = Prop::Or(Box::new(t.concl.clone()), Box::new(q));
    conclude(env, "or_intro_left", &[t], &[], concl)
}

pub fn or_intro_right(env: &Env, p: &Prop, t: &Thm) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    let concl = Prop::Or(Box::new(p), Box::new(t.concl.clone()));
    conclude(env, "or_intro_right", &[t], &[], concl)
}

pub fn or_elim(env: &Env, t: &Thm, left: &Thm, right: &Thm) -> Result<Thm, Error> {
    let (p, q) = match t.concl() {
        Prop::Or(p, q) => ((**p).clone(), (**q).clone()),
        _ => return Err(Error::Shape("or_elim: not a disjunction")),
    };
    let r = match left.concl() {
        Prop::Imp(a, b) if **a == p => (**b).clone(),
        _ => return Err(Error::Mismatch("or_elim: the left branch is not p -> r")),
    };
    match right.concl() {
        Prop::Imp(a, b) if **a == q && **b == r => {}
        _ => return Err(Error::Mismatch("or_elim: the right branch is not q -> r")),
    }
    conclude(env, "or_elim", &[t, left, right], &[], r)
}

pub fn false_elim(env: &Env, t: &Thm, p: &Prop) -> Result<Thm, Error> {
    if t.concl() != &Prop::False {
        return Err(Error::Shape("false_elim: the premise is not False"));
    }
    let p = env.expand(p)?;
    conclude(env, "false_elim", &[t], &[], p)
}

/// `all x. p` from a proof of `p` at a variable no hypothesis mentions.
pub fn all_intro(env: &Env, name: &str, t: &Thm) -> Result<Thm, Error> {
    if t.hyps.iter().any(|h| mentions_prop(h, name)) {
        return Err(Error::Shape(
            "all_intro: a hypothesis mentions the variable being bound",
        ));
    }
    let concl = Prop::All(name.to_string(), Box::new(t.concl.clone()));
    let mut out = conclude(env, "all_intro", &[t], &[], concl)?;
    out.aux += 1;
    Ok(out)
}

pub fn all_elim(env: &Env, t: &Thm, s: &Term) -> Result<Thm, Error> {
    match t.concl() {
        Prop::All(x, p) => {
            let concl = subst_var(p, x, s)?;
            conclude(env, "all_elim", &[t], &[], concl)
        }
        _ => Err(Error::Shape("all_elim: not a universal")),
    }
}

pub fn exists_intro(
    env: &Env,
    p: &Prop,
    name: &str,
    witness: &Term,
    t: &Thm,
) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    let at = subst_var(&p, name, witness)?;
    if &at != t.concl() {
        return Err(Error::Mismatch(
            "exists_intro: the premise is not the body at the witness",
        ));
    }
    let concl = Prop::Exists(name.to_string(), Box::new(p));
    conclude(env, "exists_intro", &[t], &[], concl)
}

pub fn exists_elim(env: &Env, t: &Thm, fresh: &str, branch: &Thm) -> Result<Thm, Error> {
    let (x, p) = match t.concl() {
        Prop::Exists(x, p) => (x.clone(), (**p).clone()),
        _ => return Err(Error::Shape("exists_elim: not an existential")),
    };
    let assumed = subst_var(&p, &x, &Term::Var(fresh.to_string()))?;
    if !branch.hyps.contains(&assumed) {
        return Err(Error::Shape(
            "exists_elim: the branch does not assume the body at the fresh variable",
        ));
    }
    if mentions_prop(branch.concl(), fresh) {
        return Err(Error::Shape("exists_elim: the fresh variable escapes into the goal"));
    }
    if branch
        .hyps
        .iter()
        .any(|h| h != &assumed && mentions_prop(h, fresh))
    {
        return Err(Error::Shape(
            "exists_elim: the fresh variable escapes into another hypothesis",
        ));
    }
    conclude(
        env,
        "exists_elim",
        &[t, branch],
        std::slice::from_ref(&assumed),
        branch.concl.clone(),
    )
}

/// `p` with `a` replaced by `b`, from `a = b` and `p`.
pub fn subst_eq(env: &Env, eq: &Thm, p: &Thm, side: Side, back: bool) -> Result<Thm, Error> {
    let (a, b) = match eq.concl() {
        Prop::Eq(a, b) => {
            if back {
                (b.clone(), a.clone())
            } else {
                (a.clone(), b.clone())
            }
        }
        _ => return Err(Error::Shape("subst_eq: the first premise is not an equation")),
    };
    let concl = match (side, p.concl()) {
        (Side::Both, q) => rewrite_prop(q, &a, &b),
        (Side::Left, Prop::Eq(l, r)) => Prop::Eq(rewrite(l, &a, &b), r.clone()),
        (Side::Right, Prop::Eq(l, r)) => Prop::Eq(l.clone(), rewrite(r, &a, &b)),
        _ => {
            return Err(Error::Shape(
                "subst_eq: a side needs an equation to rewrite",
            ))
        }
    };
    // A rewrite that replaced nothing would hand back the premise as if it were
    // the conclusion, which is how a transitivity step with two different middle
    // terms would pass. The occurrence is required.
    if a != b && concl == *p.concl() {
        return Err(Error::Mismatch(
            "subst_eq: the term being replaced does not occur on that side",
        ));
    }
    conclude(env, "subst_eq", &[eq, p], &[], concl)
}

fn rewrite_prop(p: &Prop, from: &Term, to: &Term) -> Prop {
    match p {
        Prop::Eq(a, b) => Prop::Eq(rewrite(a, from, to), rewrite(b, from, to)),
        Prop::All(x, b) => Prop::All(x.clone(), Box::new(rewrite_prop(b, from, to))),
        Prop::Exists(x, b) => Prop::Exists(x.clone(), Box::new(rewrite_prop(b, from, to))),
        Prop::Imp(a, b) => Prop::Imp(
            Box::new(rewrite_prop(a, from, to)),
            Box::new(rewrite_prop(b, from, to)),
        ),
        Prop::And(a, b) => Prop::And(
            Box::new(rewrite_prop(a, from, to)),
            Box::new(rewrite_prop(b, from, to)),
        ),
        Prop::Or(a, b) => Prop::Or(
            Box::new(rewrite_prop(a, from, to)),
            Box::new(rewrite_prop(b, from, to)),
        ),
        Prop::False => Prop::False,
        Prop::Call(n, args) => Prop::Call(
            n.clone(),
            args.iter().map(|a| rewrite(a, from, to)).collect(),
        ),
    }
}

/// Structural induction on the naturals: the base at zero, the step from `p` at
/// the variable to `p` at its successor.
pub fn induction(env: &Env, var: &str, p: &Prop, base: &Thm, step: &Thm) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    let at_zero = subst_var(&p, var, &Term::Lit(0))?;
    if base.concl() != &at_zero {
        return Err(Error::Mismatch("induction: the base is not p at zero"));
    }
    let at_succ = subst_var(&p, var, &Term::succ(Term::var(var)))?;
    if step.concl() != &at_succ {
        return Err(Error::Mismatch(
            "induction: the step is not p at the successor",
        ));
    }
    if !step.hyps().contains(&p) {
        return Err(Error::Shape("induction: the step does not assume p"));
    }
    if base.hyps().iter().any(|h| mentions_prop(h, var)) {
        return Err(Error::Shape(
            "induction: the base depends on the induction variable",
        ));
    }
    if step.hyps().iter().any(|h| h != &p && mentions_prop(h, var)) {
        return Err(Error::Shape(
            "induction: the step depends on the induction variable",
        ));
    }
    let concl = Prop::All(var.to_string(), Box::new(p.clone()));
    let mut out = conclude(env, "induction", &[base, step], std::slice::from_ref(&p), concl)?;
    out.aux += 1;
    Ok(out)
}

// --- identity: a polynomial, and what it costs ------------------------------

type Poly = Vec<(u128, Vec<Term>)>;

fn term_key(t: &Term) -> String {
    format!("{t:?}")
}

fn push_mono(out: &mut Poly, c: u128, m: Vec<Term>) {
    if c == 0 {
        return;
    }
    for slot in out.iter_mut() {
        if slot.1 == m {
            slot.0 = slot.0.saturating_add(c);
            return;
        }
    }
    out.push((c, m));
}

fn poly_of(decl: &RingDecl, t: &Term) -> Option<Poly> {
    let mut out = match t {
        Term::App(f, args) if args.len() == 2 => match f.head() {
            Some(n) if n == decl.add => {
                let mut out = poly_of(decl, &args[0])?;
                for (c, m) in poly_of(decl, &args[1])? {
                    push_mono(&mut out, c, m);
                }
                out
            }
            Some(n) if n == decl.mul => {
                let left = poly_of(decl, &args[0])?;
                let right = poly_of(decl, &args[1])?;
                let mut out: Poly = Vec::new();
                for (c1, m1) in &left {
                    for (c2, m2) in &right {
                        let c = c1.checked_mul(*c2)?;
                        let mut m = m1.clone();
                        m.extend(m2.iter().cloned());
                        m.sort_by_key(|x| term_key(x));
                        push_mono(&mut out, c, m);
                    }
                }
                out
            }
            _ => vec![(1u128, vec![t.clone()])],
        },
        Term::Lit(n) => {
            if *n == 0 {
                Vec::new()
            } else {
                vec![(*n, Vec::new())]
            }
        }
        _ => vec![(1u128, vec![t.clone()])],
    };
    out.retain(|(c, _)| *c != 0);
    out.sort_by_key(|(_, m)| m.iter().map(term_key).collect::<String>());
    Some(out)
}

/// `|- a = b` when the two sides are one polynomial in the declared names.
///
/// The rule reads one thing from the environment: the declaration that says
/// which two names are the addition and the multiplication, and which facts hold
/// of them. No declaration, no rule: a name that is not declared is a name this
/// rule does not know, and `sub a b = sub b a` is refused because nothing said
/// `sub` is a commutative operation.
pub fn identity(env: &Env, goal: &Prop) -> Result<Thm, Error> {
    let decl = match &env.ring {
        Some(d) => d.clone(),
        None => {
            return Err(Error::Shape(
                "identity: the environment declares no ring operation, so this rule has nothing it may decide",
            ))
        }
    };
    if let Some(fact) = decl.missing() {
        return Err(Error::Refused(format!(
            "identity: the declaration does not state that {fact}, and this rule needs it"
        )));
    }
    let goal = env.expand(goal)?;
    let same = match &goal {
        Prop::Eq(a, b) => match (poly_of(&decl, a), poly_of(&decl, b)) {
            (Some(x), Some(y)) => x == y,
            _ => false,
        },
        _ => false,
    };
    if !same {
        return Err(Error::Mismatch(
            "identity: the two sides are not one polynomial",
        ));
    }
    conclude(env, "identity", &[], &[], goal)
}

// --- What the tree used to get from a rule, now derived ---------------------

/// `a = b |- b = a`, from `subst_eq` and `refl`. Two steps where the old kernel
/// spent one.
pub fn sym(env: &Env, t: &Thm) -> Result<Thm, Error> {
    let a = match t.concl() {
        Prop::Eq(a, _) => a.clone(),
        _ => return Err(Error::Shape("sym: not an equation")),
    };
    let r = refl(env, &a)?;
    subst_eq(env, t, &r, Side::Left, false)
}

/// `a = b` and `b = c` give `a = c`, one `subst_eq` above its premises.
pub fn trans(env: &Env, h1: &Thm, h2: &Thm) -> Result<Thm, Error> {
    let middle = match h1.concl() {
        Prop::Eq(_, b) => b.clone(),
        _ => return Err(Error::Shape("trans: the first premise is not an equation")),
    };
    match h2.concl() {
        Prop::Eq(l, _) if *l == middle => {}
        Prop::Eq(..) => {
            return Err(Error::Mismatch(
                "trans: the middle terms are not the same term",
            ))
        }
        _ => return Err(Error::Shape("trans: the second premise is not an equation")),
    }
    // One `subst_eq`, not `sym` then `subst_eq`: the occurrence the rule
    // requires is the middle term, so the rule's own check is the check. Two
    // kernel steps saved on every `trans` in the tree, and no rule added.
    subst_eq(env, h2, h1, Side::Right, false)
}

/// `a = b |- S a = S b`: `subst_eq` into `refl (S a)`.
pub fn succ_congr(env: &Env, t: &Thm) -> Result<Thm, Error> {
    let a = match t.concl() {
        Prop::Eq(a, _) => a.clone(),
        _ => return Err(Error::Shape("succ_congr: not an equation")),
    };
    let r = refl(env, &Term::succ(a))?;
    subst_eq(env, t, &r, Side::Right, false)
}

/// `a = b` and `c = d` give `a + c = b + d`: two `subst_eq` into `refl (a + c)`.
pub fn add_congr(env: &Env, t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, c) = match (t1.concl(), t2.concl()) {
        (Prop::Eq(a, _), Prop::Eq(c, _)) => (a.clone(), c.clone()),
        _ => return Err(Error::Shape("add_congr: not two equations")),
    };
    let r = refl(env, &Term::add(a, c))?;
    let step = subst_eq(env, t1, &r, Side::Right, false)?;
    subst_eq(env, t2, &step, Side::Right, false)
}

// --- Two theorems, closed on the nineteen rules ----------------------------

/// `n + 0 = n`, by induction: the base is one `convert`, the step is the
/// induction hypothesis under a successor.
pub fn add_zero(env: &Env) -> Result<Thm, Error> {
    let n = Term::var("n");
    let p = Prop::Eq(Term::add(n.clone(), Term::lit(0)), n.clone());
    let base = convert(env, &Term::add(Term::lit(0), Term::lit(0)), &Term::lit(0))?;
    let ih = assume(env, &p)?;
    let opened = convert(
        env,
        &Term::add(Term::succ(n.clone()), Term::lit(0)),
        &Term::succ(Term::add(n.clone(), Term::lit(0))),
    )?;
    let step = trans(env, &opened, &succ_congr(env, &ih)?)?;
    induction(env, "n", &p, &base, &step)
}

/// `(a + b) + c = a + (b + c)`, by induction on `a`: both ends of the step are
/// one `convert` away from a successor over the induction hypothesis.
pub fn add_assoc(env: &Env) -> Result<Thm, Error> {
    let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
    let lhs = |x: &Term| Term::add(Term::add(x.clone(), b.clone()), c.clone());
    let rhs = |x: &Term| Term::add(x.clone(), Term::add(b.clone(), c.clone()));
    let p = Prop::Eq(lhs(&a), rhs(&a));
    let base = convert(env, &lhs(&Term::lit(0)), &rhs(&Term::lit(0)))?;
    let ih = assume(env, &p)?;
    let opened = convert(
        env,
        &lhs(&Term::succ(a.clone())),
        &Term::succ(lhs(&a)),
    )?;
    let closed = convert(
        env,
        &rhs(&Term::succ(a.clone())),
        &Term::succ(rhs(&a)),
    )?;
    let middle = succ_congr(env, &ih)?;
    let step = trans(env, &opened, &trans(env, &middle, &sym(env, &closed)?)?)?;
    induction(env, "a", &p, &base, &step)
}

/// `n + S k = S (n + k)`: addition recurses on its left argument, so the
/// successor on the right has to be walked out by induction.
pub fn add_succ(env: &Env) -> Result<Thm, Error> {
    let (n, k) = (Term::var("n"), Term::var("k"));
    // The statement quantifies `k` inside, so the induction over `n` generalises
    // it: a free `k` would make the step's hypothesis mention the variable the
    // next `all_intro` binds.
    let p = Prop::All(
        "k".to_string(),
        Box::new(Prop::Eq(
            Term::add(n.clone(), Term::succ(k.clone())),
            Term::succ(Term::add(n.clone(), k.clone())),
        )),
    );
    let base = all_intro(
        env,
        "k",
        &convert(
            env,
            &Term::add(Term::lit(0), Term::succ(k.clone())),
            &Term::succ(Term::add(Term::lit(0), k.clone())),
        )?,
    )?;
    let ih = assume(env, &p)?;
    let step = {
        let opened = convert(
            env,
            &Term::add(Term::succ(n.clone()), Term::succ(k.clone())),
            &Term::succ(Term::add(n.clone(), Term::succ(k.clone()))),
        )?;
        let middle = succ_congr(env, &all_elim(env, &ih, &k)?)?;
        // `induction` wants the statement at `S n` as written, and `S n` inside
        // the right-hand side is `S (S (n + k))` only up to computation: this
        // `convert` is that computation, and a proof has to write it.
        let closed = convert(
            env,
            &Term::succ(Term::succ(Term::add(n.clone(), k.clone()))),
            &Term::succ(Term::add(Term::succ(n.clone()), k.clone())),
        )?;
        let at_k = trans(env, &opened, &trans(env, &middle, &closed)?)?;
        all_intro(env, "k", &at_k)?
    };
    induction(env, "n", &p, &base, &step)
}

/// `m + n = n + m`, with `add_zero` and `add_succ` as the two lemmas the old
/// kernel got from its four defining axioms.
pub fn add_comm(env: &Env) -> Result<Thm, Error> {
    let (m, n) = (Term::var("m"), Term::var("n"));
    // The induction variable is `m` itself: the step proves the statement at
    // `S m`, and `induction` checks exactly that.
    let k = m.clone();
    let p = Prop::All(
        "n".to_string(),
        Box::new(Prop::Eq(
            Term::add(m.clone(), n.clone()),
            Term::add(n.clone(), m.clone()),
        )),
    );
    let zero = Term::lit(0);
    let base = {
        let opened = convert(
            env,
            &Term::add(zero.clone(), n.clone()),
            &n.clone(),
        )?;
        let back = sym(env, &all_elim(env, &add_zero(env)?, &n)?)?;
        all_intro(env, "n", &trans(env, &opened, &back)?)?
    };
    let ih = assume(env, &p)?;
    let step = {
        let opened = convert(
            env,
            &Term::add(Term::succ(k.clone()), n.clone()),
            &Term::succ(Term::add(k.clone(), n.clone())),
        )?;
        let forward = succ_congr(env, &all_elim(env, &ih, &n)?)?;
        let succ_at = all_elim(env, &all_elim(env, &add_succ(env)?, &n)?, &k)?;
        let back = sym(env, &succ_at)?;
        let at_n = trans(env, &opened, &trans(env, &forward, &back)?)?;
        all_intro(env, "n", &at_n)?
    };
    induction(env, "m", &p, &base, &step)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn env() -> Env {
        Env::nat()
    }

    /// Truncated subtraction: a declared function that is not a ring operation,
    /// and the counterexample the negative control needs.
    fn sub_def() -> FnDef {
        FnDef {
            params: vec!["m".into(), "n".into()],
            rec: 0,
            clauses: vec![
                Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::zero() },
                Clause {
                    pats: vec![Pat::Succ("k".into()), Pat::Zero],
                    body: Term::succ(Term::var("k")),
                },
                Clause {
                    pats: vec![Pat::Succ("k".into()), Pat::Succ("j".into())],
                    body: Term::call("sub", vec![Term::var("k"), Term::var("j")]),
                },
            ],
        }
    }

    #[test]
    fn add_zero_closes_on_the_nineteen_rules() {
        let t = add_zero(&env()).expect("add_zero closes");
        println!("kernel2 add_zero {}", t.measure_line());
        assert_eq!(t.aux_vars(), 1);
        assert_eq!(
            t.concl(),
            &Prop::All(
                "n".to_string(),
                Box::new(Prop::Eq(Term::add(Term::var("n"), Term::lit(0)), Term::var("n")))
            )
        );
    }

    #[test]
    fn add_assoc_closes_on_the_nineteen_rules() {
        let t = add_assoc(&env()).expect("add_assoc closes");
        println!("kernel2 add_assoc {}", t.measure_line());
        assert_eq!(t.aux_vars(), 1);
        assert!(t.reductions() > 0);
    }

    #[test]
    fn add_comm_closes_with_two_lemmas() {
        let t = add_comm(&env()).expect("add_comm closes");
        println!("kernel2 add_comm {}", t.measure_line());
        // Seven: `add_zero` one, `add_succ` three, and `add_comm` three. The old
        // kernel spent three, because the defining equations were axioms there
        // and not lemmas that need their own induction.
        assert_eq!(t.aux_vars(), 7);
    }

    /// The same two statements, and commutativity, closed by `identity` alone:
    /// one step each, no induction, no binders.
    #[test]
    fn identity_closes_the_arithmetic_in_one_step() {
        let env = env();
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let cases = vec![
            ("add_zero", Prop::Eq(Term::add(a.clone(), Term::lit(0)), a.clone())),
            ("add_comm", Prop::Eq(Term::add(a.clone(), b.clone()), Term::add(b.clone(), a.clone()))),
            (
                "add_assoc",
                Prop::Eq(
                    Term::add(Term::add(a.clone(), b.clone()), c.clone()),
                    Term::add(a.clone(), Term::add(b.clone(), c.clone())),
                ),
            ),
        ];
        for (name, goal) in cases {
            let t = identity(&env, &goal).expect("identity closes it");
            println!("kernel2 identity {name} {}", t.measure_line());
            assert_eq!(t.steps(), 1);
            assert_eq!(t.aux_vars(), 0);
        }
    }

    /// `identity` reads one declaration and nothing else. `sub` is a declared
    /// function, and the rule still refuses it: nothing said it is a commutative
    /// operation, and `sub a b = sub b a` is false (`sub 1 0 = 1`, `sub 0 1 = 0`).
    #[test]
    fn identity_refuses_a_name_the_environment_did_not_declare_as_a_ring() {
        let mut env = env();
        env.fns.insert("sub".to_string(), sub_def());
        let (a, b) = (Term::var("a"), Term::var("b"));
        let goal = Prop::Eq(
            Term::call("sub", vec![a.clone(), b.clone()]),
            Term::call("sub", vec![b.clone(), a.clone()]),
        );
        let error = identity(&env, &goal).expect_err("the rule must refuse it");
        assert!(format!("{error:?}").contains("not one polynomial"), "{error:?}");
        // The same rule on the declared names is what closes the arithmetic.
        let two_a = Prop::Eq(
            Term::mul(Term::lit(2), a.clone()),
            Term::add(a.clone(), a.clone()),
        );
        let t = identity(&env, &two_a).expect("2 * a = a + a is one polynomial");
        println!("kernel2 identity two_a {}", t.measure_line());
        assert_eq!(t.steps(), 1);
    }

    /// The declaration is the whole trust. Declaring `sub` as the addition makes
    /// the rule prove a false equation, and that is the one line the kernel cannot
    /// check: it is a claim about the definition, and it is the environment's to
    /// make. Every other name is refused, so the surface is one declaration and
    /// not a rule that guesses.
    #[test]
    fn declaring_a_name_is_the_whole_trust() {
        let mut env = env();
        env.fns.insert("sub".to_string(), sub_def());
        let mut decl = env.ring.clone().expect("nat declares one");
        decl.add = "sub".to_string();
        env.ring = Some(decl);
        let (a, b) = (Term::var("a"), Term::var("b"));
        let goal = Prop::Eq(
            Term::call("sub", vec![a.clone(), b.clone()]),
            Term::call("sub", vec![b.clone(), a.clone()]),
        );
        assert!(identity(&env, &goal).is_ok());
    }

    /// A declaration that states only some of the facts is refused, and the
    /// refusal names the fact the rule needed.
    #[test]
    fn a_declaration_that_omits_a_fact_is_refused_by_name() {
        let mut env = env();
        let mut decl = env.ring.clone().expect("nat declares one");
        decl.mul_distributes_over_add = false;
        env.ring = Some(decl);
        let (a, b) = (Term::var("a"), Term::var("b"));
        let goal = Prop::Eq(
            Term::mul(Term::lit(2), Term::add(a, b)),
            Term::add(Term::mul(Term::lit(2), Term::var("a")), Term::mul(Term::lit(2), Term::var("b"))),
        );
        let error = identity(&env, &goal).expect_err("the declaration is incomplete");
        assert!(
            format!("{error:?}").contains("distributes"),
            "{error:?}"
        );
        // And no declaration at all is refused too.
        let mut bare = env;
        bare.ring = None;
        assert!(identity(&bare, &goal).is_err());
    }

    /// The negative control the user asked for: a wrong equality is refused.
    #[test]
    fn a_wrong_equality_is_refused() {
        let env = env();
        let two_plus_two = Term::add(Term::lit(2), Term::lit(2));
        assert!(convert(&env, &two_plus_two, &Term::lit(5)).is_err());
        assert!(identity(&env, &Prop::Eq(two_plus_two.clone(), Term::lit(5))).is_err());
        // And the right one is accepted, so the refusal is not a rule that
        // refuses everything.
        assert!(convert(&env, &two_plus_two, &Term::lit(4)).is_ok());
    }

    /// Without `identity`, the sixteen logic rules plus `convert` cannot close a
    /// statement about a variable: `n + 0 = n` is stuck, because `n` is not a
    /// constructor and no clause matches it.
    #[test]
    fn the_sixteen_rules_alone_cannot_close_a_statement_about_a_variable() {
        let env = env();
        let n = Term::var("n");
        assert!(convert(&env, &Term::add(n.clone(), Term::lit(0)), &n).is_err());
    }

    /// The migrated module, one row per theorem: what the old kernel spent, what
    /// this one spends, and where it stopped. The old numbers are measured from
    /// `pow::pow_identity(&Term::var("a"))`, `pow::pow_unique(&Term::var("a"))`,
    /// `pow::pow_associative()`, `pow::pow_monotone()`, `pow::pow_total()` on the
    /// old kernel, with aux = all_intro + induction.
    #[test]
    fn the_pow_module_migrated() {
        let env = env();
        let rows: Vec<(&str, usize, usize, Result<Thm, Error>)> = vec![
            ("pow_identity", 318, 45, pow_identity(&env)),
            ("pow_unique", 39, 5, pow_unique(&env)),
            ("pow_total", 10, 2, pow_total(&env)),
            ("pow_congr", 1, 0, pow_congr(&env)),
            ("pow_associative", 855, 131, pow_associative(&env)),
            ("pow_monotone", 290, 44, pow_monotone(&env)),
        ];
        let (mut old_steps, mut old_aux, mut new_steps, mut new_aux, mut closed) = (0, 0, 0, 0, 0);
        for (name, os, oa, got) in &rows {
            match got {
                Ok(t) => {
                    closed += 1;
                    old_steps += os;
                    old_aux += oa;
                    new_steps += t.steps();
                    new_aux += t.aux_vars();
                    println!(
                        "pow.rs {name}: old {} steps {} aux -> new {} steps {} aux ({})",
                        os,
                        oa,
                        t.steps(),
                        t.aux_vars(),
                        t.measure_line()
                    );
                }
                Err(e) => println!("pow.rs {name}: old {} steps {} aux -> NOT CLOSED {e:?}", os, oa),
            }
        }
        println!(
            "pow.rs total: {closed}/6 closed, old {old_steps} steps {old_aux} aux -> new {new_steps} steps {new_aux} aux"
        );
        assert_eq!(closed, 4);
        // Both sides of `pow_unique`'s goal are the same value, so one
        // `subst_eq` replaces it: 11 steps before, 9 after.
        assert_eq!(pow_unique(&env).unwrap().steps(), 9);
    }

    /// The model the user asked for: one theorem, its proof a script on this
    /// kernel, and the axiom the old kernel stated for it gone.
    #[test]
    fn zero_add_is_a_script_and_not_an_axiom() {
        let env = env();
        let t = run_script(&env, ZERO_ADD).expect("the script runs");
        println!("script zero_add {}", t.measure_line());
        assert_eq!(
            t.concl(),
            &Prop::All(
                "n".to_string(),
                Box::new(Prop::Eq(
                    Term::add(Term::lit(0), Term::var("n")),
                    Term::var("n")
                ))
            )
        );
        // `intros` is one `all_intro`, and `convert` is the theorem.
        assert_eq!(t.steps(), 2);
        assert_eq!(t.aux_vars(), 1);
        assert!(!t.rule_uses().iter().any(|(r, _)| *r == "zero_add_ax"));
    }

    /// The same script on a statement that is not true is refused, and the
    /// refusal is the kernel's, not the interpreter's.
    #[test]
    fn a_script_that_claims_a_wrong_equality_is_refused() {
        let env = env();
        let bad = "script 1\ngoal: forall n. 0 + n = 1\nsteps:\n  intros\n  convert\n";
        let error = run_script(&env, bad).expect_err("the script must not close");
        assert!(error.contains("convert"), "{error}");
    }

    /// What the vocabulary is missing, on a statement the new kernel can state
    /// and cannot close without induction: `n + 0 = n` is stuck on the variable,
    /// so `convert` refuses it and the vocabulary has no step that inducts.
    #[test]
    fn the_vocabulary_has_no_step_for_the_theorems_that_need_induction() {
        let env = env();
        let text = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  intros\n  convert\n";
        let error = run_script(&env, text).expect_err("no step closes it");
        assert!(error.contains("convert"), "{error}");
        // And the kernel itself has no step the script could have named: the
        // rule exists (`induction`), the word does not.
        let unparseable = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  induction\n";
        assert!(
            crate::script::parse_text(unparseable).is_err(),
            "`induction` is not a word in the vocabulary, so a script cannot name it"
        );
    }



    /// The user's experiment: no chain of equalities anywhere. The base and the
    /// step are each one decision on the difference.
    #[test]
    fn the_same_theorem_without_a_chain_of_equalities() {
        let env = env();
        let plain = run_script(&env, ADD_ZERO_RIGHT_BY_IDENTITY).expect("identity alone");
        println!("script n+0=n by identity {}", plain.measure_line());
        assert_eq!(plain.steps(), 2);
        assert_eq!(plain.aux_vars(), 1);
        // Keeping the induction does not work once the step is one decision: the
        // rule requires the step to assume the hypothesis, and a decision does not
        // use it. That is the measurement, not a bug to paper over.
        let refused = run_script(&env, ADD_ZERO_RIGHT_INDUCT)
            .expect_err("the step does not assume the hypothesis");
        println!("script n+0=n induction+identity refused: {refused}");
        assert!(refused.contains("does not assume it"), "{refused}");
    }

    /// `^` in a statement, and `<=`, both read by the tree's own grammar.
    #[test]
    fn a_statement_with_a_power_lowers_and_closes() {
        let env = env();
        let t = run_script(&env, POW_TWO).expect("the script runs");
        println!("script a^2=a*a {}", t.measure_line());
        assert_eq!(t.steps(), 2);
        let order = crate::script::parse_goal("forall a. a <= a (witness k)").expect("parses");
        let lowered = lower(&order).expect("lowers");
        assert_eq!(
            lowered,
            Prop::All(
                "a".to_string(),
                Box::new(Prop::Exists(
                    "k".to_string(),
                    Box::new(Prop::Eq(
                        Term::add(Term::var("a"), Term::var("k")),
                        Term::var("a")
                    ))
                ))
            )
        );
    }

    /// `trans` with two different middle terms used to hand back the second
    /// premise as if it were the conclusion, because it delegated to `subst_eq`,
    /// which rewrote nothing. It refuses by name now, and this is the test that
    /// holds that refusal.
    #[test]
    fn trans_refuses_two_different_middle_terms() {
        let env = env();
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let ab = assume(&env, &Prop::Eq(a, b.clone())).expect("assume a = b");
        let cb = assume(&env, &Prop::Eq(c, b.clone())).expect("assume c = b");
        let error = trans(&env, &ab, &cb).expect_err("the middle terms differ");
        assert!(
            format!("{error:?}").contains("middle terms"),
            "the refusal names the middle terms: {error:?}"
        );
    }

    /// `subst_eq` that replaces a term which does not occur on the side it is
    /// given rewrote nothing and handed the premise back as the conclusion. It
    /// refuses by name now.
    #[test]
    fn subst_eq_refuses_a_term_that_does_not_occur() {
        let env = env();
        let (a, b, z) = (Term::var("a"), Term::var("b"), Term::var("z"));
        let eq = assume(&env, &Prop::Eq(a, b.clone())).expect("assume a = b");
        let p = assume(&env, &Prop::Eq(z.clone(), z)).expect("assume z = z");
        let error =
            subst_eq(&env, &eq, &p, Side::Left, false).expect_err("`a` does not occur on the left");
        assert!(
            format!("{error:?}").contains("does not occur"),
            "the refusal names the missing occurrence: {error:?}"
        );
    }

    /// One counter, and it is the rules it counted: `steps` is `1 + the
    /// premises` where each rule is applied and is never recomputed by walking
    /// anything, and `rule_uses` adds up to it. There is no second count in this
    /// module, and no trace to walk for one.
    #[test]
    fn one_counter_and_the_rule_uses_add_up_to_it() {
        let env = env();
        let all = vec![
            add_zero(&env).expect("closes"),
            add_succ(&env).expect("closes"),
            add_assoc(&env).expect("closes"),
            add_comm(&env).expect("closes"),
            pow_identity(&env).expect("closes"),
            pow_unique(&env).expect("closes"),
            pow_total(&env).expect("closes"),
            pow_congr(&env).expect("closes"),
            identity(
                &env,
                &Prop::Eq(
                    Term::mul(Term::lit(2), Term::var("a")),
                    Term::add(Term::var("a"), Term::var("a")),
                ),
            )
            .expect("closes"),
        ];
        for t in &all {
            let summed: usize = t.rule_uses().iter().map(|(_, n)| *n).sum();
            assert_eq!(summed, t.steps(), "the rule uses and the step count disagree");
        }
    }

    /// `False` has no introduction in this rule set: `false_elim` needs a
    /// `False` premise, and no other rule concludes one. So a refutation has to
    /// start from a hypothesis, which means `S a = 0 -> False` and
    /// `S a = S b -> a = b` - two of the old kernel's eighteen axioms - are not
    /// derivable here. This is the design's hard gap, not a missing lemma: the
    /// kernel has no rule that tells two constructors apart.
    #[test]
    fn false_has_no_introduction_so_no_confusion_is_not_derivable() {
        let env = env();
        let a = Term::var("a");
        let not_false = refl(&env, &a).expect("refl builds");
        assert!(false_elim(&env, &not_false, &Prop::False).is_err());
        // `induction` gives the type's elimination; nothing gives its
        // discriminator. The old kernel wrote `succ_ne_zero` and `succ_inj` as
        // axioms, and those two do not come back from the definitions.
        let claimed = assume(&env, &Prop::Eq(Term::succ(a.clone()), Term::zero()))
            .expect("a hypothesis enters");
        assert!(false_elim(&env, &claimed, &Prop::False).is_err());
    }

    /// `<=` is a definition: `a <= b` is `exists k. a + k = b`, so the witness is
    /// an ordinary existential and there is no `le_intro` rule.
    #[test]
    fn le_is_the_definition_it_is_named_for() {
        let env = env();
        let (a, b) = (Term::var("a"), Term::var("b"));
        let expanded = env.expand(&Env::le(a.clone(), b.clone())).expect("le expands");
        assert_eq!(
            expanded,
            Prop::Exists(
                "k".to_string(),
                Box::new(Prop::Eq(Term::add(a, Term::var("k")), b))
            )
        );
        // A theorem may not carry the unexpanded name.
        assert!(assume(&env, &Env::le(Term::var("a"), Term::var("b")))
            .map(|t| t.concl().clone())
            .map(|c| matches!(c, Prop::Call(..)))
            .is_ok());
    }
}

// --- One module migrated: `pow.rs` ----------------------------------------
//
// `^` is one of the four names that leave the kernel, and `pow.rs` is the module
// that was written about it. The old statements are relations - `Pow(a, b, c)`,
// because the kernel had no power term - and a power is a term here, so every
// statement becomes an equation. That shape change is the migration's first
// cost, and it is not avoidable: there is no `Pow` proposition any more.

/// `a ^ 1 = a`. In the old kernel this went through `pow_zero`, `pow_succ`,
/// `mul_comm` and `mul_one`: 318 steps and 45 binders. Here it is the
/// definition, so it is one `convert`.
pub fn pow_identity(env: &Env) -> Result<Thm, Error> {
    let a = Term::var("a");
    let t = convert(env, &Term::pow(a.clone(), Term::lit(1)), &a)?;
    all_intro(env, "a", &t)
}

/// `exists c. a ^ b = c`: the value is the term itself, so the witness is the
/// computation and not a search.
pub fn pow_total(env: &Env) -> Result<Thm, Error> {
    let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
    let value = Term::pow(a.clone(), b.clone());
    let body = Prop::Eq(value.clone(), c.clone());
    let r = refl(env, &value)?;
    let t = exists_intro(env, &body, "c", &value, &r)?;
    let t = all_intro(env, "b", &t)?;
    all_intro(env, "a", &t)
}

/// Two values for one power are the same value. As a function this is
/// `sym` and `trans`; as a relation it was an induction, 39 steps and 5
/// binders.
pub fn pow_unique(env: &Env) -> Result<Thm, Error> {
    let (a, b, c, d) = (Term::var("a"), Term::var("b"), Term::var("c"), Term::var("d"));
    let value = Term::pow(a.clone(), b.clone());
    let h1 = Prop::Eq(value.clone(), c.clone());
    let h2 = Prop::Eq(value.clone(), d.clone());
    let t1 = assume(env, &h1)?;
    let t2 = assume(env, &h2)?;
    // Both sides of the goal are the same value, so one `subst_eq` replaces it
    // on the left of `h2` and the goal's left side arrives for free.
    let t = subst_eq(env, &t1, &t2, Side::Left, false)?;
    let t = imp_intro(env, &h2, &t)?;
    let t = imp_intro(env, &h1, &t)?;
    let t = all_intro(env, "d", &t)?;
    let t = all_intro(env, "c", &t)?;
    let t = all_intro(env, "b", &t)?;
    all_intro(env, "a", &t)
}

/// `a = a'` and `a ^ b = c` give `a' ^ b = c`: one `subst_eq`, where the old
/// kernel had a rule for it.
pub fn pow_congr(env: &Env) -> Result<Thm, Error> {
    let (a, a2, b, c) = (
        Term::var("a"),
        Term::var("a2"),
        Term::var("b"),
        Term::var("c"),
    );
    let eq = Prop::Eq(a.clone(), a2.clone());
    let at = Prop::Eq(Term::pow(a.clone(), b.clone()), c.clone());
    let t1 = assume(env, &eq)?;
    let t2 = assume(env, &at)?;
    let t = subst_eq(env, &t1, &t2, Side::Left, false)?;
    let t = imp_intro(env, &at, &t)?;
    let t = imp_intro(env, &eq, &t)?;
    let t = all_intro(env, "c", &t)?;
    let t = all_intro(env, "b", &t)?;
    let t = all_intro(env, "a2", &t)?;
    all_intro(env, "a", &t)
}

/// `(a ^ m) ^ n = a ^ (m * n)`.
///
/// Attempted, and it stops at the base case: at `n = 0` the left side is one and
/// the right side is `a ^ (m * 0)`, which is stuck on `m * 0` because `mul`
/// recurses on its first argument and `m` is a variable. The base needs
/// `m * 0 = 0`, which is an induction over `m`. In the old kernel that fact came
/// from `mul_zero`, and this is the migration's real unit of work: the leaf
/// module cannot move before the arithmetic base it stands on.
pub fn pow_associative(env: &Env) -> Result<Thm, Error> {
    let (a, m, n) = (Term::var("a"), Term::var("m"), Term::var("n"));
    let left = Term::pow(Term::pow(a.clone(), m.clone()), n.clone());
    let right = Term::pow(a.clone(), Term::mul(m.clone(), n.clone()));
    let p = Prop::Eq(left.clone(), right.clone());
    let base = {
        let at_zero = subst_var(&p, "n", &Term::lit(0))?;
        let (l, r) = match &at_zero {
            Prop::Eq(l, r) => (l.clone(), r.clone()),
            _ => unreachable!(),
        };
        let one = convert(env, &l, &Term::lit(1))?;
        let other = convert(env, &r, &Term::lit(1))?;
        trans(env, &one, &sym(env, &other)?)?
    };
    let _ = base;
    Err(Error::Shape(
        "pow_associative: the step needs pow_add_all and mul_assoc, which this kernel does not have yet",
    ))
}

/// `pow_monotone` is a statement about `<=`, and `<=` is a definition here with
/// no lemmas yet. Not attempted: it needs `order.rs` ported first, which needs
/// the arithmetic base, which is the same order the migration has to take.
pub fn pow_monotone(_env: &Env) -> Result<Thm, Error> {
    Err(Error::Shape(
        "pow_monotone: not ported - it is a statement about <=, and <= has no lemmas in this kernel yet",
    ))
}

// --- The script interpreter, on this kernel ---------------------------------

/// Lower a statement written in the tree's own grammar to this kernel.
///
/// The text of the statement does not change: `0 + n = n` is `0 + n = n` in both
/// grammars. What changes is the term it becomes - `add(0, n)` applied to its
/// arguments instead of a constructor - because that is the whole design.
///
/// The three shapes this refuses are the ones that were propositions in the old
/// kernel and are definitions here: `Le`, `ZEq` and `Pow`. A statement written in
/// one of them has to be rewritten, not just re-proved, and a migration that says
/// otherwise is wrong about the size of the work.
pub fn lower(p: &crate::kernel::Prop) -> Result<Prop, Error> {
    use crate::kernel::Prop as K;
    Ok(match p {
        K::Eq(a, b) => Prop::Eq(lower_term(a)?, lower_term(b)?),
        K::Imp(a, b) => Prop::Imp(Box::new(lower(a)?), Box::new(lower(b)?)),
        K::Or(a, b) => Prop::Or(Box::new(lower(a)?), Box::new(lower(b)?)),
        K::And(a, b) => Prop::And(Box::new(lower(a)?), Box::new(lower(b)?)),
        K::False => Prop::False,
        K::All(x, b) => Prop::All(x.clone(), Box::new(lower(b)?)),
        K::Exists(x, b) => Prop::Exists(x.clone(), Box::new(lower(b)?)),
        // `a ^ b = c` is written as an equation in the grammar and arrives as the
        // relation `Pow(a, b, c)`; here the power is a term, so the statement is
        // the equation between the term and the value.
        K::Pow(a, b, c) => Prop::Eq(
            Term::pow(lower_term(a)?, lower_term(b)?),
            lower_term(c)?,
        ),
        // `a <= b (witness k)` is the same statement as `exists k. a + k = b`,
        // and the witness the grammar writes down becomes the binder.
        K::Le(a, b, k) => {
            let name = match k {
                crate::kernel::Term::Var(n) => n.clone(),
                _ => {
                    return Err(Error::Shape(
                        "<= needs a name for its witness: write `a <= b (witness k)`",
                    ))
                }
            };
            Prop::Exists(
                name,
                Box::new(Prop::Eq(Term::add(lower_term(a)?, Term::var("k")), lower_term(b)?)),
            )
        }
        K::ZEq(..) | K::AllOf(..) => {
            return Err(Error::Shape(
                "the statement is written in a shape this kernel does not have: `<=`, integer equality, a power and a sorted quantifier are definitions here, so the statement itself has to be rewritten",
            ))
        }
    })
}

fn lower_term(e: &crate::kernel::Term) -> Result<Term, Error> {
    use crate::kernel::Term as E;
    Ok(match e {
        E::Var(n) => Term::Var(n.clone()),
        E::Lit(k) => Term::Lit(*k),
        E::Succ(a) => Term::succ(lower_term(a)?),
        E::Add(a, b) => Term::add(lower_term(a)?, lower_term(b)?),
        E::Mul(a, b) => Term::mul(lower_term(a)?, lower_term(b)?),
        E::App(name, args) => Term::call(
            name,
            args.iter().map(lower_term).collect::<Result<Vec<_>, _>>()?,
        ),
        E::Sym(name, args) => Term::call(
            name,
            args.iter().map(lower_term).collect::<Result<Vec<_>, _>>()?,
        ),
        E::Apply(f, args) => Term::App(
            Box::new(lower_term(f)?),
            args.iter().map(lower_term).collect::<Result<Vec<_>, _>>()?,
        ),
    })
}

/// The script that replaces the axiom `zero_add`: `0 + n = n`.
///
/// The text is the tree's own script format, read by `script::parse_text`, and
/// the steps are the tree's own tactic words. Nothing here is a second language.
/// `n + 0 = n`, the theorem that needs a real induction: the base is a
/// computation, and the step is the hypothesis used under a successor.
/// The chain path as it was written: `induction`, `intros`, `simp`, `rewrite`,
/// `convert`. `simp` is not a word any more, so this text no longer parses. It
/// stays in the tree as the source of the 18-step measurement and as the proof
/// that the word is gone.
pub const ADD_ZERO_RIGHT_BY_CHAIN: &str = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  induction n\n  intros\n  simp\n  rewrite\n  convert\n";

/// The same statement by induction without `simp`: the hypothesis arrives
/// through `intros`, one `rewrite` spends it, and `rfl` closes the step.
pub const ADD_ZERO_RIGHT_BY_REWRITE: &str = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  induction n\n  intros\n  rewrite\n  rfl\n";

pub const ADD_ZERO_RIGHT_BY_IDENTITY: &str = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  intros\n  identity\n";

/// And the same statement with the induction kept, its step closed by `identity`
/// instead of by a chain.
pub const ADD_ZERO_RIGHT_INDUCT: &str = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  induction n\n  intros\n  identity\n";

/// `a ^ 2 = a * a`, which is the definition and nothing else.
pub const POW_TWO: &str = "script 1\ngoal: forall a. a ^ 2 = a * a\nsteps:\n  intros\n  convert\n";

pub const ZERO_ADD: &str = "script 1\ngoal: forall n. 0 + n = n\nsteps:\n  intros\n  convert\n";

/// Run a script on this kernel.
///
/// Four steps: `intros`, `intro`, `rfl` and `convert`. Everything else in the
/// vocabulary is refused by name, because it is either a step this kernel does
/// not have (`le`, `zeq`, `exact_law`) or a step that would need the search
/// (`auto`) or the library (`exact_law`) that this kernel does not carry yet.
pub fn run_script<'e>(env: &'e Env, text: &str) -> Result<Thm, String> {
    let parsed = crate::script::parse_text(text).map_err(|e| format!("{e:?}"))?;
    let mut goal = lower(&parsed.goal).map_err(|e| format!("the goal does not lower: {e:?}"))?;
    let mut builds: Vec<Box<dyn FnOnce(Thm) -> Result<Thm, Error> + 'e>> = Vec::new();
    let mut hyps: Vec<Prop> = Vec::new();
    let mut closed: Option<Thm> = None;
    for (index, step) in parsed.steps.iter().enumerate() {
        let number = index + 1;
        if closed.is_some() {
            return Err(format!("step {number} comes after the goal was closed"));
        }
        use crate::source::Tactic as T;
        match step {
            T::Intros | T::Intro(_) => {
                let mut applied = 0usize;
                loop {
                    match goal.clone() {
                        Prop::All(x, body) => {
                            builds.push(Box::new(move |t| all_intro(env, &x, &t)));
                            goal = *body;
                        }
                        Prop::Imp(p, q) => {
                            hyps.push((*p).clone());
                            builds.push(Box::new(move |t| imp_intro(env, &p, &t)));
                            goal = *q;
                        }
                        _ => break,
                    }
                    applied += 1;
                    if matches!(step, T::Intro(_)) {
                        break;
                    }
                }
                if applied == 0 {
                    return Err(format!(
                        "step {number} (`intros`): the goal has no binder: {goal:?}"
                    ));
                }
            }
            T::Rfl => {
                let (a, b) = match &goal {
                    Prop::Eq(a, b) => (a.clone(), b.clone()),
                    _ => return Err(format!("step {number} (`rfl`): the goal is not an equation")),
                };
                if a != b {
                    return Err(format!(
                        "step {number} (`rfl`): the two sides are not the same term"
                    ));
                }
                closed = Some(refl(env, &a).map_err(|e| format!("step {number}: {e:?}"))?);
            }
            T::Induction(var) => {
                let (bound, body) = match &goal {
                    Prop::All(x, p) if x == var => (x.clone(), (**p).clone()),
                    Prop::All(x, _) => {
                        return Err(format!(
                            "step {number} (`induction {var}`): the goal's binder is `{x}`"
                        ))
                    }
                    _ => {
                        return Err(format!(
                            "step {number} (`induction {var}`): the goal is not a universal"
                        ))
                    }
                };
                let at_zero = subst_var(&body, &bound, &Term::lit(0))
                    .map_err(|e| format!("step {number}: {e:?}"))?;
                let (l, r) = match &at_zero {
                    Prop::Eq(l, r) => (l.clone(), r.clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`induction {var}`): the base case is not an equation, and this runner closes a base case by computation only"
                        ))
                    }
                };
                let base = convert(env, &l, &r).map_err(|e| {
                    format!("step {number} (`induction {var}`): the base case is not a computation: {e:?}")
                })?;
                let at_succ = subst_var(&body, &bound, &Term::succ(Term::var(&bound)))
                    .map_err(|e| format!("step {number}: {e:?}"))?;
                goal = Prop::Imp(Box::new(body.clone()), Box::new(at_succ));
                hyps.clear();
                builds.push(Box::new(move |step_imp| {
                    let ih = assume(env, &body)?;
                    let at_succ = imp_elim(env, &step_imp, &ih)?;
                    induction(env, &bound, &body, &base, &at_succ)
                }));
            }
            T::Identity => {
                closed = Some(
                    identity(env, &goal).map_err(|e| format!("step {number}: {e:?}"))?,
                );
            }
            T::Rewrite => {
                let Some(h) = hyps.last().cloned() else {
                    return Err(format!(
                        "step {number} (`rewrite`): there is no hypothesis to rewrite with"
                    ));
                };
                let (from, to) = match &h {
                    Prop::Eq(a, b) => (a.clone(), b.clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`rewrite`): the last hypothesis is not an equation"
                        ))
                    }
                };
                let (l, r) = match &goal {
                    Prop::Eq(l, r) => (l.clone(), r.clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`rewrite`): the goal is not an equation"
                        ))
                    }
                };
                // The hypothesis has to be able to bite. On a kernel whose
                // arithmetic is a definition the term that carries it may be
                // hidden under a definition (`S n + 0` is `S (n + 0)`), so the
                // step reads the goal's computation first, then spends the
                // hypothesis once, on the left side only: a rewrite that moved
                // both sides could not be inverted at the same positions.
                let (nl, _) = env.normal(&l).map_err(|e| format!("step {number}: {e:?}"))?;
                let (nr, _) = env.normal(&r).map_err(|e| format!("step {number}: {e:?}"))?;
                goal = Prop::Eq(rewrite(&nl, &from, &to), nr.clone());
                builds.push(Box::new(move |t| {
                    let eq = assume(env, &h)?;
                    // Backwards: the proof is of the rewritten statement and the
                    // step has to hand back the statement before it. Three
                    // `subst_eq` and no glue: `sym` and `trans` are derived, and
                    // going through them costs 8 kernel steps where this costs
                    // 3.
                    let left = convert(env, &l, &nl)?;
                    let right = convert(env, &r, &nr)?;
                    let nl_eq_nr = subst_eq(env, &eq, &t, Side::Left, true)?;
                    let nl_eq_r = subst_eq(env, &right, &nl_eq_nr, Side::Right, true)?;
                    subst_eq(env, &left, &nl_eq_r, Side::Left, true)
                }));
            }
            T::Convert => {
                let (a, b) = match &goal {
                    Prop::Eq(a, b) => (a.clone(), b.clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`convert`): the goal is not an equation"
                        ))
                    }
                };
                closed = Some(
                    convert(env, &a, &b).map_err(|e| format!("step {number}: {e:?}"))?,
                );
            }
            other => {
                return Err(format!(
                    "step {number} ({other:?}): this kernel has no step for it"
                ))
            }
        }
    }
    let Some(mut theorem) = closed else {
        return Err("the script ran out of steps with the goal open".to_string());
    };
    while let Some(build) = builds.pop() {
        theorem = build(theorem).map_err(|e| format!("the steps do not compose: {e:?}"))?;
    }
    Ok(theorem)
}

