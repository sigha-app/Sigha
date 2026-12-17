//! The kernel: 43 rules, in three lists.
//!
//! - **Arithmetic axioms (18).** The four equations that define `+` and `*`,
//!   the successor's three, `succ_ne_zero` and `lit_ne`, the four that write a
//!   power as `a ^ b = c` and open it again, and the signs whose meaning is
//!   an equation: `<=` as `a + k = b`, the ceiling, and equality of integer
//!   pairs. Division with remainder is a definition in `divmod` now, not a
//!   rule. Not one of them
//!   says a fact about `+`, `*` or `<=`; each is the meaning of a sign. They
//!   are listed as strings in `peano::TRUSTED`.
//! - **Logic rules (24).** `assume`, `refl`, `sym`, `trans`, `add_congr`,
//!   `mul_congr`, `subst_eq`, `all_elim`, `all_intro`,
//!   `all_intro_of`, `induction`, `imp_intro`, `imp_elim`, `or_intro_left`,
//!   `or_intro_right`, `or_elim`, `and_intro`, `and_elim_left`, `and_elim_right`,
//!   `false_elim`, `exists_intro`, `exists_elim`, `convert`, `induction_on` and
//!   `identity`, which decides an equation between two polynomial terms by their
//!   common normal form.
//!   These are the rules a proof
//!   is built *with* rather than facts it is built *about*. Fourteen of them
//!   live only here; the other eleven are also listed in `peano::TRUSTED`,
//!   because a caller asks for them by name.
//!
//!   The last two are the inductive pair, and each one is here because the other
//!   cannot do its work. `convert` is the rule that reads computation:
//!   `Eq(a, b)` when the two terms have the same normal form under delta and
//!   iota, which is the only way a defining equation of a recursive function
//!   reaches a proof - without it the equations hold outside the kernel and a
//!   proof about a function is a proof about an opaque name. `induction_on` is
//!   the elimination principle of a declared inductive type, general in the
//!   signature: one premise per constructor. Without it every new type would
//!   need its own rule and the pin would grow with every declaration, which is
//!   the one thing a finite trusted base cannot afford. The two together are
//!   what makes "declare a list, define a function on it, prove a property by
//!   structural induction" a theorem of this kernel instead of a derivation
//!   above it. The positivity and termination checks those two rules rest on are
//!   in `data`, and are named there as the trusted part of it.
//!
//! **The layering discipline.** A congruence at level n is proved by induction
//!   on the coordinates of level n - 1, and never by normalization. The levels are
//!   the successor, then `+`, then `*`, then the coordinates of an element, then
//!   the matrix above those coordinates, and each one is proved from the one
//!   below it. The reason is measured. A normal form grows with the nesting of the
//!   products it has to distribute, and the levels are exactly that nesting: the
//!   same product congruence costs 6,608 steps when its coordinates are variables
//!   and 31,712 when they are products, so one more level multiplies the cost by
//!   about five, while the count of monomials on its own is close to linear (167,
//!   398 and 697 steps for one, two and three of them). A congruence that goes
//!   through the level below pays that multiplication once per level and no more:
//!   the element product lift, built from four integer product congruences, costs
//!   39,283 steps. The lane that took the normal-form route instead reports
//!   2,389,317 steps for the congruence one level above that, sixty times the
//!   layered figure - that one is their measurement and not repeated here, and it
//!   is the number this discipline exists to avoid paying. The direct route pays
//!   it in search instead: `mul_real_is_associative` reaches its goal through
//!   `prove` at depth eight and a budget of four thousand, at 131,253 steps and
//!   78,924 kB, and the same statement written out by hand - every product
//!   distributed explicitly, the two flat sums compared by `sum_equal`, no search
//! - costs 74,043 steps at 86,960 kB. So the direct route is 57,210 steps
//!   cheaper written out, and still dearer than the coordinate route it was meant
//!   to replace. A lane is held to the rule: a theorem that normalizes across a
//!   level is sent back, and these numbers are what it is sent back with.
//!
//! - **Numeral computation (1).** `eval_lit`, which computes a numeral sum or
//!   product and refuses to overflow.
//!
//! 18 + 24 + 1 = 43. `divmod`'s three and `ceil`'s three are compositions over
//! `and_intro` and its two halves rather than axioms - division with remainder is
//! a definition in `divmod` now, and `ceil_intro` builds the ceiling conjunction
//! out of `and_intro` - so they are not in these three lists, and the trusted
//! base is forty-three however many public functions end in `conclude`. The
//! `trusted_lists` tests at the bottom of this file pin the
//! three numbers, the total, and the names: they read this file's own source, so a
//! `pub fn` that builds a theorem and is not in one of the three lists fails them,
//! and a name in a list that has no `pub fn` fails them too. They are unit tests in
//! `src/` and not a file in `tests/` because the claims matrix refuses a test in
//! `tests/` that is not a cell's evidence. `peano::TRUSTED` is not the whole list
//! and never was: it names 29 of the 43, and neither of the inductive two.

use std::ops::{Add, Mul};

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Expr {
    Var(String),
    Lit(u128),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    /// The successor of a term.
    Succ(Box<Expr>),
    /// `f(a, b)`: a definition applied to its arguments.
    ///
    /// No rule of this module has a case for this shape, and none needs one: a
    /// definition is notation, not an axiom, so `defs::Defs::expand` rewrites
    /// every application to the body it names before a rule sees the term. The
    /// check that this actually happened is in `mk`: a theorem may not mention
    /// a definition name, so an unexpanded definition cannot reach a proof.
    App(String, Vec<Expr>),
    /// `t(a, b)`: a term applied to arguments.
    ///
    /// `App` names a definition and `Sym` names a symbol of the inductive
    /// environment; both are applied by name. This is the third way: the head is
    /// a term of its own, so a *variable* of function type can be applied, which
    /// is what a statement that quantifies over a map needs. No rule of this
    /// module has a case for this shape either: `refl`, `sym`, `trans` and the
    /// congruence rules are all generic over `Expr`, and substitution goes into
    /// the head and the arguments.
    Apply(Box<Expr>, Vec<Expr>),
    /// `f(a, b)`: a symbol of the inductive environment - a constructor of a
    /// declared type applied to its arguments, or a function defined by
    /// structural recursion on one.
    ///
    /// Separate from `App` on purpose. `App` is a definition name, and `mk`
    /// refuses one in a theorem, which is what keeps `defs` notation-only; a
    /// `Sym` is a symbol with a meaning in `data::Env`, and the two rules that
    /// accept one (`convert` and `induction_on`) validate it against that
    /// environment before a theorem is made. A constructor value has to be
    /// writable in a proposition - `All(xs, Eq(append(nil, xs), xs))` is the
    /// shape every structural induction has - so it cannot be a name the kernel
    /// refuses.
    Sym(String, Vec<Expr>),
}
impl Expr {
    pub fn var(n: &str) -> Expr {
        Expr::Var(n.to_string())
    }
    pub fn lit(n: u128) -> Expr {
        Expr::Lit(n)
    }
}
impl Add for Expr {
    type Output = Expr;
    fn add(self, o: Expr) -> Expr {
        Expr::Add(Box::new(self), Box::new(o))
    }
}
impl Mul for Expr {
    type Output = Expr;
    fn mul(self, o: Expr) -> Expr {
        Expr::Mul(Box::new(self), Box::new(o))
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Prop {
    Eq(Expr, Expr),
    /// `Le(a, b, k)` is the proposition `a + k = b`, with the witness written
    /// down. That is the definition of `<=` on the naturals: `a <= b` exactly
    /// when some `k` makes `a + k = b`. There is no rule that assumes an
    /// inequality; `le_intro`/`le_elim` only read the equation behind it.
    Le(Expr, Expr, Expr),
    /// `ZEq(a, b, c, d)` is `a + d = c + b`: the integer `a - b` is the integer
    /// `c - d`.
    ///
    /// The equation is the whole meaning, and `z_intro`/`z_elim` are its two
    /// directions, so this says nothing about integers that the naturals do not
    /// already prove. The pair is display: a theorem about two pairs states the
    /// equation between naturals that makes them the same integer, and `z_elim`
    /// hands that equation back.
    ZEq(Expr, Expr, Expr, Expr),
    /// `Imp(p, q)`: `p` implies `q`.
    ///
    /// The arrow is a proposition, not a side context. `induction` substitutes
    /// into the statement it inducts over, so a statement with a hypothesis
    /// inside it has to be a `Prop` or the rule cannot quantify over it.
    /// `imp_intro` and `imp_elim` are its two directions, and neither invents
    /// anything: the hypothesis discharged is one the premise carries, and the
    /// antecedent applied to is the one the arrow names.
    Imp(Box<Prop>, Box<Prop>),
    /// `Or(p, q)`: `p` or `q`.
    ///
    /// A disjunction says one of the two holds and does not say which, which is
    /// why it has two introductions and one elimination that needs both
    /// branches. That elimination is the whole of what a case split is:
    /// `or_intro_left` and `or_intro_right` are the two ways in, `or_elim` is
    /// the way out, and the way out cannot be derived from the ways in.
    Or(Box<Prop>, Box<Prop>),
    /// `And(p, q)`: `p` and `q`.
    ///
    /// A conjunction says both hold, so it takes two proofs to state and gives
    /// either half back. `and_intro` carries both, `and_elim_left` and
    /// `and_elim_right` name the half they return; none of them guesses.
    And(Box<Prop>, Box<Prop>),
    /// `False`: the proposition with no proof.
    ///
    /// Nothing constructs one except a hypothesis and the rules that refute
    /// something (`succ_ne_zero`). `false_elim` is the way out: from `False`,
    /// any proposition at all, which is the only thing `False` is for.
    False,
    /// `Pow(a, b, c)` is `a ^ b = c`.
    ///
    /// There is no `^` in a term, so this shape is the only way to say a power.
    /// `pow_zero` and `pow_succ` build one; `pow_zero_inv` and `pow_succ_inv`
    /// open one, and the second opens it to an existential because the exponent
    /// below the successor is not a term the rule can name.
    Pow(Expr, Expr, Expr),
    /// `All(x, p)` binds `x` in `p`. A binder that shadows a name being
    /// substituted is refused, never renamed.
    ///
    /// This is the quantifier over the naturals, and it is what it always was.
    /// It carries no domain because the only domain the kernel had was `Nat`;
    /// [`Prop::AllOf`] is the quantifier that says which domain it ranges over.
    All(String, Box<Prop>),
    /// `AllOf(domain, xs, p)` binds every name in `xs` in `p`, and they range
    /// over `domain`.
    ///
    /// The domain is written down because a quantifier that does not say what it
    /// ranges over is a statement whose type is a guess: the integers are a pair
    /// of naturals, so a statement about them binds two names, and a declared
    /// inductive binds one. `All` keeps its meaning - quantification over `Nat` -
    /// so nothing written against it moves; this is the second quantifier, not a
    /// replacement.
    AllOf(String, Vec<String>, Box<Prop>),
    /// `Exists(x, p)` binds `x` in `p`: some term for `x` makes `p` true, and
    /// which term it is stays inside the proof.
    ///
    /// `exists_intro` takes the witness, so the rule that states an existential
    /// is the one that knows it. `exists_elim` opens one by assuming the body at
    /// a variable of its own, and refuses when that variable escapes into the
    /// goal or into another hypothesis: the eigenvariable condition is the whole
    /// of what keeps the elimination from pretending it knows the witness.
    Exists(String, Box<Prop>),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// A rule was applied to premises that do not have the shape it needs.
    Shape(&'static str),
    /// The middle terms of a transitivity step differ.
    Mismatch(&'static str),
    /// A numeral computation was claimed wrongly or would overflow u128.
    Numeral(&'static str),
}

/// hyps |- concl. Fields are private: only this module can build one.
#[derive(Clone, Debug)]
pub struct Thm {
    hyps: Vec<Prop>,
    concl: Prop,
    steps: usize,
    pub(crate) trace: Option<std::sync::Arc<crate::recorder::Step>>,
    /// Whether a search closed part of this derivation instead of a proof the
    /// tree wrote. `prove` sets it on what it returns and every rule carries it
    /// up from its premises, so a theorem built on a search says so however far
    /// above the search the final rule is. It is bookkeeping, not a check: no
    /// rule reads it, and a theorem is still a theorem either way.
    prover: bool,
}
impl Thm {
    pub fn hyps(&self) -> &[Prop] {
        &self.hyps
    }
    pub fn concl(&self) -> &Prop {
        &self.concl
    }
    /// Whether a search closed part of this derivation: `prove` answered a goal
    /// that the tree did not write a proof for, and the answer is above this
    /// theorem somewhere.
    pub fn prover_backed(&self) -> bool {
        self.prover
    }

    /// Mark this theorem as built on a search, and everything composed from it.
    pub(crate) fn mark_prover_backed(mut self) -> Thm {
        self.prover = true;
        self
    }

    /// The rule applications that built this theorem, counted where they happen:
    /// a hypothesis is one, and every rule is one more than the premises it was
    /// given. A theorem that got cheaper to build says so here.
    pub fn steps(&self) -> usize {
        match self.trace.as_deref() {
            Some(root) => crate::recorder::distinct_steps(root),
            None => self.steps,
        }
    }

    /// The rule applications in the derivation, counting a premise once per use.
    ///
    /// This was what `steps` returned. A theorem that uses one lemma three times
    /// reports three times that lemma here and once in `steps`, and the difference
    /// is the sharing: the derivation holds one copy.
    pub fn occurrences(&self) -> usize {
        self.steps
    }

    /// Whether the derivation behind this theorem can be emitted.
    ///
    /// `trace_complete` answers `Ok` for a theorem with no derivation at all,
    /// because no derivation is not a hole in one. This says which of the three
    /// states the theorem is in: emittable, a derivation with a hole, or no
    /// derivation to emit.
    pub fn derivation_state(&self) -> &'static str {
        match self.trace.as_deref() {
            None => "no-derivation",
            Some(_) => match crate::recorder::trace_complete(self) {
                Ok(()) => "emittable",
                Err(_) => "hole",
            },
        }
    }

    /// The rule applications behind this theorem, by rule name, counted once
    /// per use. Empty when the derivation was not recorded.
    pub fn rule_uses(&self) -> Vec<(&'static str, usize)> {
        match self.trace.as_deref() {
            Some(root) => crate::recorder::rule_uses(root),
            None => Vec::new(),
        }
    }
    /// Whether the recorded derivation is complete: every rule application in
    /// it has a record of what it was applied to. `Ok(())` when it is, and the
    /// reason it is not when it is not. A proof measured through a derivation
    /// that is not complete is measured through part of itself.
    pub fn trace_complete(&self) -> Result<(), &'static str> {
        crate::recorder::trace_complete(self)
    }

    /// The nodes in the conclusion, so a statement that grew is a number and not
    /// a diff nobody reads.
    pub fn goal_size(&self) -> usize {
        prop_size(&self.concl)
    }
    /// The one line every proof test prints. `cargo xtask test-measurements`
    /// reads it and `gates/test-measurements.tsv` holds what it read.
    pub fn measure_line(&self) -> String {
        format!(
            "assumptions={} goal_size={} kernel_steps={}",
            self.hyps.len(),
            self.goal_size(),
            self.steps
        )
    }
}

/// Every node of a statement, counted the same way for every test.
fn prop_size(p: &Prop) -> usize {
    1 + match p {
        Prop::Eq(a, b) => expr_size(a) + expr_size(b),
        Prop::Le(a, b, k) => expr_size(a) + expr_size(b) + expr_size(k),
        Prop::ZEq(a, b, c, d) => expr_size(a) + expr_size(b) + expr_size(c) + expr_size(d),
        Prop::Pow(a, b, c) => expr_size(a) + expr_size(b) + expr_size(c),
        Prop::Imp(a, b) | Prop::Or(a, b) | Prop::And(a, b) => prop_size(a) + prop_size(b),
        Prop::All(_, a) | Prop::Exists(_, a) => prop_size(a),
        Prop::AllOf(_, xs, a) => xs.len() + prop_size(a),
        Prop::False => 0,
    }
}

fn expr_size(e: &Expr) -> usize {
    1 + match e {
        Expr::Var(_) | Expr::Lit(_) | Expr::App(_, _) => 0,
        Expr::Apply(f, args) => expr_size(f) + args.iter().map(expr_size).sum::<usize>(),
        Expr::Succ(a) => expr_size(a),
        Expr::Add(a, b) | Expr::Mul(a, b) => expr_size(a) + expr_size(b),
        Expr::Sym(_, args) => args.iter().map(expr_size).sum(),
    }
}
/// Does the term still name a definition? Every term the kernel holds must be
/// `App`-free: `defs` unfolds before a term gets here, and a name the kernel has
/// not unfolded is a name whose meaning it has not checked.
fn names_definition(e: &Expr) -> bool {
    match e {
        Expr::Var(_) | Expr::Lit(_) => false,
        Expr::Succ(a) => names_definition(a),
        Expr::Add(a, c) | Expr::Mul(a, c) => names_definition(a) || names_definition(c),
        // a name is a name whether or not it has arguments
        Expr::App(_, _) => true,
        // a symbol of the inductive environment is not a definition name: the
        // two rules that accept one check it against the environment itself
        Expr::Sym(_, args) => args.iter().any(names_definition),
        // the head can be a variable, and a variable is not a definition name
        Expr::Apply(f, args) => names_definition(f) || args.iter().any(names_definition),
    }
}
fn names_definition_in(p: &Prop) -> bool {
    match p {
        Prop::Eq(a, c) => names_definition(a) || names_definition(c),
        Prop::Le(a, c, k) => [a, c, k].iter().any(|e| names_definition(e)),
        Prop::ZEq(a, b, c, d) => [a, b, c, d].iter().any(|e| names_definition(e)),
        Prop::Imp(p, q) => names_definition_in(p) || names_definition_in(q),
        Prop::Or(p, q) => names_definition_in(p) || names_definition_in(q),
        Prop::And(p, q) => names_definition_in(p) || names_definition_in(q),
        Prop::False => false,
        Prop::All(_, body) | Prop::AllOf(_, _, body) => names_definition_in(body),
        Prop::Exists(_, body) => names_definition_in(body),
        Prop::Pow(a, b, c) => [a, b, c].iter().any(|e| names_definition(e)),
    }
}
/// The one place a theorem is made, and the one place a definition name is kept
/// out of one.
fn check(hyps: &[Prop], concl: &Prop) -> Result<(), Error> {
    if hyps.iter().any(names_definition_in) || names_definition_in(concl) {
        return Err(Error::Shape(
            "a theorem may not name a definition: unfold it with defs::Defs::expand first",
        ));
    }
    Ok(())
}

/// The one way a rule builds a theorem: the hypotheses are the union of the
/// premises' hypotheses, minus anything discharged here. A rule chooses its
/// conclusion; it never assembles a hypothesis list of its own.
fn conclude(premises: &[&Thm], discharged: &[Prop], concl: Prop) -> Result<Thm, Error> {
    let mut hyps: Vec<Prop> = Vec::new();
    for t in premises {
        for h in &t.hyps {
            if discharged.contains(h) || hyps.contains(h) {
                continue;
            }
            hyps.push(h.clone());
        }
    }
    check(&hyps, &concl)?;
    let steps = 1 + premises.iter().map(|t| t.steps).sum::<usize>();
    Ok(Thm {
        hyps,
        concl,
        steps,
        trace: None,
        prover: premises.iter().any(|t| t.prover),
    })
}

/// `p |- p`: the one place a hypothesis enters a theorem.
fn hypothesis(p: Prop) -> Result<Thm, Error> {
    check(std::slice::from_ref(&p), &p)?;
    Ok(Thm {
        hyps: vec![p.clone()],
        concl: p,
        steps: 1,
        trace: None,
        prover: false,
    })
}
fn b(e: &Expr) -> Box<Expr> {
    Box::new(e.clone())
}

pub fn assume(p: Prop) -> Result<Thm, Error> {
    hypothesis(p)
}
pub fn refl(e: &Expr) -> Result<Thm, Error> {
    conclude(&[], &[], Prop::Eq(e.clone(), e.clone()))
}
pub fn sym(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::Eq(a, c) => conclude(&[t], &[], Prop::Eq(c.clone(), a.clone())),
        _ => Err(Error::Shape("sym needs an equation")),
    }
}
pub fn trans(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, m1) = match &t1.concl {
        Prop::Eq(a, m) => (a, m),
        _ => return Err(Error::Shape("trans needs two equations")),
    };
    let (m2, c) = match &t2.concl {
        Prop::Eq(m, c) => (m, c),
        _ => return Err(Error::Shape("trans needs two equations")),
    };
    if m1 != m2 {
        return Err(Error::Mismatch("trans: the middle terms differ"));
    }
    conclude(&[t1, t2], &[], Prop::Eq(a.clone(), c.clone()))
}
pub fn add_congr(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    match (&t1.concl, &t2.concl) {
        (Prop::Eq(a, b1), Prop::Eq(c, d)) => conclude(
            &[t1, t2],
            &[],
            Prop::Eq(Expr::Add(b(a), b(c)), Expr::Add(b(b1), b(d))),
        ),
        _ => Err(Error::Shape("add_congr needs two equations")),
    }
}
pub fn mul_congr(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    match (&t1.concl, &t2.concl) {
        (Prop::Eq(a, b1), Prop::Eq(c, d)) => conclude(
            &[t1, t2],
            &[],
            Prop::Eq(Expr::Mul(b(a), b(c)), Expr::Mul(b(b1), b(d))),
        ),
        _ => Err(Error::Shape("mul_congr needs two equations")),
    }
}
/// `a + k = b  |-  a <= b`, with `k` the witness the inequality is read with.
pub fn le_intro(a: &Expr, b: &Expr, k: &Expr, proof: &Thm) -> Result<Thm, Error> {
    let want = Prop::Eq(a.clone() + k.clone(), b.clone());
    if *proof.concl() != want {
        return Err(Error::Mismatch("le_intro: the proof is not a + k = b"));
    }
    conclude(&[proof], &[], Prop::Le(a.clone(), b.clone(), k.clone()))
}

/// `a <= b  |-  a + k = b`, the equation behind the inequality.
pub fn le_elim(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::Le(a, b, k) => conclude(&[t], &[], Prop::Eq(a.clone() + k.clone(), b.clone())),
        _ => Err(Error::Shape("le_elim needs a <= b")),
    }
}

/// `a <= c*k`, `c*k <= a + e` and `e + 1 = k`  |-  `Ceil(a, k, c, e)`.
///
/// The three premises are the whole meaning: `c*k` covers `a`, it is within
/// `e` of not doing so, and `e` is one less than the divisor. Nothing about
/// `+`, `*` or `<=` is assumed beyond them.
pub fn ceil_intro(
    a: &Expr,
    k: &Expr,
    c: &Expr,
    e: &Expr,
    up: &Thm,
    down: &Thm,
    ek: &Thm,
) -> Result<Thm, Error> {
    let ck = c.clone() * k.clone();
    let ae = a.clone() + e.clone();
    // Both sides of both inequalities are checked, and the witnesses are the
    // ones the premises proved: a witness the rule invents is a witness nothing
    // stands behind, and `le_elim` would hand back the equation it makes up.
    let u = match up.concl() {
        Prop::Le(l, r, w) if l == a && r == &ck => w.clone(),
        _ => {
            return Err(Error::Mismatch(
                "ceil_intro: the first premise is not a <= c*k",
            ))
        }
    };
    let d = match down.concl() {
        Prop::Le(l, r, w) if l == &ck && r == &ae => w.clone(),
        _ => {
            return Err(Error::Mismatch(
                "ceil_intro: the second premise is not c*k <= a + e",
            ))
        }
    };
    if *ek.concl() != Prop::Eq(Expr::Succ(b(e)), k.clone()) {
        return Err(Error::Mismatch(
            "ceil_intro: e is not one less than the divisor",
        ));
    }
    // `ek` stays in the premises: the ceiling is the conjunction, but the
    // theorem carries the same three premises it always did, so a hypothesis
    // `ek` was proved under is still a hypothesis of the result.
    conclude(&[up, down, ek], &[], ceil_prop(a, k, c, e, &u, &d))
}

/// The ceiling as the conjunction its two inequalities make: `a <= c*k` and
/// `c*k <= a + e`, with `u` and `d` the witnesses they carry.
///
/// `e + 1 = k` is not a conjunct. It is checked by `ceil_intro` and stays among
/// the premises, so a statement that says only the two inequalities says exactly
/// what `Prop::Ceil` said before it was an `And`.
pub fn ceil_prop(a: &Expr, k: &Expr, c: &Expr, e: &Expr, u: &Expr, d: &Expr) -> Prop {
    let ck = c.clone() * k.clone();
    Prop::And(
        Box::new(Prop::Le(a.clone(), ck.clone(), u.clone())),
        Box::new(Prop::Le(ck, a.clone() + e.clone(), d.clone())),
    )
}

/// The six parts of a ceiling, or `None` when the statement is not one.
pub fn ceil_parts(p: &Prop) -> Option<(Expr, Expr, Expr, Expr, Expr, Expr)> {
    let (l, r) = match p {
        Prop::And(l, r) => (l, r),
        _ => return None,
    };
    let (a, ck, u) = match &**l {
        Prop::Le(a, ck, u) => (a.clone(), ck.clone(), u.clone()),
        _ => return None,
    };
    let (ck2, ae, d) = match &**r {
        Prop::Le(x, y, z) => (x.clone(), y.clone(), z.clone()),
        _ => return None,
    };
    if ck != ck2 {
        return None;
    }
    let (c, k) = match &ck {
        Expr::Mul(c, k) => ((**c).clone(), (**k).clone()),
        _ => return None,
    };
    let e = match &ae {
        Expr::Add(x, y) if **x == a => (**y).clone(),
        _ => return None,
    };
    Some((a, k, c, e, u, d))
}

/// `a <= c*k`: the multiple covers the dividend.
pub fn ceil_up(t: &Thm) -> Result<Thm, Error> {
    match ceil_parts(t.concl()) {
        Some((a, k, c, _, u, _)) => conclude(&[t], &[], Prop::Le(a, c * k, u)),
        None => Err(Error::Shape("ceil_up needs a ceiling")),
    }
}

/// `c*k <= a + e`: the multiple is not one whole `k` too large.
pub fn ceil_down(t: &Thm) -> Result<Thm, Error> {
    match ceil_parts(t.concl()) {
        Some((a, k, c, e, _, d)) => conclude(&[t], &[], Prop::Le(c * k, a + e, d)),
        None => Err(Error::Shape("ceil_down needs a ceiling")),
    }
}

/// `a + d = c + b  |-  ZEq(a, b, c, d)`: the integer `a - b` is `c - d`.
pub fn z_intro(a: &Expr, b: &Expr, c: &Expr, d: &Expr, proof: &Thm) -> Result<Thm, Error> {
    let want = Prop::Eq(a.clone() + d.clone(), c.clone() + b.clone());
    if *proof.concl() != want {
        return Err(Error::Mismatch("z_intro: the proof is not a + d = c + b"));
    }
    conclude(
        &[proof],
        &[],
        Prop::ZEq(a.clone(), b.clone(), c.clone(), d.clone()),
    )
}

/// `ZEq(a, b, c, d)  |-  a + d = c + b`: the equation behind the integer equality.
pub fn z_elim(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::ZEq(a, b, c, d) => conclude(
            &[t],
            &[],
            Prop::Eq(a.clone() + d.clone(), c.clone() + b.clone()),
        ),
        _ => Err(Error::Shape("z_elim needs an equality of two integers")),
    }
}

/// `q` under the hypothesis `p`  |-  `p -> q`, and `p` is no longer a
/// hypothesis of the result.
///
/// The hypothesis has to be one the premise carries: discharging a proposition
/// nothing assumed would give `p -> q` for any `p` at all, which is the arrow
/// equivalent of a witness the rule invents.
pub fn imp_intro(p: &Prop, t: &Thm) -> Result<Thm, Error> {
    if !t.hyps.contains(p) {
        return Err(Error::Mismatch(
            "imp_intro: the premise does not carry the hypothesis it discharges",
        ));
    }
    conclude(
        &[t],
        std::slice::from_ref(p),
        Prop::Imp(Box::new(p.clone()), Box::new(t.concl.clone())),
    )
}

/// `p -> q` and a proof of `p`  |-  `q`.
///
/// The proof has to be of the proposition the arrow names: an arrow is applied
/// to its antecedent, not to whatever theorem is nearest.
pub fn imp_elim(t: &Thm, s: &Thm) -> Result<Thm, Error> {
    let (p, q) = match &t.concl {
        Prop::Imp(p, q) => (p, q),
        _ => return Err(Error::Shape("imp_elim needs an implication")),
    };
    if s.concl != **p {
        return Err(Error::Mismatch(
            "imp_elim: the antecedent is not the proposition proved",
        ));
    }
    conclude(&[t, s], &[], (**q).clone())
}

/// `p`  |-  `p or q`.
///
/// Either side states the disjunction, and neither has to say which side is
/// true, because a disjunction does not say that.
pub fn or_intro_left(t: &Thm, q: &Prop) -> Result<Thm, Error> {
    conclude(
        &[t],
        &[],
        Prop::Or(Box::new(t.concl.clone()), Box::new(q.clone())),
    )
}

/// `q`  |-  `p or q`.
pub fn or_intro_right(p: &Prop, t: &Thm) -> Result<Thm, Error> {
    conclude(
        &[t],
        &[],
        Prop::Or(Box::new(p.clone()), Box::new(t.concl.clone())),
    )
}

/// `p or q`, `p -> r`, `q -> r`  |-  `r`: the case split.
///
/// The two branches have to start from the two disjuncts and end at the same
/// proposition. Anything else is not a split: a branch that starts from some
/// other proposition was not reached by assuming either side, and two branches
/// that end somewhere different prove nothing that can be written down outside
/// the split.
pub fn or_elim(t: &Thm, left: &Thm, right: &Thm) -> Result<Thm, Error> {
    let (p, q) = match &t.concl {
        Prop::Or(p, q) => (p, q),
        _ => return Err(Error::Shape("or_elim needs a disjunction")),
    };
    let (left_from, left_to) = match &left.concl {
        Prop::Imp(a, c) => (a, c),
        _ => {
            return Err(Error::Shape(
                "or_elim needs an implication on the left branch",
            ))
        }
    };
    let (right_from, right_to) = match &right.concl {
        Prop::Imp(a, c) => (a, c),
        _ => {
            return Err(Error::Shape(
                "or_elim needs an implication on the right branch",
            ))
        }
    };
    if **left_from != **p {
        return Err(Error::Mismatch(
            "or_elim: the left branch does not start from the left disjunct",
        ));
    }
    if **right_from != **q {
        return Err(Error::Mismatch(
            "or_elim: the right branch does not start from the right disjunct",
        ));
    }
    if left_to != right_to {
        return Err(Error::Mismatch(
            "or_elim: the branches prove different propositions",
        ));
    }
    conclude(&[t, left, right], &[], (**left_to).clone())
}

/// `p`, `q`  |-  `p and q`.
///
/// Both proofs are carried and neither is dropped: a conjunction is as strong
/// as its two halves together, so it takes both to make one.
pub fn and_intro(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    conclude(
        &[t1, t2],
        &[],
        Prop::And(Box::new(t1.concl.clone()), Box::new(t2.concl.clone())),
    )
}

/// `p and q`  |-  `p`.
pub fn and_elim_left(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::And(p, _) => conclude(&[t], &[], (**p).clone()),
        _ => Err(Error::Shape("and_elim_left needs a conjunction")),
    }
}

/// `p and q`  |-  `q`.
pub fn and_elim_right(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::And(_, q) => conclude(&[t], &[], (**q).clone()),
        _ => Err(Error::Shape("and_elim_right needs a conjunction")),
    }
}

/// `False`  |-  `p`: ex falso, for any `p` at all.
///
/// This is the only way out of `False`, and it invents nothing: the theorem it
/// returns carries every hypothesis the proof of `False` carried, so a caller
/// gets a conditional fact, not a free one.
pub fn false_elim(t: &Thm, p: &Prop) -> Result<Thm, Error> {
    match &t.concl {
        Prop::False => conclude(&[t], &[], p.clone()),
        _ => Err(Error::Shape("false_elim needs a proof of False")),
    }
}

/// `S(a) = 0`  |-  `False`: zero is not a successor.
///
/// This is a Peano axiom, and it is the one the arithmetic list was missing. The
/// seventeen rules could add, multiply, cancel, divide and take ceilings, and not
/// one of them could refute `S(a) = 0`, so `False` was unreachable and a negation
/// was statable and unprovable.
pub fn succ_ne_zero(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::Eq(Expr::Succ(_), Expr::Lit(0)) => conclude(&[t], &[], Prop::False),
        _ => Err(Error::Shape("succ_ne_zero needs S(a) = 0")),
    }
}

/// `p[x := t]`  |-  `exists x. p`, with `t` the witness.
///
/// The premise has to be the body at the witness: a theorem about something else
/// is not a witness for this existential, and the rule that states an existential
/// is the one that knows which term made it true.
pub fn exists_intro(p: &Prop, name: &str, witness: &Expr, t: &Thm) -> Result<Thm, Error> {
    let expected = subst(p, name, witness)?;
    if *t.concl() != expected {
        return Err(Error::Mismatch(
            "exists_intro: the premise is not the body at the witness",
        ));
    }
    conclude(
        &[t],
        &[],
        Prop::Exists(name.to_string(), Box::new(p.clone())),
    )
}

/// `exists x. p` and a proof of `q` under `p[x := fresh]`  |-  `q`.
///
/// `fresh` has to be fresh: if it occurs in `q` the conclusion would be about the
/// invented variable rather than about the existential, and if it occurs in
/// another hypothesis the branch was not working under the existential alone.
/// Both refusals are what make the elimination sound, and both are checked.
pub fn exists_elim(t: &Thm, fresh: &str, branch: &Thm) -> Result<Thm, Error> {
    let (name, body) = match t.concl() {
        Prop::Exists(name, body) => (name, body),
        _ => return Err(Error::Shape("exists_elim needs an existential")),
    };
    let assumed = subst(body, name, &Expr::var(fresh))?;
    if !branch.hyps().contains(&assumed) {
        return Err(Error::Mismatch(
            "exists_elim: the branch does not assume the body at the fresh name",
        ));
    }
    if mentions(branch.concl(), fresh) {
        return Err(Error::Mismatch(
            "exists_elim: the fresh name occurs in the goal",
        ));
    }
    let rest: Vec<Prop> = branch
        .hyps()
        .iter()
        .filter(|h| **h != assumed)
        .cloned()
        .collect();
    if rest.iter().any(|h| mentions(h, fresh)) {
        return Err(Error::Mismatch(
            "exists_elim: the fresh name occurs in another hypothesis",
        ));
    }
    conclude(&[t, branch], &[assumed], branch.concl().clone())
}

/// `Lit m = Lit n`  |-  `False`, for two different numerals.
///
/// The numerals are the kernel's own constants, so two different ones are
/// different, and this is the rule that says so. It is arithmetic, not logic:
/// `succ_ne_zero` refutes `S(a) = 0` and cannot refute `1 = 2`, because `Lit 1`
/// is not syntactically `S(_)`.
///
/// The refusal when the two numerals are equal is the whole of its soundness.
/// `Lit m = Lit m` is true, so concluding `False` from it would make the kernel
/// inconsistent.
pub fn lit_ne(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::Eq(Expr::Lit(m), Expr::Lit(n)) => {
            if m == n {
                return Err(Error::Mismatch(
                    "lit_ne: the two numerals are equal, so there is nothing to refute",
                ));
            }
            conclude(&[t], &[], Prop::False)
        }
        _ => Err(Error::Shape(
            "lit_ne needs an equation between two numerals",
        )),
    }
}

/// Which side of an equation a substitution rewrites.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    Left,
    Right,
    Both,
}

/// Does the term name this variable anywhere?
fn expr_mentions(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Var(n) => n == name,
        Expr::Lit(_) => false,
        Expr::Succ(a) => expr_mentions(a, name),
        Expr::Add(a, b) | Expr::Mul(a, b) => expr_mentions(a, name) || expr_mentions(b, name),
        Expr::App(_, args) | Expr::Sym(_, args) => args.iter().any(|a| expr_mentions(a, name)),
        Expr::Apply(f, args) => expr_mentions(f, name) || args.iter().any(|a| expr_mentions(a, name)),
    }
}

/// The type a term belongs to, when the environment can tell.
///
/// `None` for a variable: the kernel has no typing context for the variables a
/// proof introduces, so a variable's type is not known here and the check below
/// says nothing about it.
fn term_type(env: &crate::data::Env, e: &Expr) -> Option<String> {
    match e {
        Expr::Lit(_) => {
            sigha_base::law!(catchall);
            Some("Nat".to_string())
        }
        Expr::Succ(a) => term_type(env, a),
        Expr::Add(a, b) | Expr::Mul(a, b) => match (term_type(env, a), term_type(env, b)) {
            (Some(x), Some(y)) if x == y => Some(x),
            _ => None,
        },
        // a variable of function type has no type the kernel knows here, and
        // neither has anything applied through one
        Expr::Apply(..) => None,
        Expr::Sym(name, _) => {
            if env.ctor_arity(name).is_some() {
                env.signatures()
                    .iter()
                    .find(|s| s.ctor(name).is_some())
                    .map(|s| s.name.clone())
            } else {
                env.function(name).map(|f| f.ind.clone())
            }
        }
        Expr::Var(_) | Expr::App(_, _) => None,
    }
}

/// `Eq(a, b)` and `P`  |-  `P` with `a` replaced by `b`.
///
/// This is the rule that makes equality usable: `refl`, `sym` and `trans` build
/// equations but none of them consumes one inside another claim. The guards are
/// that the two terms are of the same type when the environment can type them,
/// that a binder never captures the substituted term, and that the conclusion is
/// a well-formed proposition here.
pub fn subst_eq(env: &crate::data::Env, eq: &Thm, p: &Thm, side: Side) -> Result<Thm, Error> {
    let (a, b) = match eq.concl() {
        Prop::Eq(a, b) => (a.clone(), b.clone()),
        _ => return Err(Error::Shape("subst_eq needs an equation")),
    };
    if let (Some(x), Some(y)) = (term_type(env, &a), term_type(env, &b)) {
        if x != y {
            return Err(Error::Mismatch(
                "subst_eq: the two terms are of different types, so one does not stand for the other",
            ));
        }
    }
    let concl = match (side, p.concl()) {
        (Side::Both, q) => subst_in_prop(q, &a, &b)?,
        (Side::Left, Prop::Eq(l, r)) => Prop::Eq(rewrite(l, &a, &b), r.clone()),
        (Side::Right, Prop::Eq(l, r)) => Prop::Eq(l.clone(), rewrite(r, &a, &b)),
        _ => {
            return Err(Error::Shape(
                "subst_eq: a side needs an equation to rewrite",
            ))
        }
    };
    env.check_prop(&concl)?;
    conclude(&[eq, p], &[], concl)
}

/// Replace every free occurrence of `from` by `to` in a proposition.
fn subst_in_prop(p: &Prop, from: &Expr, to: &Expr) -> Result<Prop, Error> {
    let rw = |e: &Expr| rewrite(e, from, to);
    Ok(match p {
        Prop::Eq(a, b) => Prop::Eq(rw(a), rw(b)),
        Prop::Le(a, b, k) => Prop::Le(rw(a), rw(b), rw(k)),
        Prop::ZEq(a, b, c, d) => Prop::ZEq(rw(a), rw(b), rw(c), rw(d)),
        Prop::AllOf(d, xs, body) => Prop::AllOf(
            d.clone(),
            xs.clone(),
            Box::new(subst_in_prop(body, from, to)?),
        ),
        Prop::Pow(a, b, c) => Prop::Pow(rw(a), rw(b), rw(c)),
        Prop::Imp(x, y) => Prop::Imp(
            Box::new(subst_in_prop(x, from, to)?),
            Box::new(subst_in_prop(y, from, to)?),
        ),
        Prop::Or(x, y) => Prop::Or(
            Box::new(subst_in_prop(x, from, to)?),
            Box::new(subst_in_prop(y, from, to)?),
        ),
        Prop::And(x, y) => Prop::And(
            Box::new(subst_in_prop(x, from, to)?),
            Box::new(subst_in_prop(y, from, to)?),
        ),
        Prop::False => Prop::False,
        Prop::All(name, body) => {
            bound_ok(name, from, to)?;
            Prop::All(name.clone(), Box::new(subst_in_prop(body, from, to)?))
        }
        Prop::Exists(name, body) => {
            bound_ok(name, from, to)?;
            Prop::Exists(name.clone(), Box::new(subst_in_prop(body, from, to)?))
        }
    })
}

/// A name for `binder` that occurs nowhere in `body` or in `with`.
///
/// Deterministic on purpose: the smallest `binder__n` that is free in both, so two
/// runs on the same input pick the same name and a proof term stays reproducible.
fn fresh_for(binder: &str, body: &Prop, with: &Expr) -> String {
    let taken = crate::peano::free_vars(body);
    let mut n = 1usize;
    loop {
        let candidate = format!("{binder}__{n}");
        if !taken.contains(&candidate) && !mentions_expr(with, &candidate) {
            return candidate;
        }
        n += 1;
    }
}

/// A binder may not capture the term being put under it, and a bound name is not
/// a free occurrence of the term being replaced.
fn bound_ok(binder: &str, from: &Expr, to: &Expr) -> Result<(), Error> {
    if expr_mentions(to, binder) {
        return Err(Error::Shape(
            "subst_eq: the substituted term would be captured by a binder, and this rule refuses rather than renames",
        ));
    }
    if let Expr::Var(n) = from {
        if n == binder {
            return Err(Error::Shape(
                "subst_eq: the replaced name is bound here, so this occurrence is not free",
            ));
        }
    }
    Ok(())
}

/// `Pow(a, 0, 1)`.
pub fn pow_zero(a: &Expr) -> Result<Thm, Error> {
    conclude(&[], &[], Prop::Pow(a.clone(), Expr::Lit(0), Expr::Lit(1)))
}

/// `Pow(a, b, c)` and `c * a = d`  |-  `Pow(a, S(b), d)`.
pub fn pow_succ(p: &Thm, m: &Thm) -> Result<Thm, Error> {
    let (a, b, c) = match p.concl() {
        Prop::Pow(a, b, c) => (a, b, c),
        _ => return Err(Error::Shape("pow_succ needs a power")),
    };
    let d = match m.concl() {
        Prop::Eq(lhs, d) => {
            if *lhs != c.clone() * a.clone() {
                return Err(Error::Mismatch("pow_succ: the product is not c * a"));
            }
            d
        }
        _ => return Err(Error::Shape("pow_succ needs the product as an equation")),
    };
    conclude(
        &[p, m],
        &[],
        Prop::Pow(a.clone(), Expr::Succ(Box::new(b.clone())), d.clone()),
    )
}

/// `Pow(a, 0, c)`  |-  `c = 1`.
pub fn pow_zero_inv(p: &Thm) -> Result<Thm, Error> {
    match p.concl() {
        Prop::Pow(_, b, c) => {
            if *b != Expr::Lit(0) {
                return Err(Error::Shape("pow_zero_inv needs an exponent of 0"));
            }
            conclude(&[p], &[], Prop::Eq(c.clone(), Expr::Lit(1)))
        }
        _ => Err(Error::Shape("pow_zero_inv needs a power")),
    }
}

/// `Pow(a, S(b), c)`  |-  `exists d. Pow(a, b, d) and d * a = c`.
pub fn pow_succ_inv(p: &Thm) -> Result<Thm, Error> {
    match p.concl() {
        Prop::Pow(a, b, c) => match b {
            Expr::Succ(inner) => {
                let d = Expr::var("__d");
                let body = Prop::And(
                    Box::new(Prop::Pow(a.clone(), (**inner).clone(), d.clone())),
                    Box::new(Prop::Eq(d.clone() * a.clone(), c.clone())),
                );
                conclude(&[p], &[], Prop::Exists("__d".to_string(), Box::new(body)))
            }
            _ => Err(Error::Shape("pow_succ_inv needs an exponent of S(b)")),
        },
        _ => Err(Error::Shape("pow_succ_inv needs a power")),
    }
}

/// `a = a'` and `Pow(a, b, c)`  |-  `Pow(a', b, c)`, with every occurrence of
/// `a` rewritten, and the same for the exponent and the value.
///
/// A power is a relation, so nothing else in the kernel carries a theorem from
/// one term to a term equal to it. Without this, no exponent law can be stated:
/// `b + 0` is not `b` as a term even though `add_zero` proves they are equal.
///
/// It refuses an equation whose left side does not occur in the power, because
/// rewriting nothing and handing the theorem back would look like it had done
/// something.///
/// A rule rather than a theorem, and the measurement is short: the only rules
/// whose conclusion is a `Pow` are `pow_zero` and `pow_succ`, and both build it
/// from the terms they are given. So at `Pow(a, 0, c)` with `Pow(a, 0, 1)` and
/// `c = 1` in hand there is nothing to apply, and the base case of every
/// exponent law would be unreachable. That is the whole reason this is trusted
/// and not derived.
pub fn pow_congr(eq: &Thm, p: &Thm) -> Result<Thm, Error> {
    let (from, to) = match eq.concl() {
        Prop::Eq(from, to) => (from, to),
        _ => return Err(Error::Shape("pow_congr needs an equation to rewrite with")),
    };
    let (a, b, c) = match p.concl() {
        Prop::Pow(a, b, c) => (a, b, c),
        _ => return Err(Error::Shape("pow_congr needs a power")),
    };
    let (na, nb, nc) = (
        rewrite(a, from, to),
        rewrite(b, from, to),
        rewrite(c, from, to),
    );
    if na == *a && nb == *b && nc == *c {
        return Err(Error::Mismatch(
            "pow_congr: the equation's left side does not occur in the power",
        ));
    }
    conclude(&[eq, p], &[], Prop::Pow(na, nb, nc))
}

/// Every occurrence of the term `from` replaced by `to`, structurally.
fn rewrite(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    match e {
        Expr::Var(_) | Expr::Lit(_) => e.clone(),
        Expr::Succ(a) => Expr::Succ(Box::new(rewrite(a, from, to))),
        Expr::Add(a, c) => rewrite(a, from, to) + rewrite(c, from, to),
        Expr::Mul(a, c) => rewrite(a, from, to) * rewrite(c, from, to),
        Expr::App(name, args) => Expr::App(
            name.clone(),
            args.iter().map(|a| rewrite(a, from, to)).collect(),
        ),
        Expr::Apply(f, args) => Expr::Apply(
            Box::new(rewrite(f, from, to)),
            args.iter().map(|a| rewrite(a, from, to)).collect(),
        ),
        Expr::Sym(name, args) => Expr::Sym(
            name.clone(),
            args.iter().map(|a| rewrite(a, from, to)).collect(),
        ),
    }
}

#[derive(Clone, Copy)]
pub enum Op {
    Add,
    Mul,
}
/// Numeral computation: Lit(a) op Lit(c) = Lit(r), r computed here with checked arithmetic.
pub fn eval_lit(op: Op, a: u128, c: u128) -> Result<Thm, Error> {
    let r = match op {
        Op::Add => a.checked_add(c),
        Op::Mul => a.checked_mul(c),
    }
    .ok_or(Error::Numeral("numeral exceeds u128, refused"))?;
    let lhs = match op {
        Op::Add => Expr::Lit(a) + Expr::Lit(c),
        Op::Mul => Expr::Lit(a) * Expr::Lit(c),
    };
    conclude(&[], &[], Prop::Eq(lhs, Expr::Lit(r)))
}
/// The polynomial normal form of a term: a sum of monomials, each a coefficient
/// and a sorted list of factors, with like monomials collected.
///
/// `None` outside the fragment - a successor, a symbol, a definition application -
/// because nothing is known about those here and a normal form that guessed would
/// be a rule that lied.
///
/// The soundness of `identity` is this function and nothing else. Inside the
/// fragment a term denotes a polynomial in its free variables over the naturals,
/// the normal form is a complete invariant for that polynomial, and two polynomials
/// that agree on the naturals are equal as polynomials because the naturals are
/// infinite. So equal normal forms mean equal terms, and a different normal form
/// refuses rather than concludes.
fn polynomial_normal(term: &Expr) -> Option<Vec<(u128, Vec<String>)>> {
    let mut monomials = polynomial_monomials(term)?;
    monomials.sort_by(|x, y| x.1.cmp(&y.1));
    let mut merged: Vec<(u128, Vec<String>)> = Vec::new();
    for (coefficient, factors) in monomials {
        match merged.last_mut() {
            Some(last) if last.1 == factors => {
                last.0 = {
                    sigha_base::law!(limits, unclassified);
                    last.0.checked_add(coefficient)?
                };
            }
            _ => merged.push((coefficient, factors)),
        }
    }
    merged.retain(|(coefficient, _)| *coefficient != 0);
    Some(merged)
}

/// The summands of a term, before they are sorted and collected.
fn polynomial_monomials(term: &Expr) -> Option<Vec<(u128, Vec<String>)>> {
    match term {
        Expr::Var(_) => Some(vec![(1, vec![format!("{term:?}")])]),
        Expr::Lit(n) => Some(vec![(*n, Vec::new())]),
        Expr::Add(a, b) => {
            let mut out = polynomial_monomials(a)?;
            out.extend(polynomial_monomials(b)?);
            Some(out)
        }
        Expr::Mul(a, b) => {
            let left = polynomial_monomials(a)?;
            let right = polynomial_monomials(b)?;
            let mut out = Vec::new();
            for (x, fx) in &left {
                for (y, fy) in &right {
                    let coefficient = {
                        sigha_base::law!(limits, unclassified);
                        x.checked_mul(*y)?
                    };
                    let mut factors = fx.clone();
                    factors.extend(fy.iter().cloned());
                    factors.sort();
                    out.push((coefficient, factors));
                }
            }
            Some(out)
        }
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// The goal, when its two sides are one polynomial written two ways.
///
/// One rule, one step: `2 * a = a + a` is the same monomial with coefficient two
/// on both sides, and the kernel says so once instead of leaving the fact to a
/// chain of distributivity.
///
/// It decides two shapes and not one. `Eq(a, b)` is the polynomial identity it is
/// named for. `ZEq(a, b, c, d)` - the integer `a - b = c - d` - is the same
/// decision at `a + d` and `c + b`, because that equation is the whole meaning of
/// the integer equality: a pair is a difference, and two differences are equal
/// exactly when the sums of the cross terms are. So the integers cost the same one
/// step as the naturals, and no second rule is needed for them.
///
/// What it certifies is equality of polynomial terms and nothing else: it cannot
/// prove `a + 0 = a` when the zero is under a successor, and it cannot look inside
/// a variable.
pub fn identity(goal: &Prop) -> Result<Thm, Error> {
    let decides = |left: &Expr, right: &Expr| -> bool {
        match (polynomial_normal(left), polynomial_normal(right)) {
            (Some(left), Some(right)) => left == right,
            _ => false,
        }
    };
    match goal {
        Prop::Eq(a, b) if decides(a, b) => conclude(&[], &[], goal.clone()),
        Prop::ZEq(a, b, c, d) if decides(&(a.clone() + d.clone()), &(c.clone() + b.clone())) => {
            conclude(&[], &[], goal.clone())
        }
        _ => Err(Error::Mismatch(
            "identity: the two sides are not one polynomial",
        )),
    }
}

/// Whether two propositions are the same proposition up to definitional equality
/// of the terms inside them.
///
/// [`convert`] decides one pair of terms by comparing their normal forms. This
/// decides a whole proposition by the same test at every term it holds, and
/// recurses through the connectives. Nothing is proved here: the answer is a
/// yes or a no, and the rules that ask it already hold the proof they are
/// checking.
///
/// Binder names are compared and not renamed, because the kernel never renames a
/// binder: two propositions whose binders are named differently are two
/// propositions, and `alpha` is the rule that would have to be asked first.
pub fn prop_convert(env: &crate::data::Env, a: &Prop, b: &Prop) -> Result<bool, Error> {
    fn terms(env: &crate::data::Env, a: &[&Expr], b: &[&Expr]) -> Result<bool, Error> {
        for (x, y) in a.iter().zip(b.iter()) {
            if env.normalize(x)? != env.normalize(y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    match (a, b) {
        (Prop::Eq(a1, a2), Prop::Eq(b1, b2)) => terms(env, &[a1, a2], &[b1, b2]),
        (Prop::Le(a1, a2, a3), Prop::Le(b1, b2, b3)) => terms(env, &[a1, a2, a3], &[b1, b2, b3]),
        (Prop::ZEq(a1, a2, a3, a4), Prop::ZEq(b1, b2, b3, b4)) => {
            terms(env, &[a1, a2, a3, a4], &[b1, b2, b3, b4])
        }
        (Prop::Pow(a1, a2, a3), Prop::Pow(b1, b2, b3)) => terms(env, &[a1, a2, a3], &[b1, b2, b3]),
        (Prop::Imp(a1, a2), Prop::Imp(b1, b2)) => {
            Ok(prop_convert(env, a1, b1)? && prop_convert(env, a2, b2)?)
        }
        (Prop::Or(a1, a2), Prop::Or(b1, b2)) => {
            Ok(prop_convert(env, a1, b1)? && prop_convert(env, a2, b2)?)
        }
        (Prop::And(a1, a2), Prop::And(b1, b2)) => {
            Ok(prop_convert(env, a1, b1)? && prop_convert(env, a2, b2)?)
        }
        (Prop::All(n1, p1), Prop::All(n2, p2)) => {
            Ok(n1 == n2 && prop_convert(env, p1, p2)?)
        }
        (Prop::AllOf(d1, xs1, p1), Prop::AllOf(d2, xs2, p2)) => {
            Ok(d1 == d2 && xs1 == xs2 && prop_convert(env, p1, p2)?)
        }
        (Prop::Exists(n1, p1), Prop::Exists(n2, p2)) => {
            Ok(n1 == n2 && prop_convert(env, p1, p2)?)
        }
        (Prop::False, Prop::False) => Ok(true),
        _ => {
            sigha_base::law!(catchall);
            Ok(false)
        }
    }
}

/// `0 * n = 0`.
pub fn zero_mul_ax(n: &Expr) -> Result<Thm, Error> {
    conclude(&[], &[], Prop::Eq(Expr::Lit(0) * n.clone(), Expr::Lit(0)))
}

/// `S(m) * n = n + m * n`.
pub fn succ_mul_ax(m: &Expr, n: &Expr) -> Result<Thm, Error> {
    conclude(
        &[],
        &[],
        Prop::Eq(
            Expr::Succ(b(m)) * n.clone(),
            n.clone() + (m.clone() * n.clone()),
        ),
    )
}

// --- Peano rules -----------------------------------------------------------
// Addition is defined by its two equations on the right argument, and
// `succ_congr`/`succ_lit` say what a successor is. Everything else said about
// `+` is a theorem in the `peano` module; `peano::report` prints what is still
// trusted.

/// `S(a) = S(c)` from `a = c`.
pub fn succ_congr(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::Eq(a, c) => conclude(&[t], &[], Prop::Eq(Expr::Succ(b(a)), Expr::Succ(b(c)))),
        _ => Err(Error::Shape("succ_congr needs an equation")),
    }
}

/// `S(a) = S(c)  |-  a = c`: the successor separates what it makes.
///
/// This is a property of the constructor, not a fact about `+`, `*` or `<=`:
/// `succ_congr` already says `S` keeps equality, and a constructor that kept
/// equality without separating it would not be a constructor. It belongs with
/// `succ_congr` and `succ_lit` for the same reason.
///
/// TODO(induction): when structural induction over the inductive definition of
/// the naturals lands, `succ_inj` becomes a theorem and leaves `TRUSTED`.
pub fn succ_inj(t: &Thm) -> Result<Thm, Error> {
    match &t.concl {
        Prop::Eq(Expr::Succ(a), Expr::Succ(c)) => {
            conclude(&[t], &[], Prop::Eq((**a).clone(), (**c).clone()))
        }
        _ => Err(Error::Shape("succ_inj needs S(a) = S(c)")),
    }
}

/// `S(Lit n) = Lit (n + 1)`: the numeral reading of a successor.
pub fn succ_lit(n: u128) -> Result<Thm, Error> {
    let next = {
        sigha_base::law!(limits, unclassified);
        n.checked_add(1)
            .ok_or(Error::Numeral("successor of u128::MAX, refused"))?
    };
    conclude(
        &[],
        &[],
        Prop::Eq(Expr::Succ(b(&Expr::Lit(n))), Expr::Lit(next)),
    )
}

/// `0 + n = n`.
pub fn zero_add_ax(n: &Expr) -> Result<Thm, Error> {
    conclude(&[], &[], Prop::Eq(Expr::Lit(0) + n.clone(), n.clone()))
}

/// `S(m) + n = S(m + n)`.
pub fn succ_add_ax(m: &Expr, n: &Expr) -> Result<Thm, Error> {
    conclude(
        &[],
        &[],
        Prop::Eq(
            Expr::Succ(b(m)) + n.clone(),
            Expr::Succ(b(&(m.clone() + n.clone()))),
        ),
    )
}

// --- Quantifiers -----------------------------------------------------------

/// Does the free variable `name` occur in `p`?
pub fn mentions(p: &Prop, name: &str) -> bool {
    match p {
        Prop::Eq(a, c) => mentions_expr(a, name) || mentions_expr(c, name),
        Prop::Le(a, c, k) => {
            mentions_expr(a, name) || mentions_expr(c, name) || mentions_expr(k, name)
        }
        Prop::ZEq(a, b, c, d) => [a, b, c, d].iter().any(|e| mentions_expr(e, name)),
        Prop::Imp(p, q) => mentions(p, name) || mentions(q, name),
        Prop::Or(p, q) => mentions(p, name) || mentions(q, name),
        Prop::And(p, q) => mentions(p, name) || mentions(q, name),
        Prop::False => false,
        Prop::All(x, body) => x != name && mentions(body, name),
        Prop::AllOf(_, xs, body) => !xs.iter().any(|x| x == name) && mentions(body, name),
        Prop::Exists(x, body) => x != name && mentions(body, name),
        Prop::Pow(a, b, c) => {
            mentions_expr(a, name) || mentions_expr(b, name) || mentions_expr(c, name)
        }
    }
}
fn mentions_expr(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Var(v) => v == name,
        Expr::Lit(_) => false,
        Expr::Succ(a) => mentions_expr(a, name),
        Expr::Add(a, c) | Expr::Mul(a, c) => mentions_expr(a, name) || mentions_expr(c, name),
        // a definition name is not a variable: only the arguments can mention one
        Expr::App(_, args) | Expr::Sym(_, args) => args.iter().any(|a| mentions_expr(a, name)),
        Expr::Apply(f, args) => mentions_expr(f, name) || args.iter().any(|a| mentions_expr(a, name)),
    }
}

/// Substitute inside a term. Total: `Expr` has no binders, so nothing can be
/// captured here. (`Prop::All` is where capture is possible, and `subst` is the
/// one that refuses it.)
pub(crate) fn subst_expr(e: &Expr, name: &str, with: &Expr) -> Expr {
    match e {
        Expr::Var(v) if v == name => with.clone(),
        Expr::Var(_) | Expr::Lit(_) => e.clone(),
        Expr::Succ(a) => Expr::Succ(b(&subst_expr(a, name, with))),
        Expr::Add(a, c) => Expr::Add(b(&subst_expr(a, name, with)), b(&subst_expr(c, name, with))),
        Expr::Mul(a, c) => Expr::Mul(b(&subst_expr(a, name, with)), b(&subst_expr(c, name, with))),
        Expr::App(f, args) => Expr::App(
            f.clone(),
            args.iter().map(|a| subst_expr(a, name, with)).collect(),
        ),
        Expr::Apply(f, args) => Expr::Apply(
            b(&subst_expr(f, name, with)),
            args.iter().map(|a| subst_expr(a, name, with)).collect(),
        ),
        Expr::Sym(f, args) => Expr::Sym(
            f.clone(),
            args.iter().map(|a| subst_expr(a, name, with)).collect(),
        ),
    }
}

/// Substitute several names at once.
///
/// `Expr` has no binders, so nothing can be captured here; what the single pass
/// buys is that a name's replacement is not itself rewritten by another pair.
/// Substituting one name at a time is what made a case's parameter rewrite the
/// field a case binder had just taken, so the same call answered two different
/// values depending on what the parameter was called.
pub(crate) fn subst_expr_all(e: &Expr, pairs: &[(&str, &Expr)]) -> Expr {
    match e {
        Expr::Var(v) => match pairs.iter().find(|(name, _)| name == v) {
            Some((_, with)) => (*with).clone(),
            None => e.clone(),
        },
        Expr::Lit(_) => e.clone(),
        Expr::Succ(a) => Expr::Succ(b(&subst_expr_all(a, pairs))),
        Expr::Apply(f, args) => Expr::Apply(
            b(&subst_expr_all(f, pairs)),
            args.iter().map(|a| subst_expr_all(a, pairs)).collect(),
        ),
        Expr::Add(a, c) => Expr::Add(b(&subst_expr_all(a, pairs)), b(&subst_expr_all(c, pairs))),
        Expr::Mul(a, c) => Expr::Mul(b(&subst_expr_all(a, pairs)), b(&subst_expr_all(c, pairs))),
        Expr::App(f, args) => Expr::App(
            f.clone(),
            args.iter().map(|a| subst_expr_all(a, pairs)).collect(),
        ),
        Expr::Sym(f, args) => Expr::Sym(
            f.clone(),
            args.iter().map(|a| subst_expr_all(a, pairs)).collect(),
        ),
    }
}

/// Substitute `with` for the free variable `name`. Refuses rather than renames:
/// a binder that would capture, or that shadows the variable being replaced,
/// is an error the caller sees.
pub fn subst(p: &Prop, name: &str, with: &Expr) -> Result<Prop, Error> {
    match p {
        Prop::Eq(a, c) => Ok(Prop::Eq(
            subst_expr(a, name, with),
            subst_expr(c, name, with),
        )),
        Prop::Le(a, c, k) => Ok(Prop::Le(
            subst_expr(a, name, with),
            subst_expr(c, name, with),
            subst_expr(k, name, with),
        )),
        Prop::ZEq(a, b, c, d) => Ok(Prop::ZEq(
            subst_expr(a, name, with),
            subst_expr(b, name, with),
            subst_expr(c, name, with),
            subst_expr(d, name, with),
        )),
        Prop::Imp(p, q) => Ok(Prop::Imp(
            Box::new(subst(p, name, with)?),
            Box::new(subst(q, name, with)?),
        )),
        Prop::Or(p, q) => Ok(Prop::Or(
            Box::new(subst(p, name, with)?),
            Box::new(subst(q, name, with)?),
        )),
        Prop::And(p, q) => Ok(Prop::And(
            Box::new(subst(p, name, with)?),
            Box::new(subst(q, name, with)?),
        )),
        Prop::False => Ok(Prop::False),
        Prop::AllOf(d, xs, body) => {
            if xs.iter().any(|x| x == name) {
                return Err(Error::Shape("subst: the binder shadows the variable being replaced"));
            }
            if xs.iter().any(|x| mentions_expr(with, x)) {
                let mut renamed = (**body).clone();
                let mut fresh = Vec::with_capacity(xs.len());
                for x in xs {
                    if mentions_expr(with, x) {
                        let to = fresh_for(x, &renamed, with);
                        renamed = subst(&renamed, x, &Expr::var(&to))?;
                        fresh.push(to);
                    } else {
                        fresh.push(x.clone());
                    }
                }
                return Ok(Prop::AllOf(
                    d.clone(),
                    fresh,
                    Box::new(subst(&renamed, name, with)?),
                ));
            }
            Ok(Prop::AllOf(
                d.clone(),
                xs.clone(),
                Box::new(subst(body, name, with)?),
            ))
        }
        Prop::All(x, body) => {
            if x == name {
                return Err(Error::Shape(
                    "subst: the binder shadows the variable being replaced",
                ));
            }
            if mentions_expr(with, x) {
                // The binder would capture the term, so it is renamed first, to a
                // name that occurs nowhere in the body or in the term. That is a
                // choice this function makes and not the caller's: the same input
                // gives the same name on every run.
                let to = fresh_for(x, body, with);
                let renamed = subst(body, x, &Expr::var(&to))?;
                return Ok(Prop::All(to, Box::new(subst(&renamed, name, with)?)));
            }
            Ok(Prop::All(x.clone(), Box::new(subst(body, name, with)?)))
        }
        Prop::Exists(x, body) => {
            if x == name {
                return Err(Error::Shape(
                    "subst: the binder shadows the variable being replaced",
                ));
            }
            if mentions_expr(with, x) {
                let to = fresh_for(x, body, with);
                let renamed = subst(body, x, &Expr::var(&to))?;
                return Ok(Prop::Exists(to, Box::new(subst(&renamed, name, with)?)));
            }
            Ok(Prop::Exists(x.clone(), Box::new(subst(body, name, with)?)))
        }
        Prop::Pow(a, b, c) => Ok(Prop::Pow(
            subst_expr(a, name, with),
            subst_expr(b, name, with),
            subst_expr(c, name, with),
        )),
    }
}

/// `|- p[x := s]` from `|- All(x, p)`.
pub fn all_elim(t: &Thm, s: &Expr) -> Result<Thm, Error> {
    match &t.concl {
        Prop::All(x, body) => conclude(&[t], &[], subst(body, x, s)?),
        _ => Err(Error::Shape(
            "all_elim needs a universally quantified theorem",
        )),
    }
}

/// `|- All(x, p)` from `|- p`, provided `x` is free in no hypothesis.
pub fn all_intro(name: &str, t: &Thm) -> Result<Thm, Error> {
    if t.hyps.iter().any(|h| mentions(h, name)) {
        return Err(Error::Shape(
            "all_intro: the variable is free in a hypothesis",
        ));
    }
    conclude(
        &[t],
        &[],
        Prop::All(name.to_string(), Box::new(t.concl.clone())),
    )
}

/// `|- AllOf(domain, xs, p)` from `|- p`, provided every name in `xs` is free in
/// no hypothesis.
///
/// The domain is carried and not checked: the kernel has no typing context, so
/// what this rule adds over `all_intro` is that the statement says which domain
/// its names range over - which is what the Pi bridge needs to stop guessing
/// `Nat`, and what a statement about the integers needs to say at all, since an

// --- Induction -------------------------------------------------------------

/// Induction on the natural `var` for the proposition `p`.
///
/// `base` must prove `p` at zero, `step` must assume `p` and prove it at the
/// successor. Nothing in either premise may depend on `var` apart from that
/// assumption, which is what makes the conclusion hold for every natural.
///
/// The step has to carry `p` in its hypotheses: a step that never touches what it
/// is allowed to assume is refused here. That refusal is deliberate, because a
/// step that ignores its hypothesis is usually a step that assumed the wrong
/// thing. It also means a step whose hypothesis does not apply cannot be written
/// the obvious way - the usual case is a step that ends in `False`, where
/// `succ_ne_zero` has already closed the goal and nothing is left to assume.
/// The way to write that step is to apply the hypothesis to the premise the case
/// cannot supply, taken from the same `False`, and use its conclusion as the
/// goal. The worked example is the arithmetic lemma `forall k j. k + j = 0 ->
/// k = 0`, where the step's sum is a successor and cannot be zero. When the step
/// genuinely needs nothing from `p`, the hypothesis goes in through a
/// conjunction: `and_intro(assume p, goal)` carries it and `and_elim_right` hands
/// the goal back with `p` still assumed. Do not loosen the check instead: a kernel
/// that accepts a step which assumed nothing is a kernel that accepts a proof
/// which proved nothing.
///
/// The second shape that runs into the same checks is a statement quantified over
/// a variable other than the one being inducted on. A mutual induction cannot be
/// written here at all: `all_intro` refuses a hypothesis that mentions the
/// variable it binds, and the step may not carry a hypothesis mentioning the
/// induction variable, so the step for one variable can never use the hypothesis
/// for the other. The way through is to keep the other variable inside the
/// proposition as an `Exists` and open it with `exists_elim` in the step, so the
/// induction variable is the only free name in the statement. `¬(a is even ∧ a is
/// odd)` is the worked example: the two witnesses are existentially quantified
/// inside the proposition, and the step opens them rather than inducting again.
pub fn induction(var: &str, p: &Prop, base: &Thm, step: &Thm) -> Result<Thm, Error> {
    let at_zero = subst(p, var, &Expr::Lit(0))?;
    if base.concl != at_zero {
        return Err(Error::Mismatch("induction: the base is not p at zero"));
    }
    let at_succ = subst(p, var, &Expr::Succ(b(&Expr::var(var))))?;
    if step.concl != at_succ {
        return Err(Error::Mismatch(
            "induction: the step is not p at the successor",
        ));
    }
    if !step.hyps.contains(p) {
        return Err(Error::Shape("induction: the step does not assume p"));
    }
    if base.hyps.iter().any(|h| mentions(h, var)) {
        return Err(Error::Shape(
            "induction: the base depends on the induction variable",
        ));
    }
    if step.hyps.iter().any(|h| h != p && mentions(h, var)) {
        return Err(Error::Shape(
            "induction: the step depends on the induction variable",
        ));
    }
    conclude(
        &[base, step],
        std::slice::from_ref(p),
        Prop::All(var.to_string(), Box::new(p.clone())),
    )
}

// --- Inductive types -------------------------------------------------------

/// `|- Eq(a, b)` when the two terms have the same normal form under delta and
/// iota.
///
/// This is the rule that lets a defining equation reach a proof. A function on a
/// declared inductive type is a table of cases in `data::Env`, and without this
/// rule the table's equations hold outside the kernel: a proof could state
/// `length (cons a l) = S (length l)` and nothing could check it, because the
/// two sides are not the same term. With it, the step of a structural induction
/// is closed the way it should be - by computation where computation is the
/// reason, and by a law where a law is.
///
/// What it certifies is equality, not truth: `convert` cannot prove
/// `Eq(0, 1)`, and it cannot look inside a variable. Both sides are checked
/// against the environment first, so a symbol the environment does not declare
/// at that arity is refused here rather than reduced by accident.
///
pub fn convert(env: &crate::data::Env, a: &Expr, b: &Expr) -> Result<Thm, Error> {
    env.check_term(a)?;
    env.check_term(b)?;
    if env.normalize(a)? == env.normalize(b)? {
        conclude(&[], &[], Prop::Eq(a.clone(), b.clone()))
    } else {
        Err(Error::Mismatch(
            "convert: the two terms do not have the same normal form",
        ))
    }
}

/// Structural induction over a declared inductive type.
///
/// One premise per constructor. The premise for `c_j` proves the case at the
/// constructor's own arguments, named by `binders`, and it may assume the
/// proposition at each argument the constructor recurses on: those are the
/// hypotheses it must carry, and `data::Signature::recursive_args` is what says
/// which arguments those are. Nothing else may depend on the induction variable,
/// which is the same discipline `induction` keeps for the naturals.
///
/// The conclusion is `All(var, p)`, and the premises' induction hypotheses are
/// discharged here: a caller cannot state a theorem whose hypotheses are the
/// cases it just proved.
///
/// `convert` and this rule are the two that read `data::Env`. Everything else in
/// this file is about the naturals and knows nothing about a declared type.
pub fn induction_on(
    env: &crate::data::Env,
    ind: &str,
    var: &str,
    p: &Prop,
    premises: &[(&[&str], &Thm)],
) -> Result<Thm, Error> {
    let Some(sig) = env.signature(ind) else {
        return Err(Error::Shape(
            "induction_on: the name is not a declared inductive type",
        ));
    };
    env.check_prop(p)?;
    if premises.len() != sig.ctors.len() {
        return Err(Error::Shape(
            "induction_on: one premise per constructor, and the count does not match",
        ));
    }
    let mut discharged: Vec<Prop> = Vec::new();
    let mut checked: Vec<&Thm> = Vec::new();
    for (ctor, (binders, premise)) in sig.ctors.iter().zip(premises.iter()) {
        if binders.len() != ctor.args.len() {
            return Err(Error::Shape(
                "induction_on: the binders do not match the constructor's arguments",
            ));
        }
        for (i, binder) in binders.iter().enumerate() {
            if binders[..i].contains(binder) {
                return Err(Error::Shape(
                    "induction_on: a constructor's arguments need distinct names",
                ));
            }
        }
        let value = Expr::Sym(
            ctor.name.clone(),
            binders.iter().map(|b| Expr::var(b)).collect(),
        );
        let expected = subst(p, var, &value)?;
        if premise.concl != expected && !prop_convert(env, &premise.concl, &expected)? {
            return Err(Error::Mismatch(
                "induction_on: a premise is not the case it belongs to",
            ));
        }
        let mut ihs: Vec<Prop> = Vec::new();
        for (i, ty) in ctor.args.iter().enumerate() {
            if !ty.mentions_self() {
                continue;
            }
            let ih = subst(p, var, &Expr::var(binders[i]))?;
            if !premise.hyps.contains(&ih) {
                let mut assumed = false;
                for carried in &premise.hyps {
                    if prop_convert(env, carried, &ih)? {
                        assumed = true;
                        break;
                    }
                }
                if !assumed {
                    return Err(Error::Shape(
                        "induction_on: a premise does not assume the hypothesis its recursive argument gives it",
                    ));
                }
            }
            ihs.push(ih);
        }
        if premise
            .hyps
            .iter()
            .any(|h| !ihs.contains(h) && mentions(h, var))
        {
            return Err(Error::Shape(
                "induction_on: a premise depends on the induction variable",
            ));
        }
        discharged.extend(ihs);
        checked.push(premise);
    }
    conclude(
        &checked,
        &discharged,
        Prop::All(var.to_string(), Box::new(p.clone())),
    )
}

#[cfg(test)]
mod trusted_lists {
    //! The kernel's rules, pinned by name.
    //!
    //! The module comment above says how many axioms and rules there are, and a
    //! count written in a comment moves when nobody is looking: that comment said
    //! one number while the list below had another. So no count is written here.
    //! This reads `kernel.rs`'s own source: every name below is a `pub fn` in the
    //! file, and every `pub fn` in
    //! the file that builds a theorem is a name below. A rule added without being
    //! declared fails these tests, and a declared name that lost its function
    //! fails them too.
    //!
    //! It is a unit test in `src/` and not a file in `tests/` because the claims
    //! matrix refuses a test in `tests/` that is not a cell's evidence, and this
    //! one is about the trusted base rather than about an arithmetic property of a
    //! row and a column.

    /// The 18 arithmetic axioms: the two equations that define `+`, the two that
    /// define `*`, the successor's four, `lit_ne`, the power lane's five, `<=`, and
    /// equality of integer pairs.
    const ARITHMETIC: &[&str] = &[
        "zero_add_ax",
        "succ_add_ax",
        "zero_mul_ax",
        "succ_mul_ax",
        "succ_congr",
        "succ_lit",
        "succ_inj",
        "succ_ne_zero",
        "lit_ne",
        "pow_zero",
        "pow_succ",
        "pow_zero_inv",
        "pow_succ_inv",
        "pow_congr",
        "le_intro",
        "le_elim",
        "z_intro",
        "z_elim",
    ];

    /// The 24 logic rules: what a proof is built *with* rather than facts it is
    /// built about.
    const LOGIC: &[&str] = &[
        "assume",
        "refl",
        "sym",
        "trans",
        "add_congr",
        "mul_congr",
        "subst_eq",
        "all_elim",
        "all_intro",
        "induction",
        "imp_intro",
        "imp_elim",
        "or_intro_left",
        "or_intro_right",
        "or_elim",
        "and_intro",
        "and_elim_left",
        "and_elim_right",
        "false_elim",
        "exists_intro",
        "exists_elim",
        "convert",
        "induction_on",
        "identity",
    ];

    /// The one numeral computation.
    const NUMERAL: &[&str] = &["eval_lit"];

    /// The public functions in `kernel.rs` that are not rules, each with why.
    ///
    /// Two of them build nothing at all: `mentions` reads a term and answers a
    /// question about it, and `subst` rewrites a proposition and returns a
    /// proposition. `subst_expr` is the term half of `subst`, and it is
    /// `pub(crate)` and not `pub`. The rest are methods on `Expr` and on `Thm` -
    /// two constructors of a term and five readers of a theorem - and a reader
    /// cannot make a theorem.
    const NOT_RULES: &[(&str, &str)] = &[
        ("mentions", "reads a term and answers a question; it builds no theorem"),
        (
            "ceil_intro",
            "builds the ceiling conjunction from `and_intro`'s two halves, after checking `e + 1 = k`",
        ),
        (
            "ceil_prop",
            "builds the ceiling conjunction as a `Prop`; it is a statement, not a theorem",
        ),
        (
            "ceil_parts",
            "reads the six parts of a ceiling out of the conjunction; it builds no theorem",
        ),
        ("ceil_up", "reads the first half of the ceiling conjunction"),
        ("ceil_down", "reads the second half of the ceiling conjunction"),
        (
            "prop_convert",
            "compares two propositions by normal form and answers a question; it builds no theorem",
        ),
        (
            "subst",
            "rewrites a proposition and returns a proposition, not a theorem",
        ),
        (
            "subst_expr",
            "the term half of `subst`: `pub(crate)`, and it returns a term",
        ),
        (
            "subst_expr_all",
            "several names in one pass, for the two places that substitute a case's binders and a function's parameters together; it returns a term",
        ),
        ("var", "a method on `Expr`: it builds a term, not a theorem"),
        ("lit", "a method on `Expr`: it builds a term, not a theorem"),
        ("hyps", "a method on `Thm`: it reads the hypotheses"),
        ("concl", "a method on `Thm`: it reads the conclusion"),
        ("steps", "a method on `Thm`: it reads the step count"),
        (
            "occurrences",
            "a method on `Thm`: it reads the step count with a premise counted once per use",
        ),
        (
            "rule_uses",
            "a method on `Thm`: it reads the rule applications behind it by name; it builds no theorem",
        ),
        (
            "derivation_state",
            "a method on `Thm`: it says whether the derivation can be emitted; it builds no theorem",
        ),
        ("goal_size", "a method on `Thm`: it reads the size of the conclusion"),
        ("measure_line", "a method on `Thm`: it renders the measurement"),
        (
            "trace_complete",
            "a method on `Thm`: it asks whether the recorded derivation has a premise nobody wrote down, and answers yes or no; it applies no rule and builds no theorem",
        ),
        (
            "prover_backed",
            "a reader of the flag `prove` sets: it answers whether a search closed part of \
             this derivation, and it concludes nothing, so it is not a rule",
        ),
        (
            "mark_prover_backed",
            "the setter for that flag: it marks a theorem as built on a search and returns it \
             unchanged otherwise, so it is not a rule",
        ),
    ];

    /// Four rules are named in `peano::TRUSTED` without the suffix their function
    /// carries, so the pair is written down here instead of guessed.
    const TRUSTED_SPELLING: &[(&str, &str)] = &[
        ("zero_add", "zero_add_ax"),
        ("succ_add", "succ_add_ax"),
        ("zero_mul", "zero_mul_ax"),
        ("succ_mul", "succ_mul_ax"),
    ];

    /// One public function found in `kernel.rs`.
    struct Public {
        name: String,
        /// The line that declares it is indented, so it is a method in an `impl`.
        method: bool,
        /// The `pub` carried a path - `pub(crate)`, `pub(super)`, `pub(in ...)` -
        /// so it is not reachable from outside the crate.
        restricted: bool,
    }

    /// Every public function in `kernel.rs`, read from the file itself.
    ///
    /// Every form of `pub` is accepted, and so is any indentation: a rule written
    /// inside a module is still a rule, and a scan that only looked for `pub fn `
    /// at the first column saw 47 of the 55 public functions here and reported a
    /// pin that could not fail. `pub const fn`, `pub unsafe fn` and `pub async fn`
    /// are read as well, so a rule written that way is not invisible either.
    fn public_fns() -> Vec<Public> {
        let source = include_str!("kernel.rs");
        let mut out = Vec::new();
        for line in source.lines() {
            let trimmed = line.trim_start();
            let Some(rest) = trimmed.strip_prefix("pub") else {
                continue;
            };
            let (rest, restricted) = if rest.starts_with('(') {
                match rest.find(')') {
                    Some(end) => (&rest[end + 1..], true),
                    None => continue,
                }
            } else {
                (rest, false)
            };
            let mut rest = rest.trim_start();
            for qualifier in ["const ", "unsafe ", "async ", "extern "] {
                if let Some(after) = rest.strip_prefix(qualifier) {
                    rest = after.trim_start();
                }
            }
            let Some(rest) = rest.strip_prefix("fn ") else {
                continue;
            };
            if let Some((name, _)) = rest.split_once('(') {
                out.push(Public {
                    name: name.trim().to_string(),
                    method: line.starts_with(' ') || line.starts_with('\t'),
                    restricted,
                });
            }
        }
        out
    }

    /// The comments in this file say how many rules each list holds, and those
    /// numbers are written by hand. This reads the comment back and compares it
    /// with the lists, so a number that drifts from the code fails a test instead
    /// of becoming a sentence a reader trusts.
    ///
    /// It is narrow on purpose: it checks the three phrases that describe the
    /// three lists, and the one sentence that enumerates the logic rules. A
    /// search for "any number beside any word" would answer for prose it cannot
    /// judge.
    #[test]
    fn the_comment_counts_the_rules_the_lists_hold() {
        let src = include_str!("kernel.rs");
        // The module doc and nothing else: this test's own text names the phrases
        // it looks for, so a scan of the whole file would find itself.
        let doc = &src[..src.find("\nuse std::ops").expect("the module doc ends")];
        let src = doc;
        for (phrase, len) in [
            ("Logic rules (", LOGIC.len()),
            ("Arithmetic axioms (", ARITHMETIC.len()),
            ("Numeral computation (", NUMERAL.len()),
        ] {
            let mut seen = 0;
            let mut rest = src;
            while let Some(at) = rest.find(phrase) {
                let after = &rest[at + phrase.len()..];
                let digits: String = after.chars().take_while(char::is_ascii_digit).collect();
                assert!(
                    !digits.is_empty(),
                    "`{phrase}` is written in the comment and no number follows it"
                );
                let written: usize = digits.parse().expect("the comment writes a number");
                assert_eq!(
                    written, len,
                    "the comment says `{phrase}{written})` and the list holds {len}"
                );
                seen += 1;
                rest = after;
            }
            assert!(
                seen > 0,
                "the comment does not say how many `{phrase}` there are"
            );
        }

        // The sentence that enumerates the logic rules names every one of them: a
        // list that is short by five names is worse than a number that is short by
        // three, because the reader does not know the missing ones exist.
        let start = src.find("Logic rules (").expect("the logic sentence");
        let end = src[start..]
            .find("\n//!\n")
            .map(|i| start + i)
            .unwrap_or(src.len());
        let sentence = &src[start..end];
        for name in LOGIC {
            assert!(
                sentence.contains(&format!("`{name}`")),
                "the sentence that lists the logic rules does not name `{name}`"
            );
        }
    }

    #[test]
    fn the_three_lists_are_the_numbers_they_claim() {
        assert_eq!(ARITHMETIC.len(), 18, "the arithmetic axioms are 18");
        assert_eq!(LOGIC.len(), 24, "the logic rules are 24");
        assert_eq!(NUMERAL.len(), 1, "the numeral computations are 1");
        assert_eq!(
            ARITHMETIC.len() + LOGIC.len() + NUMERAL.len(),
            43,
            "18 + 24 + 1 = 43"
        );
    }

    /// The README states the count, and this test is what holds the two documents
    /// to one number.
    ///
    /// Before it, they were two numbers: the README said forty-seven rules and its
    /// logic list did not name `subst_eq`, while the three lists here held
    /// forty-two and did. Its arithmetic count was stale in the other direction,
    /// still carrying `divmod`'s three and `ceil`'s three after division became a
    /// definition and the ceiling became a composition. A number written twice in
    /// prose is a number that drifts, so both are read back out of the README's own
    /// text here, and every logic rule has to be named there.
    #[test]
    fn the_readme_states_the_count_the_lists_hold() {
        let readme = include_str!("../README.md");
        let total = ARITHMETIC.len() + LOGIC.len() + NUMERAL.len();
        // The number written immediately before `phrase`, in digits.
        let stated = |phrase: &str| -> usize {
            let at = readme
                .find(phrase)
                .unwrap_or_else(|| panic!("the README does not say `{phrase}`"));
            let digits: String = readme[..at]
                .chars()
                .rev()
                .take_while(char::is_ascii_digit)
                .collect::<Vec<char>>()
                .into_iter()
                .rev()
                .collect();
            digits
                .parse()
                .unwrap_or_else(|_| panic!("no number is written before `{phrase}`"))
        };
        assert_eq!(stated(" rules are trusted"), total, "the README's total");
        assert_eq!(
            stated(" arithmetic axioms**"),
            ARITHMETIC.len(),
            "the README's arithmetic count"
        );
        assert_eq!(stated(" logic rules**"), LOGIC.len(), "the README's logic count");
        for name in LOGIC {
            assert!(
                readme.contains(&format!("`{name}`")),
                "the README's logic list does not name `{name}`, so a reader does not know it exists"
            );
        }
    }

    /// The three lists as one: the 46 names.
    fn declared() -> Vec<&'static str> {
        ARITHMETIC
            .iter()
            .chain(LOGIC.iter())
            .chain(NUMERAL.iter())
            .copied()
            .collect()
    }

    #[test]
    fn every_declared_rule_is_a_public_function_in_kernel_rs() {
        let fns = public_fns();
        let mut missing: Vec<&str> = Vec::new();
        for name in declared() {
            if !fns.iter().any(|f| f.name == name) {
                missing.push(name);
            }
        }
        assert!(
            missing.is_empty(),
            "declared as a rule and not a public function in kernel.rs: {missing:?}"
        );
    }

    #[test]
    fn no_public_function_in_kernel_rs_is_left_undeclared() {
        let declared = declared();
        let not_rules: Vec<&str> = NOT_RULES.iter().map(|(name, _)| *name).collect();
        let mut undeclared: Vec<String> = Vec::new();
        for found in public_fns() {
            if declared.contains(&found.name.as_str()) || not_rules.contains(&found.name.as_str()) {
                continue;
            }
            undeclared.push(format!(
                "{} ({}pub fn{})",
                found.name,
                if found.restricted { "crate-" } else { "" },
                if found.method { ", a method" } else { "" }
            ));
        }
        assert!(
            undeclared.is_empty(),
            "public functions in kernel.rs that are neither a declared rule nor one of \
             the non-rules with a reason: {undeclared:?}"
        );
    }

    /// The scan reads every form of `pub`, and this is the test that says so.
    ///
    /// The pin before this one looked for `pub fn ` at the first column and found
    /// 47 of the 55 public functions in the file: seven methods and one
    /// `pub(crate)` were invisible, and a rule written in either shape would have
    /// left the pin green. The four counts below are the whole file: 50 rules,
    /// three free functions that build nothing, two `pub(crate)` helpers, and eight
    /// methods. A public function that moves between those groups, or a new one
    /// that lands in none of them, changes a number here.
    #[test]
    fn the_scan_sees_every_form_of_public_function() {
        let fns = public_fns();
        let declared = declared();
        let not_rules: Vec<&str> = NOT_RULES.iter().map(|(name, _)| *name).collect();
        let rules = fns
            .iter()
            .filter(|f| declared.contains(&f.name.as_str()))
            .count();
        let helpers = fns
            .iter()
            .filter(|f| !declared.contains(&f.name.as_str()) && !f.method && !f.restricted)
            .count();
        let crate_only = fns
            .iter()
            .filter(|f| !declared.contains(&f.name.as_str()) && !f.method && f.restricted)
            .count();
        let methods = fns.iter().filter(|f| f.method).count();
        assert_eq!(fns.len(), 66, "public functions in kernel.rs");
        assert_eq!(rules, 43, "of them are the rules");
        assert_eq!(
            helpers, 8,
            "free functions that build nothing: mentions, subst, prop_convert, the three \
             ceiling helpers, and the two that build and read the ceiling conjunction"
        );
        assert_eq!(
            crate_only, 2,
            "the `pub(crate)` helpers: subst_expr and subst_expr_all"
        );
        assert_eq!(methods, 13, "methods on `Expr` and `Thm`");
        assert_eq!(rules + helpers + crate_only + methods, fns.len());
        assert!(
            fns.iter().any(|f| f.name == "subst_expr" && f.restricted),
            "the scan does not see a `pub(crate)` function"
        );
        assert!(
            fns.iter().any(|f| f.name == "concl" && f.method),
            "the scan does not see an indented `pub fn`"
        );
        let _ = not_rules;
    }

    #[test]
    fn the_trusted_list_names_twenty_nine_of_the_forty_two() {
        let entries = crate::peano::TRUSTED;
        assert_eq!(entries.len(), 29, "TRUSTED names 29 rules");
        let mut arithmetic = 0usize;
        let mut logic = 0usize;
        for entry in entries {
            let name = entry
                .split_once(':')
                .map(|(name, _)| name.trim())
                .unwrap_or_else(|| panic!("a TRUSTED entry with no name: `{entry}`"));
            let function = TRUSTED_SPELLING
                .iter()
                .find(|(short, _)| *short == name)
                .map(|(_, long)| *long)
                .unwrap_or(name);
            if ARITHMETIC.contains(&function) {
                arithmetic += 1;
            } else if LOGIC.contains(&function) {
                logic += 1;
            } else {
                panic!("`{name}` is in TRUSTED and is not one of the 43 rules");
            }
        }
        assert_eq!(arithmetic, 18, "TRUSTED names the 18 arithmetic axioms");
        assert_eq!(logic, 11, "TRUSTED names 11 of the 24 logic rules");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_capturing_substitution_renames_instead_of_refusing() {
        // `forall b. a = b` with `b` put in for `a`: the binder would capture the
        // term, and this used to be an error. Now the binder is renamed.
        let prop = Prop::All(
            "b".to_string(),
            Box::new(Prop::Eq(Expr::var("a"), Expr::var("b"))),
        );
        let out = subst(&prop, "a", &Expr::var("b")).expect("the substitution renames");
        assert_eq!(
            out,
            Prop::All(
                "b__1".to_string(),
                Box::new(Prop::Eq(Expr::var("b"), Expr::var("b__1"))),
            )
        );

        // The same statement with the name written by hand gives the same term, so
        // the automatic choice is the one a person would have made.
        let hand = Prop::All(
            "b__1".to_string(),
            Box::new(Prop::Eq(Expr::var("a"), Expr::var("b__1"))),
        );
        assert_eq!(
            out,
            subst(&hand, "a", &Expr::var("b")).expect("the named version substitutes")
        );

        // Deterministic: the same input picks the same name every time.
        assert_eq!(out, subst(&prop, "a", &Expr::var("b")).unwrap());

        // A substitution that captures nothing is untouched: no existing proof term
        // can change shape, because the rename happens only on the path that used to
        // refuse.
        let plain = Prop::All(
            "c".to_string(),
            Box::new(Prop::Eq(Expr::var("a"), Expr::var("c"))),
        );
        assert_eq!(
            subst(&plain, "a", &Expr::var("b")).unwrap(),
            Prop::All(
                "c".to_string(),
                Box::new(Prop::Eq(Expr::var("b"), Expr::var("c"))),
            )
        );

        // Two binders, and the second one is the one that captures.
        let two = Prop::All(
            "c".to_string(),
            Box::new(Prop::All(
                "b".to_string(),
                Box::new(Prop::Eq(Expr::var("a"), Expr::var("b"))),
            )),
        );
        let out = subst(&two, "a", &Expr::var("b")).expect("the inner binder renames");
        assert_eq!(
            out,
            Prop::All(
                "c".to_string(),
                Box::new(Prop::All(
                    "b__1".to_string(),
                    Box::new(Prop::Eq(Expr::var("b"), Expr::var("b__1"))),
                )),
            )
        );
    }

    /// A premise stated in a form that is only definitionally the case is accepted,
    /// and the theorem it yields is the same theorem the syntactic form yields.
    #[test]
    fn a_premise_stated_in_a_convertible_form_is_accepted() {
        use crate::data::{Case, Ctor, Env, Fn, Signature};
        let mut env = Env::new();
        env.declare(Signature {
            name: "Bits".to_string(),
            params: Vec::new(),
            ctors: vec![
                Ctor {
                    name: "nil".to_string(),
                    args: Vec::new(),
                },
                Ctor {
                    name: "one".to_string(),
                    args: Vec::new(),
                },
            ],
        })
        .expect("the two values declare");
        let size = |e: Expr| Expr::Sym("size".to_string(), vec![e]);
        env.define(Fn {
            name: "size".to_string(),
            params: Vec::new(),
            ind: "Bits".to_string(),
            cases: vec![
                Case {
                    depth: 0,
                    ctor: "nil".to_string(),
                    binders: Vec::new(),
                    body: Expr::Lit(0),
                },
                Case {
                    depth: 0,
                    ctor: "one".to_string(),
                    binders: Vec::new(),
                    body: Expr::Lit(1),
                },
            ],
        })
        .expect("the fold defines");
        let x = Expr::var("x");
        let motive = Prop::Eq(size(x.clone()), size(x.clone()));

        // The syntactic form: each premise is the motive at the constructor.
        let syntactic: Vec<Thm> = ["nil", "one"]
            .iter()
            .map(|c| {
                refl(&size(Expr::Sym(c.to_string(), Vec::new()))).expect("refl at a value")
            })
            .collect();
        let borrowed: Vec<(&[&str], &Thm)> =
            syntactic.iter().map(|t| (&[] as &[&str], t)).collect();
        let from_syntax = induction_on(&env, "Bits", "x", &motive, &borrowed)
            .expect("the syntactic form is accepted");

        // The convertible form: the same premises with the definition unfolded.
        let unfolded: Vec<Thm> = [0u128, 1]
            .iter()
            .map(|v| assume(Prop::Eq(Expr::Lit(*v), Expr::Lit(*v))).expect("assumed"))
            .collect();
        let borrowed: Vec<(&[&str], &Thm)> =
            unfolded.iter().map(|t| (&[] as &[&str], t)).collect();
        let from_conversion = induction_on(&env, "Bits", "x", &motive, &borrowed)
            .expect("a premise stated in a convertible form is accepted");

        assert_eq!(
            from_syntax.concl, from_conversion.concl,
            "the same theorem comes out"
        );
        assert_eq!(
            from_syntax.steps(),
            from_conversion.steps(),
            "and at the same size"
        );
    }

    /// A premise that is genuinely another case is still refused, with the same
    /// error: the fallback compares propositions, it does not accept any premise.
    #[test]
    fn a_premise_that_is_another_case_is_still_refused() {
        use crate::data::{Case, Ctor, Env, Fn, Signature};
        let mut env = Env::new();
        env.declare(Signature {
            name: "Bits".to_string(),
            params: Vec::new(),
            ctors: vec![
                Ctor {
                    name: "nil".to_string(),
                    args: Vec::new(),
                },
                Ctor {
                    name: "one".to_string(),
                    args: Vec::new(),
                },
            ],
        })
        .expect("the two values declare");
        let size = |e: Expr| Expr::Sym("size".to_string(), vec![e]);
        env.define(Fn {
            name: "size".to_string(),
            params: Vec::new(),
            ind: "Bits".to_string(),
            cases: vec![
                Case {
                    depth: 0,
                    ctor: "nil".to_string(),
                    binders: Vec::new(),
                    body: Expr::Lit(0),
                },
                Case {
                    depth: 0,
                    ctor: "one".to_string(),
                    binders: Vec::new(),
                    body: Expr::Lit(1),
                },
            ],
        })
        .expect("the fold defines");
        let x = Expr::var("x");
        let motive = Prop::Eq(size(x.clone()), size(x.clone()));
        // `Eq(0, 1)` is no case of this motive at any value.
        let wrong = assume(Prop::Eq(Expr::Lit(0), Expr::Lit(1))).expect("assumed");
        let right = refl(&size(Expr::Sym("nil".to_string(), Vec::new()))).expect("refl");
        let borrowed: Vec<(&[&str], &Thm)> = vec![(&[], &wrong), (&[], &right)];
        let refused = induction_on(&env, "Bits", "x", &motive, &borrowed);
        match refused {
            Err(Error::Mismatch(m)) => assert_eq!(
                m, "induction_on: a premise is not the case it belongs to",
                "the same error, word for word"
            ),
            Err(other) => panic!("the wrong error: {other:?}"),
            Ok(_) => panic!("a premise that is not a case was accepted"),
        }
    }

    /// `prop_convert` answers yes for the same proposition written two ways and no
    /// for two different ones, and it does not rename binders.
    #[test]
    fn prop_convert_decides_by_normal_form_and_by_binder_name() {
        use crate::data::{Case, Ctor, Env, Fn, Signature};
        let mut env = Env::new();
        env.declare(Signature {
            name: "Bits".to_string(),
            params: Vec::new(),
            ctors: vec![Ctor {
                name: "nil".to_string(),
                args: Vec::new(),
            }],
        })
        .expect("the value declares");
        let size = |e: Expr| Expr::Sym("size".to_string(), vec![e]);
        env.define(Fn {
            name: "size".to_string(),
            params: Vec::new(),
            ind: "Bits".to_string(),
            cases: vec![Case {
                depth: 0,
                ctor: "nil".to_string(),
                binders: Vec::new(),
                body: Expr::Lit(0),
            }],
        })
        .expect("the fold defines");
        let nil = || Expr::Sym("nil".to_string(), Vec::new());

        assert!(
            prop_convert(&env, &Prop::Eq(size(nil()), Expr::Lit(0)), &Prop::Eq(Expr::Lit(0), Expr::Lit(0)))
                .expect("decided"),
            "a defined term and its value are the same term"
        );
        assert!(
            !prop_convert(&env, &Prop::Eq(Expr::Lit(0), Expr::Lit(0)), &Prop::Eq(Expr::Lit(0), Expr::Lit(1)))
                .expect("decided"),
            "two different equations are two propositions"
        );
        assert!(
            prop_convert(
                &env,
                &Prop::Imp(
                    Box::new(Prop::Eq(Expr::Lit(0), Expr::Lit(0))),
                    Box::new(Prop::All("n".to_string(), Box::new(Prop::False))),
                ),
                &Prop::Imp(
                    Box::new(Prop::Eq(size(nil()), Expr::Lit(0))),
                    Box::new(Prop::All("n".to_string(), Box::new(Prop::False))),
                ),
            )
            .expect("decided"),
            "the connectives are compared through, not as text"
        );
        assert!(
            !prop_convert(
                &env,
                &Prop::All("n".to_string(), Box::new(Prop::False)),
                &Prop::All("m".to_string(), Box::new(Prop::False)),
            )
            .expect("decided"),
            "a binder name is part of the proposition"
        );
    }


    /// Every rule in the kernel has a wrapper in the recorder, and every wrapper
    /// names a rule the kernel has.
    ///
    /// `recorder.rs` is what writes a step into a trace. A rule the kernel has and
    /// the recorder does not wrap is a proof that runs, a trace that loses the
    /// step, and a count that comes back from somewhere other than the proof: the
    /// rule fires, nothing is recorded, and the number the theorem reports is not
    /// about the tree of steps that produced it. That is the shape of the defect
    /// the other three guards in this module close, one layer further out.
    ///
    /// The two lists below are closed on purpose. A name in neither fails the
    /// test, so a rule added tomorrow cannot arrive without a wrapper and cannot
    /// arrive silently unwrapped.
    #[test]
    fn every_rule_in_the_kernel_has_a_recorder_wrapper() {
        // Rules the kernel builds and the recorder does not wrap yet. Every one of
        // them is a rule: it takes premises and returns a theorem. The list may
        // only shrink, and it does so in the commit that writes the wrapper,
        // because the second assertion below fails on a name that is wrapped and
        // still listed here.
        const UNWRAPPED: [&str; 1] = [
            "induction_on",
        ];

        let kernel = include_str!("kernel.rs");
        let recorder = include_str!("recorder.rs");

        // A rule is a `pub fn` whose signature returns a theorem. Read the
        // signature, not the body: the body is where the rule is built and a
        // reader who wants the list should not have to follow it.
        let mut rules: Vec<String> = Vec::new();
        let mut rest = kernel;
        while let Some(at) = rest.find("pub fn ") {
            let after = &rest[at + "pub fn ".len()..];
            let name: String = after
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            let tail = &after[name.len()..];
            let signature_ends = tail.find('{').unwrap_or(tail.len());
            if tail[..signature_ends].contains("Result<Thm, Error>") && !name.is_empty() {
                rules.push(name);
            }
            rest = &after[signature_ends.min(after.len())..];
        }
        assert!(
            rules.len() > 30,
            "the scan found {} rules, so it is not reading the file it thinks it is",
            rules.len()
        );

        let wrapped: Vec<String> = {
            let head = recorder
                .find("rules! {")
                .expect("recorder.rs has no `rules!` block, so this scan read nothing");
            let block = &recorder[head..];
            let end = block.find("\n}").expect("the `rules!` block never closes");
            block[..end]
                .lines()
                .filter_map(|line| {
                    let trimmed = line.trim_start();
                    let name: String = trimmed
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_')
                        .collect();
                    if trimmed[name.len()..].starts_with('(') && !name.is_empty() {
                        Some(name)
                    } else {
                        None
                    }
                })
                .collect()
        };
        assert!(
            wrapped.len() > 30,
            "the scan found {} wrappers, so it is not reading the file it thinks it is",
            wrapped.len()
        );

        for rule in &rules {
            assert!(
                wrapped.contains(rule) || UNWRAPPED.contains(&rule.as_str()),
                "`{rule}` builds a theorem in kernel.rs and `rules!` in recorder.rs does not wrap it, so a proof that uses it records no step: write the wrapper, or name it in UNWRAPPED with the reason it is not a rule"
            );
        }
        for name in UNWRAPPED {
            assert!(
                rules.iter().any(|rule| rule == name),
                "`{name}` is listed as unwrapped and the kernel no longer has a rule by that name"
            );
            assert!(
                !wrapped.iter().any(|wrapper| wrapper == name),
                "`{name}` has a wrapper now, so it leaves UNWRAPPED in the same commit"
            );
        }
        for wrapper in &wrapped {
            assert!(
                rules.iter().any(|rule| rule == wrapper),
                "recorder.rs wraps `{wrapper}` and the kernel has no `pub fn {wrapper}` that returns a theorem"
            );
        }
    }

    // The ceiling rule's two defects, pinned where the rule lives. They were
    // pinned in `crates/burhan/tests/ceil.rs`, which went with the suite trim;
    // a rule in this file is protected by this file's own tests, and those are
    // not held to a cell the way `tests/` is.
    //
    // `a = 2, k = 2, c = 1, e = 1` is the case the defect was reported with:
    // `2 <= 1*2` with witness `0`, `1*2 <= 2+1` with witness `1`, `1+1 = 2`.
    fn lit(n: u128) -> Expr {
        Expr::lit(n)
    }

    /// `1 <= 0` must not be derivable. The second premise is `1*1 <= 1*1`, whose
    /// right side is not `0 + 0`, so it is a proof of a different inequality and
    /// the rule refuses it by name instead of reading only its left side.
    #[test]
    fn a_ceiling_from_the_wrong_second_premise_is_refused() {
        let one = lit(1) * lit(1); // 1 * 1
        let up = le_intro(&lit(0), &one, &one, &zero_add_ax(&one).expect("0 + x = x"))
            .expect("0 <= 1*1");
        let down = le_intro(
            &one,
            &one,
            &lit(0),
            &all_elim(&crate::peano::add_zero().expect("add_zero"), &one).expect("x + 0 = x"),
        )
        .expect("1*1 <= 1*1");
        let ek = succ_lit(0).expect("S(0) = 1");

        match ceil_intro(&lit(0), &lit(1), &lit(1), &lit(0), &up, &down, &ek) {
            Err(Error::Mismatch(m)) => assert_eq!(
                m, "ceil_intro: the second premise is not c*k <= a + e",
                "the refusal names the premise that was wrong"
            ),
            other => panic!(
                "the kernel accepted a ceiling whose second premise is not c*k <= a + e: {:?}",
                other.map(|t| t.concl().clone())
            ),
        }
    }

    /// A `Le` with a variable witness does not come out of `le_intro`: the rule
    /// builds one only from `a + k = b`, so the witness it stores is the term the
    /// premise names. With no such equation there is no inequality, and when the
    /// equation is assumed the variable is a hypothesis of the theorem rather
    /// than a value the rule invented.
    #[test]
    fn a_le_with_a_variable_witness_is_refused_by_le_intro() {
        let (a, b) = (lit(2), lit(3));
        let u = Expr::var("u");

        // `2 + 1 = 3` is not `2 + u = 3`: the witness the caller asks for is not
        // the one the proof carries, and the rule refuses it.
        let two_plus_one = eval_lit(Op::Add, 2, 1).expect("2 + 1 = 3");
        match le_intro(&a, &b, &u, &two_plus_one) {
            Err(Error::Mismatch(m)) => assert_eq!(
                m, "le_intro: the proof is not a + k = b",
                "the rule refuses a witness its premise does not name"
            ),
            other => panic!(
                "le_intro built a <= b with a witness nothing proved: {:?}",
                other.map(|t| t.concl().clone())
            ),
        }

        // The only way to read `2 <= 3` with `u` is to assume `2 + u = 3`, and
        // then `u` comes in as a hypothesis rather than out of thin air.
        let assumed = assume(Prop::Eq(a.clone() + u.clone(), b.clone())).expect("assumed");
        let le = le_intro(&a, &b, &u, &assumed).expect("2 + u = 3 reads as 2 <= 3");
        assert_eq!(le.concl(), &Prop::Le(a.clone(), b.clone(), u.clone()));
        assert_eq!(le.hyps(), &[Prop::Eq(a + u, b)][..]);
    }

    /// A true ceiling goes through, and it carries the witnesses its premises
    /// proved rather than fresh variables. The ceiling is the conjunction of the
    /// two inequalities, so the eliminations hand back exactly those two, and the
    /// second one read back is the equation the report had: `1*2 + 1 = 2 + 1`.
    #[test]
    fn a_true_ceiling_carries_the_premises_witnesses() {
        // a = 2, k = 2, c = 1, e = 1: 2 <= 1*2, 1*2 <= 2+1, and 1+1 = 2.
        let (a, k, c, e) = (lit(2), lit(2), lit(1), lit(1));
        let ck = c.clone() * k.clone();

        // 2 + 0 = 1*2, witness 0 for 2 <= 1*2
        let up_proof = trans(
            &eval_lit(Op::Add, 2, 0).expect("2 + 0 = 2"),
            &sym(&eval_lit(Op::Mul, 1, 2).expect("1 * 2 = 2")).expect("symmetry"),
        )
        .expect("transitivity");
        let up = le_intro(&a, &ck, &lit(0), &up_proof).expect("2 <= 1*2");

        // (1*2) + 1 = 2 + 1, witness 1 for 1*2 <= 2+1
        let down_proof = add_congr(
            &eval_lit(Op::Mul, 1, 2).expect("1 * 2 = 2"),
            &refl(&lit(1)).expect("reflexivity"),
        )
        .expect("congruence");
        let down =
            le_intro(&ck, &(a.clone() + e.clone()), &lit(1), &down_proof).expect("1*2 <= 2+1");

        let ek = succ_lit(1).expect("S(1) = 2");

        let t = ceil_intro(&a, &k, &c, &e, &up, &down, &ek).expect("a true ceiling");
        assert_eq!(
            t.concl(),
            &Prop::And(
                Box::new(Prop::Le(a.clone(), ck.clone(), lit(0))),
                Box::new(Prop::Le(ck.clone(), a.clone() + e.clone(), lit(1))),
            )
        );
        assert!(t.hyps().is_empty(), "no hypotheses: every premise was proved");

        // and the two eliminations hand back the premises' witnesses
        let up_out = ceil_up(&t).expect("ceil_up");
        assert_eq!(up_out.concl(), &Prop::Le(a.clone(), ck.clone(), lit(0)));
        let down_out = ceil_down(&t).expect("ceil_down");
        assert_eq!(
            down_out.concl(),
            &Prop::Le(ck.clone(), a.clone() + e.clone(), lit(1))
        );

        // the equation behind the second one is the reported case's: 1*2 + 1 = 2 + 1
        assert_eq!(
            le_elim(&down_out).expect("le_elim").concl(),
            &Prop::Eq(ck + lit(1), a + e)
        );
    }
}
