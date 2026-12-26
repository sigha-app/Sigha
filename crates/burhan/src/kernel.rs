//! The kernel: terms, propositions, the definitions a proof is checked against,
//! and the rules that make a theorem.
//!
//! A theorem is made here and nowhere else. Every module beside this one hands
//! this file a proposition and a rule name - `source` parses a script,
//! `elaborate` reads it, `tactics` folds rule calls - and this file answers with
//! a theorem or refuses. `data` checks the declarations the definitions and the
//! constructors are read against.
//!
//! The shape:
//!
//! - **Terms** are a variable, a numeral, a name, an application, a successor, a
//!   negation and a binder. There is no addition, multiplication or power in the
//!   term language: `+`, `*`, `^` and `<=` are names the environment defines.
//! - **Propositions** are equality, `all`, `exists`, `imp`, `and`, `or`, false,
//!   and an applied proposition name.
//! - **Definitions** live in the environment, each a table of clauses matching on
//!   a constructor, and `<=` is a proposition definition whose body is
//!   `exists k. a + k = b`.
//! - **Rules**: thirty-five, counted by the three lists below - `ARITHMETIC` 5,
//!   `LOGIC` 29, `NUMERAL` 1 - and `gates/trust.tsv` pins the count. `identity`
//!   is a rule, and so are `sym`, `trans`, `succ_congr` and `add_congr`: they are
//!   in `LOGIC` and `ARITHMETIC` and the counter counts them. The layer's three
//!   are in `LOGIC` and counted too: `LAYER` is the list the environment switch
//!   reads, not a count set aside. One entry switches the layer on -
//!   `real_lift_identity` - and its state is `closed-layer` for that reason, so
//!   `proved` counts the entries that close without a layer rule and not every entry
//!   in the file.
//!
//! `convert` is not a rule: the reduction it used to certify is
//! `data::Env::normalize`, which `identity` spends. `induction` is not a rule
//! either; `induction_on` is.

use crate::sym::intern;
use std::collections::BTreeMap;

use crate::sym::Sym;

/// The kernel's rules, in the three kinds the tree counts them by.
///
/// These are the rules the tree has, not the rules the owner has decided on. A
/// name here is a `pub fn` in this file; the rule list the owner has decided on is
/// wider than this, and the difference is the work, not a typo.
///
/// `NUMERAL` holds `eval`, the closed-numeral rule, and it was empty from `333e7b89`
/// - when the numeral rule left with the library - until that rule was added on
///   20 December. The sentence here used to say it was empty, which stopped being true
///   the day a rule was counted in it; a list described as empty is the one shape of
///   prose a reader cannot check by reading the list.
pub const ARITHMETIC: &[&str] = &["succ_congr", "divmod", "neg", "addR_congr", "mulR_congr"];

pub const LOGIC: &[&str] = &[
    "assume",
    "refl",
    "sym",
    "trans",
    "add_congr",
    "subst_eq",
    "all_elim",
    "all_intro",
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
    "induction_on",
    "nat_strong_ind",
    "nat_no_confusion",
    "nat_lt_dec",
    "le_intro",
    "le_elim",
    "quot_sound",
    "quot_lift",
    "quot_lift_compute",
    "witness_intro",
];

pub const NUMERAL: &[&str] = &["eval"];

/// The layer's rules: the three the environment switch turns on.
///
/// They are IN the three lists above - `LOGIC` names all three - so
/// `gates/trust.tsv`'s `kernel_rules` counts them, and this list is what the switch
/// reads rather than a count set aside. The distinction that stays is reachability:
/// a rule here is only reachable in an environment that switched the layer on, and
/// no entry in the library does, so an entry that used one is marked `closed-layer`
/// and is not counted by `proved`.
///
/// What they are: `quot_sound` is the quotient's own axiom - two terms the relation
/// holds of are one class - and `quot_lift` is the eliminator's computation read as
/// congruence: a function that respects the relation respects it on the classes.
/// Both take a relation the environment DEFINES (`props`), because the kernel has
/// no opaque proposition: a `Call` the environment cannot expand is refused by
/// `check_prop_names`, and that refusal is what keeps every theorem in the tree
/// readable without the layer.
pub const LAYER: &[&str] = &["quot_sound", "quot_lift", "quot_lift_compute"];

/// The term language: variable, numeral, name, application, successor.
#[derive(Clone, PartialEq, Eq, Debug, Hash)]
pub enum Term {
    Var(Sym),
    Lit(u128),
    /// A declared constant: `zero`, `add`, `mul`, `pow`, `le`, a constructor.
    Name(Sym),
    /// `f(a, b)`: the head is a term, so a variable of function type applies.
    App(Box<Term>, Vec<Term>),
    /// The successor. Primitive, because it is what a numeral is built from.
    Succ(Box<Term>),
    /// The negative of a term. A `Lit` stays non-negative: the sign is this node
    /// and not a number, so `-3` is `Neg(Lit(3))` and `Lit(3)` is still three.
    Neg(Box<Term>),
    /// Truncated subtraction on the naturals: `Sub(a, b)` is `a - b`, and `0` when
    /// `b` is the larger. A node and not a defined function, because `Nat` is
    /// primitive here and `Fn::define` only defines over a type the environment
    /// declared: `Fn` can take `List` apart and cannot take `Nat` apart, so the
    /// three clauses are the kernel's own reductions.
    ///
    /// It is not `Neg`: `Neg` is a sign and makes `a + k = b` true of every pair,
    /// which is why a witness may not contain one. `Sub` is a function on the
    /// naturals and never leaves them, so a witness may contain it, and `Sub(0, 2)`
    /// is `0` and not `-2`.
    Sub(Box<Term>, Box<Term>),
    /// `\x. b`: a binder. The name is the bound variable and the body is a term.
    ///
    /// This is the layer's node and not the base kernel's: no rule in the three
    /// lists reads it, no definition matches on it, and an environment that does
    /// not switch the layer on cannot build one from a script. What it buys is the
    /// one thing the term language lacked - a function written as a term rather
    /// than as a clause table - which is what a quotient's eliminator has to be
    /// given. Beta is `data::Env::normalize`, and `identity` reads this node as an
    /// atom: a binder is not a polynomial, so an equation about one is decided
    /// only when both sides are the same binder.
    /// The binder is a boxed string and not a `String`: a `Term` is 32 bytes and
    /// the reducer's frames are measured in it - a `String` here made the enum 48
    /// bytes, every frame a third larger, and `exists k. 19683 + k = 279841` aborted
    /// on the stack the test harness gives a test.
    Lam(Sym, Box<Term>),
}

impl Term {
    pub fn var(n: &str) -> Term {
        Term::Var(intern(n))
    }
    pub fn lit(n: u128) -> Term {
        Term::Lit(n)
    }
    /// The numeral zero.
    ///
    /// This was `Name("zero")` until the confluence check found that the two spellings
    /// do not meet: a table whose base clause answered `zero` left the term as a name,
    /// `poly_of` read it as an atom, and `0 * a = 0` was refused as "not one
    /// polynomial". `Lit(0)` is the canonical spelling because it is what the numerals
    /// and the polynomials read.
    pub fn zero() -> Term {
        Term::Lit(0)
    }
    pub fn succ(t: Term) -> Term {
        Term::Succ(Box::new(t))
    }
    pub fn call(name: &str, args: Vec<Term>) -> Term {
        Term::App(Box::new(Term::Name(intern(name))), args)
    }
    pub(crate) fn add(a: Term, b: Term) -> Term {
        Term::call("add", vec![a, b])
    }
    pub(crate) fn mul(a: Term, b: Term) -> Term {
        Term::call("mul", vec![a, b])
    }
    pub fn pow(a: Term, b: Term) -> Term {
        Term::call("pow", vec![a, b])
    }
    /// `\x. body`, the layer's binder.
    pub fn lam(name: &str, body: Term) -> Term {
        Term::Lam(intern(name), Box::new(body))
    }
    fn head(&self) -> Option<&str> {
        match self {
            Term::Name(n) => Some(n.as_str()),
            // A sign has no head: it is not a name a definition could be applied
            // as. `None` here is a fact the caller has to read, and `check_term`
            // is the caller that refuses on it instead of walking past it.
            Term::Neg(_) => None,
            _ => {
                sigha_base::law!(catchall);
                None
            }
        }
    }
}

/// The proposition language: seven connectives and an applied definition.
#[derive(Clone, PartialEq, Eq, Debug, Hash)]
pub enum Prop {
    Eq(Term, Term),
    All(Sym, Box<Prop>),
    /// `forall x : T. p`: a universal whose binder carries a type.
    ///
    /// The binder in [`Prop::All`] carries none, which is why every variable in this
    /// kernel is a natural and why nothing could be said about a value of a declared
    /// type. This is the same quantifier with the type written down, and `All` stays
    /// because every entry in the library is written with it: the parser translates a
    /// script's `forall` into this one when the script names a type, and a proposition
    /// written before the type existed keeps the spelling it was written with.
    ///
    /// The type is a **name** and not a [`crate::data::Ty`]: `forall xs : List. p` and
    /// not `forall xs : List A. p`. A `Ty` here would put a type that is not `Hash`
    /// inside a `Prop`, which is a cache key in `Env::expand_cache`, and a parametric
    /// binder is a second question with its own answer.
    AllTy(Sym, Sym, Box<Prop>),
    Exists(Sym, Box<Prop>),
    Imp(Box<Prop>, Box<Prop>),
    And(Box<Prop>, Box<Prop>),
    Or(Box<Prop>, Box<Prop>),
    False,
    /// `le(a, b)`: a proposition named by the environment. It never reaches a
    /// theorem - `Env::expand` replaces it with the body the table holds.
    Call(Sym, Vec<Term>),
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
    /// `succ p`: one successor, then `p` against the predecessor.
    ///
    /// The pattern nests, so `S(0)` is `Succ(Box::new(Zero))` and not a separate
    /// shape, and a clause can say "exactly one" without catching every successor.
    /// `Pat::succ("k")` is the common `S(k)`.
    Succ(Box<Pat>),
    /// `S(S(...(S k)))`, `n` successors deep, binding `k`: the shape a fixed-divisor
    /// recursion needs. `quarter` descends four at a time, and `Succ(k)` is one deep,
    /// so without this a clause cannot match `S(S(S(S k)))` and the definition stays
    /// stuck on every argument instead of reducing.
    SuccN(usize, String),
}

impl Pat {
    /// `S(S(...(0)))`: exactly `n` successors over zero, so it matches one numeral
    /// and nothing else. `Pat::exactly(1)` is `S(0)`.
    pub fn exactly(n: usize) -> Pat {
        let mut p = Pat::Zero;
        for _ in 0..n {
            p = Pat::Succ(Box::new(p));
        }
        p
    }

    /// `S(k)`: one successor, binding `k`.
    pub fn succ(name: &str) -> Pat {
        Pat::Succ(Box::new(Pat::Bind(name.to_string())))
    }
}

/// One condition a clause may carry: an equation or a strict order between two
/// terms, decided on numerals after the clause's own patterns are bound.
///
/// A condition is not a rule and it proves nothing: it chooses which clause applies.
/// What it buys is a definition whose recursion needs a comparison - `div` recurses
/// while the divisor still fits - which patterns alone cannot say. A clause whose
/// condition is FALSE does not apply and the next clause for the same patterns
/// answers; a clause whose condition is UNDECIDED stops the call where it is, because
/// the clause might still apply and answering with the next one is a guess.
/// `check_clause_conditions` refuses a conditional clause that no unconditional
/// clause follows, so every definition is total on the numerals it can decide.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Decided {
    /// The condition is true at these arguments: the clause applies.
    Holds,
    /// The condition is false: the next clause for the same patterns answers.
    Fails,
    /// The condition is not decided at these arguments: the call is stuck.
    Undecided,
}

/// One condition a clause may carry, and what it says at the arguments it was bound
/// at is a `Decided` and not a `bool`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Cond {
    /// `a = b`, decided when both sides reduce to numerals.
    Eq(Term, Term),
    /// `a < b`, which is `exists k. a + S k = b` and is decided on numerals.
    Lt(Term, Term),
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
    /// The primary parameter: the one the clauses are written against.
    ///
    /// It is the primary one and not the only one. A table may descend on more than
    /// one argument - `add` and `mul` each have a clause matching on the first
    /// argument and another matching on the second - and what holds for every
    /// recursive call in this table is: one argument strictly decreases and the
    /// other is unchanged, so the pair decreases in the multiset order. That is the
    /// descent, and it terminates for the same reason the first-argument-only table
    /// did, without any argument having to be the one that always shrinks.
    ///
    /// Nothing here checks the descent: this field is documentation, and `matches`
    /// and `whnf` read the pattern list and nothing else. A table that descends on
    /// neither argument would be refused by nothing in this file.
    pub rec: usize,
    pub clauses: Vec<Clause>,
}

/// A proposition defined in the environment: `le(a, b) = exists k. a + k = b`.
#[derive(Clone, Debug)]
pub struct PropDef {
    pub params: Vec<String>,
    pub body: Prop,
}

/// What a name in the environment's one table is.
///
/// The four faces a definition has here, and no fifth: a function the reducer reads, a
/// relation the surface may name, and two kinds of symbol with no body. The last two
/// are the ones the separate tables carried - an uninterpreted function is an atom at
/// an arity, an uninterpreted predicate is an atom a conclusion may not mention - and
/// they are arms of the same table because a name is one name.
#[derive(Clone, Debug)]
pub enum Def {
    /// Clauses: the term this function returns at an argument.
    Fn(FnDef),
    /// A proposition with a body: `le(a, b) = exists k. a + k = b`.
    Prop(PropDef),
    /// A term symbol with no body, applied at this arity. An atom: no rule produces
    /// one and nothing reduces it.
    Opaque(usize),
    /// A predicate with no body: it may appear in a hypothesis, and a conclusion that
    /// mentions it is refused, so no rule can produce one.
    OpaquePred,
}

/// The definitions a proof is checked against.
#[derive(Debug, Default)]
pub struct Env {
    /// Every definition, in one table, told apart by the face it has.
    ///
    /// There were four tables here - `fns`, `props`, and the two the symbols with no
    /// body lived in - so a name was looked up in one place for a function, another
    /// for a relation and two more for an atom. One table and one [`Def`] says what a
    /// name is the first time it is read, and it is what makes a name one name: the
    /// five pairs `sum`/`SumOf`, `prod`/`ProdOf`, `fact`/`Fact`, `sub`/`Sub` and
    /// `div`+`mod`/`DivMod` can be one entry each instead of two tables that spell the
    /// same definition twice.
    pub defs: BTreeMap<String, Def>,
    /// Whether `Name("zero")` is the numeral zero in this environment.
    ///
    /// The arithmetic tables answered `zero` as a name for the empty sum, and terms
    /// written that way are already in parsed source, in emitted artifacts and in every
    /// proof that ran before the spelling was fixed. In the nat environment that name
    /// reduces to `Lit(0)`, so the old spelling and the new one meet. It is not global:
    /// an environment that declares its own `zero` constructor is talking about a
    /// different term, and folding that one into the numeral would be a quiet
    /// equivalence nobody asked for.
    pub zero_is_nat: bool,
    /// Whether the layer is on: the three rules in `LAYER`, and the symbols they
    /// name.
    ///
    /// Off in `Env::nat()`, which is every environment the library is checked in,
    /// so a script cannot reach a layer rule by writing its word: the step refuses
    /// with the layer's name in the message. `Env::nat_with_layer()` is the one
    /// environment that turns it on, and an entry that uses it carries
    /// `layer: on` and a `closed-layer` state.
    pub layer: bool,
    /// The conditions the clauses of a definition carry, keyed by function name and
    /// clause index. Empty for every definition whose clauses are patterns alone,
    /// which is every definition the library proves with today.
    pub conds: BTreeMap<(String, usize), Cond>,
    /// What `expand` answered for a proposition, because the answer is a function of
    /// the environment and the proposition and nothing else: the environment is not
    /// mutated while a rule runs, so the same input cannot mean two things in one
    /// session. The heaviest entries call `expand` tens of thousands of times over a
    /// few hundred steps, and every call rebuilt the same propositions.
    pub expand_cache: std::sync::Mutex<std::collections::HashMap<Prop, Prop>>,
    /// How many lookups the cache answered, and how many it missed. A number that
    /// says whether the cache is worth its memory, measured rather than assumed.
    pub expand_hits: std::sync::atomic::AtomicU64,
    pub expand_misses: std::sync::atomic::AtomicU64,
}

impl Clone for Env {
    /// A clone starts with an empty cache: the copy may have definitions added to it,
    /// and an expansion kept from before the addition is an answer about an
    /// environment the copy no longer is.
    fn clone(&self) -> Env {
        Env {
            defs: self.defs.clone(),
            zero_is_nat: self.zero_is_nat,
            layer: self.layer,
            conds: self.conds.clone(),
            expand_cache: std::sync::Mutex::new(std::collections::HashMap::new()),
            expand_hits: std::sync::atomic::AtomicU64::new(0),
            expand_misses: std::sync::atomic::AtomicU64::new(0),
        }
    }
}

impl Env {
    /// Put a function in the one table.
    pub fn insert_fn(&mut self, name: String, def: FnDef) {
        self.defs.insert(name, Def::Fn(def));
    }

    /// Put a relation in the one table.
    pub fn insert_prop(&mut self, name: String, def: PropDef) {
        self.defs.insert(name, Def::Prop(def));
    }

    /// Put a symbol with no body in the one table, at the arity it is applied at.
    pub fn insert_opaque(&mut self, name: String, arity: usize) {
        self.defs.insert(name, Def::Opaque(arity));
    }

    /// Put a predicate with no body in the one table.
    pub fn insert_opaque_pred(&mut self, name: String) {
        self.defs.insert(name, Def::OpaquePred);
    }

    /// The function face of a name, if it has one.
    pub fn fn_def(&self, name: &str) -> Option<&FnDef> {
        match self.defs.get(name) {
            Some(Def::Fn(def)) => Some(def),
            _ => None,
        }
    }

    /// The relation face of a name, if it has one.
    pub fn prop_def(&self, name: &str) -> Option<&PropDef> {
        match self.defs.get(name) {
            Some(Def::Prop(def)) => Some(def),
            _ => None,
        }
    }

    /// The arity of a symbol with no body, if that is what this name is.
    pub fn opaque_arity(&self, name: &str) -> Option<usize> {
        match self.defs.get(name) {
            Some(Def::Opaque(arity)) => Some(*arity),
            _ => None,
        }
    }

    /// Whether this name is a predicate with no body.
    pub fn is_opaque_pred(&self, name: &str) -> bool {
        matches!(self.defs.get(name), Some(Def::OpaquePred))
    }

    /// The functions in the table, in key order: what `rule_index` counts.
    pub fn fns(&self) -> impl Iterator<Item = (&String, &FnDef)> {
        self.defs.iter().filter_map(|(name, def)| match def {
            Def::Fn(function) => Some((name, function)),
            _ => None,
        })
    }

    /// Where a function's rule sits in the table, as the index a cell's header carries.
    ///
    /// The table is `fns`, a `BTreeMap`, so the index is the key's position in key order:
    /// the same number for the same set of names on every machine and in every build, which
    /// is what a header written into a cell needs. It is a `u16` because the header is
    /// twelve bytes; the table is nowhere near sixty five thousand rules, and the bound is
    /// stated here so that a table that grew past it would refuse rather than wrap.
    pub fn rule_index(&self, name: &str) -> Option<u16> {
        let at = self.fns().position(|(key, _)| key.as_str() == name)?;
        u16::try_from(at).ok()
    }

    /// The rule at an index, which is the other half of the same number.
    pub fn rule_at(&self, index: u16) -> Option<(&str, &FnDef)> {
        self.fns()
            .nth(index as usize)
            .map(|(name, function)| (name.as_str(), function))
    }

    /// `zero`, `+`, `*`, `^`, `min` and `<=`, which is every arithmetic name the old
    /// kernel spent eighteen axioms on, plus the tropical sum.
    pub fn nat() -> Env {
        let mut env = Env { zero_is_nat: true, ..Default::default() };
        // The uninterpreted symbols a surface theory is written with: a predicate
        // for the carrier and one for the completeness schema, and the two
        // operations a field needs and this term language has no node for. They are
        // atoms: no rule produces one, and nothing reduces them.
        env.insert_opaque_pred("R".to_string());
        env.insert_opaque_pred("P".to_string());
        env.insert_opaque_pred("LtR".to_string());
        env.insert_opaque_pred("LeR".to_string());
        env.insert_opaque("neg".to_string(), 1);
        env.insert_opaque("inv".to_string(), 1);
        env.insert_opaque("addR".to_string(), 2);
        env.insert_opaque("mulR".to_string(), 2);
        env.insert_fn(
            "add".to_string(),
            FnDef {
                params: vec!["m".into(), "n".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::var("n") },
                    Clause {
                        pats: vec![Pat::succ("k"), Pat::Bind("n".into())],
                        body: Term::succ(Term::add(Term::var("k"), Term::var("n"))),
                    },
                    // The second argument, so that `m + S n` reduces as well. A
                    // definition that unfolds in one argument and not the other is
                    // not addition: every successor that has to pass through `+`
                    // would stay stuck, and `identity` would see a symbol where the
                    // number is.
                    Clause {
                        pats: vec![Pat::Bind("m".into()), Pat::succ("k")],
                        body: Term::succ(Term::add(Term::var("m"), Term::var("k"))),
                    },
                    // The other half of the same axiom: `m + 0 = m`. Without it
                    // `m + 0` is stuck on the variable, so `p + 1` reduces to
                    // `S (p + 0)` and never reaches `S p`, and every law with a
                    // variable on one side and a numeral on the other is refused
                    // by `identity`. The three clauses above are confluent with
                    // this one - the two overlaps, `add(0, S k)` and
                    // `add(S k, 0)`, agree on both paths - and the four together
                    // still terminate under lexicographic (first argument, second
                    // argument).
                    Clause { pats: vec![Pat::Bind("m".into()), Pat::Zero], body: Term::var("m") },
                ],
            },
        );
        env.insert_fn(
            "mul".to_string(),
            FnDef {
                params: vec!["m".into(), "n".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::zero() },
                    Clause {
                        pats: vec![Pat::succ("k"), Pat::Bind("n".into())],
                        body: Term::add(Term::mul(Term::var("k"), Term::var("n")), Term::var("n")),
                    },
                    // The second argument, for the same reason: `m * S n` is
                    // `m * n + m`, and without this clause the term stays stuck.
                    Clause {
                        pats: vec![Pat::Bind("m".into()), Pat::succ("k")],
                        body: Term::add(Term::mul(Term::var("m"), Term::var("k")), Term::var("m")),
                    },
                    // `m * 0 = 0`, for the reason `add` needs `m + 0 = m`: the
                    // recursion is on the first argument, so `0 * n` is the base
                    // case and a variable times zero has no clause to reach.
                    // `identity` does not see this one today - it reads `mul`
                    // symbolically through `poly_of` instead of reducing it - so
                    // the hole is invisible until something normalises a product.
                    Clause { pats: vec![Pat::Bind("m".into()), Pat::Zero], body: Term::zero() },
                ],
            },
        );
        env.insert_fn(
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
                        pats: vec![Pat::Bind("a".into()), Pat::succ("k")],
                        body: Term::mul(Term::pow(Term::var("a"), Term::var("k")), Term::var("a")),
                    },
                ],
            },
        );
        // `prod`: the product of a range, the factorial's own function. It is a
        // clause table for the reason `pow` is one and `SumOf` is not: a product
        // has no closed form to write as one proposition, so the only honest
        // definition is the recursion. `prod(a, n)` is `a * (a+1) * ... * (a+n-1)`
        // - n factors, the empty product one - and `Fact(n, s)` is `s = prod(1, n)`.
        // THE COUNT DIFFERS FROM `SumOf` ON PURPOSE: `SumOf(a, n, s)` sums n+1
        // terms and this multiplies n, because the factorial needs n and the term
        // language has no truncated subtraction to write `n-1` with.
        env.insert_fn(
            "prod".to_string(),
            FnDef {
                params: vec!["a".into(), "n".into()],
                rec: 1,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::Zero],
                        body: Term::lit(1),
                    },
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::succ("k")],
                        body: Term::mul(
                            Term::call("prod", vec![Term::var("a"), Term::var("k")]),
                            Term::add(Term::var("a"), Term::var("k")),
                        ),
                    },
                ],
            },
        );
        // `sum`: a sum over a range with the summand as an argument. This is the
        // one place the term language's `Lam` earns its keep in the base
        // environment: the summand is a function, so it is passed as a term and
        // applied in the clause, and `normalize` betas it. `SumOf` is the same sum
        // for an arithmetic progression, written as one closed form; this is the
        // general one, and it costs a table instead of a formula for the same
        // reason `prod` does - a sum over an arbitrary summand has no closed form.
        // `sum(f, 0)` is zero, the empty sum, and the successor clause adds the
        // term at `k` so that `sum(f, n)` is `f(0) + ... + f(n-1)`.
        //
        // THE CHECKER AND THIS TABLE DISAGREE, and the disagreement is recorded
        // here rather than fixed: the successor clause applies a variable, so
        // normalising `sum(f, ...)` at a variable `f` produces a variable-headed
        // application, and the checker refuses that shape in a goal - `forall f.
        // f(0) = f(0)` refuses with `Unknown("f")` - so the guard is on goals and
        // not on clause bodies, and every law about `sum` is per-summand with the
        // lambda written out and its parameters moved inside it.
        env.insert_fn(
            "sum".to_string(),
            FnDef {
                params: vec!["f".into(), "n".into()],
                rec: 1,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("f".into()), Pat::Zero],
                        body: Term::zero(),
                    },
                    Clause {
                        pats: vec![Pat::Bind("f".into()), Pat::succ("k")],
                        body: Term::add(
                            Term::call("sum", vec![Term::var("f"), Term::var("k")]),
                            Term::App(Box::new(Term::var("f")), vec![Term::var("k")]),
                        ),
                    },
                ],
            },
        );
        // `sumR`: `sum`'s clauses with the addition replaced by the opaque `addR`.
        // The real line's addition is a symbol the kernel has no clause for, so a
        // sum over it unfolds into `addR` calls and stops there - the empty sum is
        // still zero, and the successor clause still adds the term at `k`.
        env.insert_fn(
            "sumR".to_string(),
            FnDef {
                params: vec!["f".into(), "n".into()],
                rec: 1,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("f".into()), Pat::Zero],
                        body: Term::zero(),
                    },
                    Clause {
                        pats: vec![Pat::Bind("f".into()), Pat::succ("k")],
                        body: Term::call(
                            "addR",
                            vec![
                                Term::call("sumR", vec![Term::var("f"), Term::var("k")]),
                                Term::App(Box::new(Term::var("f")), vec![Term::var("k")]),
                            ],
                        ),
                    },
                ],
            },
        );
        // `nmul`: the repeated addition `c + c + ... + c`, `k` times, over `addR`.
        env.insert_fn(
            "nmul".to_string(),
            FnDef {
                params: vec!["k".into(), "c".into()],
                rec: 0,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Zero, Pat::Bind("c".into())],
                        body: Term::zero(),
                    },
                    Clause {
                        pats: vec![Pat::succ("k"), Pat::Bind("c".into())],
                        body: Term::call(
                            "addR",
                            vec![
                                Term::call("nmul", vec![Term::var("k"), Term::var("c")]),
                                Term::var("c"),
                            ],
                        ),
                    },
                ],
            },
        );
        // `iterate`: `f` applied `k` times to `x`. The empty iterate is `x`, and
        // the successor clause applies `f` once more, so `iterate(f, k, x)` is
        // `f^k(x)`.
        //
        // A DYNAMICAL SYSTEM NEEDS THIS TO STATE ITS OWN LAWS. "The orbit comes
        // back" is `iterate(f, k, x) = x`, and without this table that sentence
        // has no spelling: the alternative is a pigeonhole on values, which
        // proves a step towards the claim rather than the claim. Recursion is on
        // `k`, and the function rides along untouched.
        env.insert_fn(
            "iterate".to_string(),
            FnDef {
                params: vec!["f".into(), "k".into(), "x".into()],
                rec: 1,
                clauses: vec![
                    Clause {
                        pats: vec![
                            Pat::Bind("f".into()),
                            Pat::Zero,
                            Pat::Bind("x".into()),
                        ],
                        body: Term::var("x"),
                    },
                    Clause {
                        pats: vec![
                            Pat::Bind("f".into()),
                            Pat::succ("k"),
                            Pat::Bind("x".into()),
                        ],
                        body: Term::App(
                            Box::new(Term::var("f")),
                            vec![Term::call(
                                "iterate",
                                vec![Term::var("f"), Term::var("k"), Term::var("x")],
                            )],
                        ),
                    },
                ],
            },
        );
        // `prodf`: the product of a function over a range, `f(0) * ... * f(n-1)`.
        //
        // `prod(a, n)` multiplies a START and increments it; this multiplies a
        // FUNCTION, which is what a reindexing needs: a permuted product is not a
        // range product, so without this table the statement "a product is
        // unchanged when its indices are permuted" has no spelling at all -
        // measured, `prod(\x. x + 1, 3)` reads the binder as a VALUE and answers
        // `2*L + 3*L*L + L*L*L`, while `sum(\x. x + 1, 3)` applies it and answers 6.
        //
        // The clauses are `sum`'s with the addition replaced by the product, and
        // the empty product is one for the same reason the empty sum is zero.
        // THE SAME LIMIT AS `sum` APPLIES: normalising this at a variable `f`
        // produces a variable-headed application, which the checker refuses in a
        // goal, so a law about it is per-function with the lambda written out.
        env.insert_fn(
            "prodf".to_string(),
            FnDef {
                params: vec!["f".into(), "n".into()],
                rec: 1,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("f".into()), Pat::Zero],
                        body: Term::lit(1),
                    },
                    Clause {
                        pats: vec![Pat::Bind("f".into()), Pat::succ("k")],
                        body: Term::mul(
                            Term::call("prodf", vec![Term::var("f"), Term::var("k")]),
                            Term::App(Box::new(Term::var("f")), vec![Term::var("k")]),
                        ),
                    },
                ],
            },
        );
        // `min`: the tropical algebra's sum, and a function rather than notation
        // because the term language has no branching term - a `defs` row names a
        // term, and no term chooses between two arguments.
        //
        // The third clause is the one the proofs turn on: `min(S a, S b)` answers
        // `S(min(a, b))` for ANY two successors, so the minimum of two symbolic
        // numbers unfolds and an induction over both arguments sees the successor
        // of a smaller minimum instead of a stuck application. The fourth clause is
        // `m + 0`'s counterpart: a variable against zero matches no successor on
        // either side.
        //
        // What it costs: no rule. `min` is a clause table like `add` and `mul`, so
        // the twenty-four stay twenty-four. What it changes: nothing that was
        // already in the library - measured over the whole of `library.proofs`, every
        // entry closes at the step count it closed at before this table existed,
        // because none of them mentions the name.
        env.insert_fn(
            "min".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::zero() },
                    Clause { pats: vec![Pat::succ("k"), Pat::Zero], body: Term::zero() },
                    Clause {
                        pats: vec![Pat::succ("k"), Pat::succ("j")],
                        body: Term::succ(Term::call("min", vec![Term::var("k"), Term::var("j")])),
                    },
                ],
            },
        );
        // `fact`: the factorial, a clause table like `min` and no rule.
        //
        // `fact(0)` is one and `fact(S k)` is `S(k) * fact(k)`, which is the
        // recursion the surface cannot write itself: a product over a range
        // (`prod`) multiplies a start and increments it, and a factorial is the
        // product of the values, so without this table the statement `fact(4) = 24`
        // has no spelling at all. The twenty-four rules stay twenty-four: this is a
        // definition the reducer already knows how to unfold, exactly as `min` is.
        env.insert_fn(
            "fact".to_string(),
            FnDef {
                params: vec!["n".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Zero], body: Term::lit(1) },
                    Clause {
                        pats: vec![Pat::succ("k")],
                        body: Term::mul(
                            Term::succ(Term::var("k")),
                            Term::call("fact", vec![Term::var("k")]),
                        ),
                    },
                ],
            },
        );
        // `binom(n, k)`: the binomial coefficients by addition alone. Pascal's rule is
        // the definition, so nothing is ever divided by 2 (or by anything). The second
        // clause states `k > n` as zero so the term does not get stuck at the boundary;
        // every coefficient on the diagonal `k <= n` is reached without it.
        env.insert_fn(
            "binom".to_string(),
            FnDef {
                params: vec!["n".into(), "k".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Bind("n".into()), Pat::Zero], body: Term::lit(1) },
                    Clause { pats: vec![Pat::Zero, Pat::succ("k")], body: Term::zero() },
                    Clause {
                        pats: vec![Pat::succ("n"), Pat::succ("k")],
                        body: Term::add(
                            Term::call(
                                "binom",
                                vec![Term::var("n"), Term::succ(Term::var("k"))],
                            ),
                            Term::call("binom", vec![Term::var("n"), Term::var("k")]),
                        ),
                    },
                ],
            },
        );
        // The truncation, as a definition and not a rule: `dm1` and `dm2` are the
        // second and third channels of the product `(a,b,c)(d,e,f)`, and the third
        // keeps only `af + be + cd`. The coefficient that `eps^3 = 0` deletes is
        // `bf`, and it is absent from the clause body - that absence is the whole
        // of the nilpotence, with nothing added to the kernel's rule lists.
        env.insert_fn(
            "dm1".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into(), "f".into()],
                rec: 0,
                clauses: vec![Clause {
                    pats: vec![
                        Pat::Bind("a".into()),
                        Pat::Bind("b".into()),
                        Pat::Bind("c".into()),
                        Pat::Bind("d".into()),
                        Pat::Bind("e".into()),
                        Pat::Bind("f".into()),
                    ],
                    body: Term::add(
                        Term::mul(Term::var("a"), Term::var("e")),
                        Term::mul(Term::var("b"), Term::var("d")),
                    ),
                }],
            },
        );
        // The sum of two jets, the same way: `da1` and `da2` are the second and third
        // channels of `(a,b,c) + (d,e,f)`, and both are additions. The embedding
        // `n |-> (n,0,0)` is a homomorphism for this operation because the two clauses
        // give `0 + 0`, which is what the third channel of `(n+m,0,0)` is.
        env.insert_fn(
            "da1".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into(), "f".into()],
                rec: 0,
                clauses: vec![Clause {
                    pats: vec![
                        Pat::Bind("a".into()),
                        Pat::Bind("b".into()),
                        Pat::Bind("c".into()),
                        Pat::Bind("d".into()),
                        Pat::Bind("e".into()),
                        Pat::Bind("f".into()),
                    ],
                    body: Term::add(Term::var("b"), Term::var("e")),
                }],
            },
        );
        env.insert_fn(
            "da2".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into(), "f".into()],
                rec: 0,
                clauses: vec![Clause {
                    pats: vec![
                        Pat::Bind("a".into()),
                        Pat::Bind("b".into()),
                        Pat::Bind("c".into()),
                        Pat::Bind("d".into()),
                        Pat::Bind("e".into()),
                        Pat::Bind("f".into()),
                    ],
                    body: Term::add(Term::var("c"), Term::var("f")),
                }],
            },
        );
        env.insert_fn(
            "dm2".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into(), "f".into()],
                rec: 0,
                clauses: vec![Clause {
                    pats: vec![
                        Pat::Bind("a".into()),
                        Pat::Bind("b".into()),
                        Pat::Bind("c".into()),
                        Pat::Bind("d".into()),
                        Pat::Bind("e".into()),
                        Pat::Bind("f".into()),
                    ],
                    body: Term::add(
                        Term::add(
                            Term::mul(Term::var("a"), Term::var("f")),
                            Term::mul(Term::var("b"), Term::var("e")),
                        ),
                        Term::mul(Term::var("c"), Term::var("d")),
                    ),
                }],
            },
        );
        // `dp0`, `dp1`, `dp2`: the three channels of `(a,b,c)^n`, each a plain natural.
        // The power is the repeated product under `dm1`/`dm2`, so the law of the power
        // is the product law and nothing else. `dp1` and `dp2` step to `dm1`/`dm2` of
        // the previous channel values against `(a,b,c)` itself, which is where the
        // truncation enters: the deleted `bf` term would be `dp1 * b`, and it is not
        // written.
        for (name, base, second) in [
            ("dp0", Term::lit(1), false),
            ("dp1", Term::zero(), true),
            ("dp2", Term::zero(), true),
        ] {
            let step = match name {
                "dp0" => Term::mul(
                    Term::call("dp0", vec![Term::var("a"), Term::var("b"), Term::var("c"), Term::var("k")]),
                    Term::var("a"),
                ),
                "dp1" => Term::call(
                    "dm1",
                    vec![
                        Term::call("dp0", vec![Term::var("a"), Term::var("b"), Term::var("c"), Term::var("k")]),
                        Term::call("dp1", vec![Term::var("a"), Term::var("b"), Term::var("c"), Term::var("k")]),
                        Term::call("dp2", vec![Term::var("a"), Term::var("b"), Term::var("c"), Term::var("k")]),
                        Term::var("a"),
                        Term::var("b"),
                        Term::var("c"),
                    ],
                ),
                _ => Term::call(
                    "dm2",
                    vec![
                        Term::call("dp0", vec![Term::var("a"), Term::var("b"), Term::var("c"), Term::var("k")]),
                        Term::call("dp1", vec![Term::var("a"), Term::var("b"), Term::var("c"), Term::var("k")]),
                        Term::call("dp2", vec![Term::var("a"), Term::var("b"), Term::var("c"), Term::var("k")]),
                        Term::var("a"),
                        Term::var("b"),
                        Term::var("c"),
                    ],
                ),
            };
            let _ = second;
            env.insert_fn(
                name.to_string(),
                FnDef {
                    params: vec!["a".into(), "b".into(), "c".into(), "n".into()],
                    rec: 3,
                    clauses: vec![
                        Clause {
                            pats: vec![
                                Pat::Bind("a".into()),
                                Pat::Bind("b".into()),
                                Pat::Bind("c".into()),
                                Pat::Zero,
                            ],
                            body: base,
                        },
                        Clause {
                            pats: vec![
                                Pat::Bind("a".into()),
                                Pat::Bind("b".into()),
                                Pat::Bind("c".into()),
                                Pat::succ("k"),
                            ],
                            body: step,
                        },
                    ],
                },
            );
        }
        // `dbl7`, `dbl8`, `dbl9`: doubling on `Z/m`, one clause table per modulus,
        // and no rule.
        //
        // WHY ONE TABLE PER MODULUS AND NOT ONE `dbl(x, m)`. The wrap is a
        // comparison, and a clause decides a comparison in exactly one place: its
        // condition, which is decided on numerals. A conditional remainder is in the
        // test environment and not in this one for the reason recorded there - at a
        // free variable the condition is undecided, the unconditional clause answers,
        // and the recursion has no bottom. A table whose clauses are patterns alone
        // cannot diverge: on a variable it is stuck, which is what every other table
        // here does. So the modulus is written into the patterns, one numeral per
        // state, and a law about the map is a law at one modulus.
        //
        // The first clause is what makes the table total: `SuccN(m, k)` sends a
        // numeral past the modulus back to `dbl(k)`, so `dbl9(20)` is `dbl9(2)` and
        // the map is defined on every numeral rather than only on the states. The
        // clauses after it are one per state, and each is `Pat::exactly(i)` and not
        // `SuccN(i, k)`: a pattern matches at least as deep as it is written, so
        // `SuccN(1, k)` would take every successor and answer a constant at a
        // variable, which is the shape that let `mod2` prove a false equation.
        for (name, m) in [("dbl7", 7u128), ("dbl8", 8), ("dbl9", 9)] {
            let mut clauses = vec![Clause {
                pats: vec![Pat::SuccN(m as usize, "k".into())],
                body: Term::call(name, vec![Term::var("k")]),
            }];
            for i in (1..m).rev() {
                clauses.push(Clause {
                    pats: vec![Pat::exactly(i as usize)],
                    body: Term::lit(2 * i % m),
                });
            }
            clauses.push(Clause { pats: vec![Pat::Zero], body: Term::zero() });
            env.insert_fn(
                name.to_string(),
                FnDef { params: vec!["x".into()], rec: 0, clauses },
            );
        }
        // `tail8` and `tail9`: how many doublings a state needs before it reaches a
        // cycle, one numeral per state, as a clause table of the same shape.
        //
        // A MEASURE IS A FUNCTION OR IT IS NOTHING. "The sum of the tail lengths" has
        // no spelling unless the tail length is a term, and the tail length is the
        // least `k` with `iterate(dbl, k, x)` on a cycle - a least element, which this
        // surface cannot name. So the table is the measurement, one numeral per state,
        // and the rows that use it say what each value is: the orbit entries below
        // show every state reaching 0 in exactly the number of steps its row records.
        // A table of constants is the one place a number is not derived, and the
        // reason is that the definition of the number is a minimisation.
        //
        // At 8 the map is not a permutation and the tails are not all zero - that is
        // the only modulus here with a tail at all, and it is what the measure is for.
        // At 9 and at 7 every state is on a cycle and every entry is zero.
        for (name, m, tails) in [
            ("tail8", 8u128, vec![0u128, 3, 2, 3, 1, 3, 2, 3]),
            ("tail9", 9, vec![0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ] {
            let mut clauses = vec![Clause {
                pats: vec![Pat::SuccN(m as usize, "k".into())],
                body: Term::call(name, vec![Term::var("k")]),
            }];
            for i in (1..m).rev() {
                clauses.push(Clause {
                    pats: vec![Pat::exactly(i as usize)],
                    body: Term::lit(tails[i as usize]),
                });
            }
            clauses.push(Clause { pats: vec![Pat::Zero], body: Term::lit(tails[0]) });
            env.insert_fn(
                name.to_string(),
                FnDef { params: vec!["x".into()], rec: 0, clauses },
            );
        }
        // `mod2`, and the four logic gates on it: `and2`, `xor2`, `not2`, `or2`.
        //
        // A GATE IS NOT A BOOLEAN CONNECTIVE HERE, IT IS A NUMBER. The surface has one
        // carrier, the naturals, so a gate on `{0,1}` is a term that happens to land
        // in `{0,1}` when its arguments do. `and2` is the product, which needs no
        // reduction: a product of two elements of `{0,1}` is one of them. The other
        // three need the sum to come back under two, and that is `mod2` - the table
        // at the divisor two, three clauses and no rule.
        //
        // WHY THE REDUCTION IS A TABLE AND NOT A CONDITION: the same reason the
        // doubling map is, and it is recorded at `divmod_env` - a clause whose
        // condition is decided on numerals only diverges on an open term. A table of
        // patterns is stuck on a variable and total on a numeral, which is what a
        // law stated at the four points of `{0,1}^2` needs.
        env.insert_fn(
            "mod2".to_string(),
            FnDef {
                params: vec!["n".into()],
                rec: 0,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::SuccN(2, "k".into())],
                        body: Term::call("mod2", vec![Term::var("k")]),
                    },
                    Clause { pats: vec![Pat::exactly(1)], body: Term::lit(1) },
                    Clause { pats: vec![Pat::Zero], body: Term::zero() },
                ],
            },
        );
        // `mod(a, S(b))`: THE REMAINDER AT A DIVISOR THAT IS A SUCCESSOR, and a
        // partial function by construction. `mod(a, 0)` has no clause and is stuck,
        // because a remainder on zero is not a number and a definition that invented
        // one would be a convention pretending to be arithmetic.
        //
        // THE CONDITION IS THE COMPARISON AND IT IS THE ONLY WAY TO SAY IT: `a < S(b)`
        // is decided on numerals, and at a variable it is UNDECIDED, so the call is
        // stuck there rather than answering with the clause below. That is what makes
        // `mod(x, y)` a term and not a guess.
        //
        // WHAT IT COSTS: a stuck term is a term with no value, so `mod` is a numeral
        // calculator. `mod(a, 3)` at a variable dividend does not reduce and nothing
        // about it follows by reduction - the statements that hold for every `a` are
        // stated with `DivMod`, which is a conjunction and not a call.
        env.insert_fn(
            "mod".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into()],
                rec: 0,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::succ("b")],
                        body: Term::var("a"),
                    },
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::succ("b")],
                        body: Term::call(
                            "mod",
                            vec![
                                Term::Sub(
                                    Box::new(Term::var("a")),
                                    Box::new(Term::succ(Term::var("b"))),
                                ),
                                Term::succ(Term::var("b")),
                            ],
                        ),
                    },
                ],
            },
        );
        env.conds.insert(
            ("mod".to_string(), 0),
            Cond::Lt(Term::var("a"), Term::succ(Term::var("b"))),
        );
        env.check_clause_conditions("mod")
            .expect("the second clause is unconditional and carries the same patterns");
        // The four gates: one clause each, all binds, no recursion. `xor2` and `not2`
        // are the sum under two, `or2` is the sum plus the product under two - the
        // absorption `x + y + x*y` that makes `or` agree with `and` and `xor` at
        // every point of `{0,1}^2` and not with either alone.
        for (name, params, body) in [
            (
                "and2",
                vec!["x".to_string(), "y".to_string()],
                Term::mul(Term::var("x"), Term::var("y")),
            ),
            (
                "xor2",
                vec!["x".to_string(), "y".to_string()],
                Term::call("mod2", vec![Term::add(Term::var("x"), Term::var("y"))]),
            ),
            (
                "not2",
                vec!["x".to_string()],
                Term::call(
                    "mod2",
                    vec![Term::add(Term::lit(1), Term::var("x"))],
                ),
            ),
            (
                "or2",
                vec!["x".to_string(), "y".to_string()],
                Term::call(
                    "mod2",
                    vec![Term::add(
                        Term::add(Term::var("x"), Term::var("y")),
                        Term::mul(Term::var("x"), Term::var("y")),
                    )],
                ),
            ),
        ] {
            let pats = params.iter().map(|p| Pat::Bind(p.clone())).collect();
            env.insert_fn(
                name.to_string(),
                FnDef { params, rec: 0, clauses: vec![Clause { pats, body }] },
            );
        }
        env.insert_prop(
            "le".to_string(),
            PropDef {
                params: vec!["a".into(), "b".into()],
                body: Prop::Exists(intern("k"),
                    Box::new(Prop::Eq(
                        Term::add(Term::var("a"), Term::var("k")),
                        Term::var("b"),
                    )),
                ),
            },
        );
        env
    }

    /// The naturals with the layer on: `quot`, `lift` and the two rules.
    ///
    /// `quot(a)` is the class of `a` and `lift(f, a)` is the function `f` read on
    /// the class of `a`. Both are symbols with no clause, which is what makes them
    /// values the kernel can compare and cannot unfold: the only thing that says
    /// anything about them is a rule in `LAYER`.
    pub fn nat_with_layer() -> Env {
        let mut env = Env::nat();
        env.layer = true;
        for (name, arity) in [("quot", 1usize), ("lift", 2usize)] {
            env.insert_fn(
                name.to_string(),
                FnDef {
                    params: (0..arity).map(|i| format!("a{i}")).collect(),
                    rec: 0,
                    clauses: Vec::new(),
                },
            );
        }
        env
    }

    /// `a <= b`, the way a statement writes it.
    pub fn le(a: Term, b: Term) -> Prop {
        Prop::Call(intern("le"), vec![a, b])
    }

    fn arity(&self, name: &str) -> Option<usize> {
        if let Some(f) = self.fn_def(name) {
            return Some(f.params.len());
        }
        if let Some(p) = self.prop_def(name) {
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

/// What a spent `FUEL` budget says. The number is written out rather than
/// interpolated: these sites are all inside the reducer's recursion, and a
/// `format!` there overflows the stack a test harness gives a test - measured,
/// `a_goal_whose_unfolding_is_too_deep_stops_instead_of_aborting` aborts with
/// `fatal runtime error: stack overflow` on `format!` and passes on this. The
/// test below keeps the sentence and `FUEL` from drifting apart.
const REDUCTION_BUDGET: &str = "identity: the reduction ran past its 200000-step budget";

/// What one `normal` pass has already computed, so a shared subterm is reduced
/// once instead of once per place it appears.
///
/// Two tables and not one: `whnf` and `nf` answer different questions about the
/// same term, and a head normal form read as a full normal form would be wrong.
///
/// Both are hash lookups. The head table was a linear scan, and a scan compares the
/// whole key once per stored entry: `prodf_permuted_six` normalises a term of 2,419
/// nodes in 11,641 reductions and spent 84 microseconds on each of them, nearly all
/// of it in that comparison. `normal_get` below is the same fix, made earlier and
/// for the same reason. The memo's contents and the answers are unchanged - a key
/// that is there returns the value it holds, and one that is not is inserted once.
struct Memo {
    heads: std::collections::HashMap<Term, Term>,
    normals: std::collections::HashMap<Term, Term>,
    /// How deep the normaliser is inside the term it is reducing right now.
    ///
    /// `FUEL` bounds the reductions and says nothing about the stack: a definition
    /// that unfolds one step per unit of its argument - `add` on a numeral, which
    /// has no literal fast path once the other argument is a variable - recurses as
    /// deep as the numeral is large. `exists k. 19683 + k = 279841` aborted the
    /// process on an 8 MB stack before this counter existed: a stack overflow kills
    /// the run instead of refusing a goal, which is the one failure a checker may not
    /// have. The deepest reduction in the library is 218, so the bound below is
    /// above every proof the tree carries and below what the stack can hold.
    depth: usize,
    /// The same count for `whnf`, which is where the unfolding actually recurses: a
    /// clause body is reduced before it is returned, so `add` on a numeral of n goes
    /// n frames deep without ever returning to `nf`, and a bound in `nf` alone never
    /// sees it. Measured on the same 245 entries.
    head_depth: usize,
}

/// How deep the normaliser may go before it refuses.
///
/// Measured, not chosen: every one of the 245 library entries was run through the
/// normaliser with the depth counted, and the deepest is 218 (`xs_append_nil`, a
/// two-binder append). 512 is that with room to grow and still inside an 8 MB
/// stack in a debug build, where a frame costs about four kilobytes.
const DEPTH_FUEL: usize = 512;

impl Memo {
    fn new() -> Memo {
        Memo {
            heads: std::collections::HashMap::new(),
            normals: std::collections::HashMap::new(),
            depth: 0,
            head_depth: 0,
        }
    }

    fn get(&self, t: &Term) -> Option<Term> {
        self.heads.get(t).cloned()
    }

    fn put(&mut self, t: Term, v: Term) {
        self.heads.entry(t).or_insert(v);
    }

    fn normal_get(&self, t: &Term) -> Option<Term> {
        // A hash lookup, not a scan: the scan compared whole terms - deep Succ
        // towers - once per stored node, which made normalising a numeral cubic
        // in its size. The memo's contents and the answers are unchanged.
        self.normals.get(t).cloned()
    }

    fn normal_put(&mut self, t: Term, v: Term) {
        self.normals.entry(t).or_insert(v);
    }
}

/// A binder and its body, with the binder renamed when a term about to be put
/// under it would be captured.
///
/// Substitution puts a term under a binder, and a replacement that carries a free
/// variable the binder names would change which variable that occurrence is. The
/// new name is the old one with an apostrophe, chosen so that it occurs in neither
/// the body nor any replacement, and the body is then substituted at the old name -
/// which is a renaming and not a computation.
fn avoid_capture<'a>(
    name: &str,
    body: &Term,
    with: impl Iterator<Item = &'a Term>,
) -> (String, Term) {
    let with: Vec<&Term> = with.collect();
    if !with.iter().any(|t| mentions(t, name)) {
        return (name.to_string(), body.clone());
    }
    let mut fresh = format!("{name}'");
    while mentions(body, &fresh) || with.iter().any(|t| mentions(t, &fresh)) {
        fresh.push('\'');
    }
    let renamed = subst_in_term(body, name, &Term::var(&fresh));
    (fresh, renamed)
}

/// `subst_term` under a binder, kept out of its frame.
///
/// `subst_term` runs once per clause reduction, which is once per level of the
/// reducer's own recursion, and `DEPTH_FUEL` is measured against that frame. A
/// binder arm written inline there cost enough stack per level to overflow the
/// test harness's stack on `exists k. 19683 + k = 279841` before the guard could
/// refuse it - the one failure this reducer may not have.
#[inline(never)]
fn subst_under_binder(t: &Term, bind: &BTreeMap<String, Term>) -> Term {
    let Term::Lam(n, a) = t else {
        return t.clone();
    };
    // The binder is bound in its own body: a substitution for it stops here, and a
    // replacement that would capture a variable the body still uses renames the
    // binder first, so substitution never changes the meaning of a term.
    let mut inner = bind.clone();
    inner.remove(n.as_str());
    let (n, a) = avoid_capture(n.as_str(), a, inner.values());
    Term::Lam(intern(&n), Box::new(subst_term(&a, &inner)))
}

pub(crate) fn subst_term(t: &Term, bind: &BTreeMap<String, Term>) -> Term {
    match t {
        Term::Var(n) => bind.get(n.as_str()).cloned().unwrap_or_else(|| t.clone()),
        Term::Lit(_) | Term::Name(_) => t.clone(),
        Term::Succ(a) => Term::Succ(Box::new(subst_term(a, bind))),
        Term::Neg(a) => Term::Neg(Box::new(subst_term(a, bind))),
        Term::Sub(a, b) => Term::Sub(
            Box::new(subst_term(a, bind)),
            Box::new(subst_term(b, bind)),
        ),
        // The binder is bound in its own body: a substitution for it stops here,
        // and a replacement that would capture a variable the body still uses
        // renames the binder first, so substitution never changes the meaning of a
        // term.
        // A body whose binder has no substitution is the common case and is taken
        // without a call: `subst_term` runs once per clause reduction, which is once
        // per level of the reducer's recursion.
        Term::Lam(n, a) if !bind.contains_key(n.as_str()) => {
            Term::Lam(*n, Box::new(subst_term(a, bind)))
        }
        Term::Lam(..) => subst_under_binder(t, bind),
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
            Term::Name(n) => match self.arity(n.as_str()) {
                Some(0) => Ok(()),
                Some(_) => Err(Error::Shape("a name applied at no arguments")),
                None => match self.opaque_arity(n.as_str()) {
                    Some(0) => Ok(()),
                    Some(_) => Err(Error::Shape("a name applied at no arguments")),
                    None => Err(Error::Unknown(n.clone().to_string())),
                },
            },
            Term::Succ(a) => self.check_term(a),
            Term::Neg(a) => self.check_term(a),
            Term::Sub(a, b) => {
                self.check_term(a)?;
                self.check_term(b)
            }
            // A binder binds a variable, and a variable is always a term here: the
            // body is checked as a term and nothing about the binder is looked up.
            Term::Lam(_, a) => self.check_term(a),
            Term::App(f, args) => {
                if let Some(n) = f.head() {
                    // Not a `match` on a shape this walk knows: the arity is a
                    // number, and a mismatch is one refusal.
                    let expected = match self.arity(n) {
                        Some(k) => k,
                        None => match self.opaque_arity(n) {
                            Some(k) => k,
                            None => return Err(Error::Unknown(n.to_string())),
                        },
                    };
                    if expected != args.len() {
                        return Err(Error::Shape("applied at the wrong arity"));
                    }
                } else {
                    // A head that is not a name is not a definition, and `Neg(a)`
                    // applied to arguments is not a term this kernel has: walking
                    // into it would accept `-a(b)` silently.
                    if matches!(f.as_ref(), Term::Neg(_)) {
                        return Err(Error::Shape(
                            "an application whose head is `Neg` is not a term: a sign is not a name to apply",
                        ));
                    }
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
        memo: &mut Memo,
    ) -> Result<Option<BTreeMap<String, Term>>, Error> {
        let mut bind = BTreeMap::new();
        for (pat, arg) in c.pats.iter().zip(args) {
            if !self.match_one(pat, arg, &mut bind, red, memo)? {
                return Ok(None);
            }
        }
        Ok(Some(bind))
    }

    /// One pattern against one argument. `Ok(false)` is "the clause does not
    /// apply", which is not an error: the definition stays stuck, or the next
    /// clause answers.
    fn match_one(
        &self,
        pat: &Pat,
        arg: &Term,
        bind: &mut BTreeMap<String, Term>,
        red: &mut usize,
        memo: &mut Memo,
    ) -> Result<bool, Error> {
        match pat {
                Pat::Bind(n) => {
                    bind.insert(n.clone(), arg.clone());
                }
                Pat::Zero => {
                    let w = self.whnf(arg, red, memo)?;
                    match w {
                        Term::Name(ref n) if n == "zero" => {}
                        Term::Lit(0) => {}
                        // A sign is not a value and no pattern matches it: the
                        // clause does not apply and the definition stays stuck.
                        Term::Neg(_) => return Ok(false),
                        _ => return Ok(false),
                    }
                }
                Pat::SuccN(n, k) => {
                    let mut w = self.whnf(arg, red, memo)?;
                    let mut left = *n;
                    while left > 0 {
                        match w {
                            Term::Succ(inner) => {
                                w = *inner;
                                left -= 1;
                            }
                            Term::Lit(v) if v >= left as u128 && v > 0 => {
                                w = Term::Lit(v - left as u128);
                                left = 0;
                            }
                            // `S(S(...))` is a value and a sign is not one: no pattern
                            // matches a `Neg`, and the definition stays stuck on it.
                            _ => return Ok(false),
                        }
                    }
                    bind.insert(k.clone(), w);
                }
                Pat::Succ(inner) => {
                    let w = self.whnf(arg, red, memo)?;
                    let head = match w {
                        Term::Succ(h) => *h,
                        Term::Lit(n) if n > 0 => Term::Lit(n - 1),
                        // `S(p)` is a value and a sign is not one: no pattern
                        // matches a `Neg`, and the definition stays stuck on it.
                        Term::Neg(_) => return Ok(false),
                        _ => return Ok(false),
                    };
                    if !self.match_one(inner, &head, bind, red, memo)? {
                        return Ok(false);
                    }
                }
            }
        Ok(true)
    }

    /// Reduce the head: a name with a matching clause becomes that clause's body,
    /// and a numeral is already a value.
    ///
    /// The result of every reduction is kept in `memo` and read back when the same
    /// term is asked for again, which is what makes the two clauses of `add` cost
    /// one reduction of the argument instead of two. A hit is charged to the budget
    /// like any other step: `FUEL` is the only thing that bounds a definition that
    /// does not terminate, and a free hit would take that bound away.
    fn whnf(&self, t: &Term, red: &mut usize, memo: &mut Memo) -> Result<Term, Error> {
        if memo.head_depth >= DEPTH_FUEL {
            return Err(Error::Refused(format!(
                "identity: the head reduction nests deeper than {DEPTH_FUEL} steps, so this is \
                 refused rather than run until the stack gives out"
            )));
        }
        memo.head_depth += 1;
        let out = self.whnf_inner(t, red, memo);
        memo.head_depth -= 1;
        out
    }

    /// Beta, as a function of its own so that the reducer's frame stays the size
    /// `DEPTH_FUEL` was measured at.
    ///
    /// `None` when the head is not a binder, which is every call in an environment
    /// without the layer in it.
    #[inline(never)]
    fn beta_step(
        &self,
        n: &str,
        body: &Term,
        args: &[Term],
        red: &mut usize,
        memo: &mut Memo,
    ) -> Result<Term, Error> {
        let mut applied = body.clone();
        for a in args {
            applied = subst_in_term(&applied, n, a);
        }
        *red += 1;
        if *red > FUEL {
            return Err(Error::Refused(REDUCTION_BUDGET.to_string()));
        }
        self.whnf(&applied, red, memo)
    }

    fn whnf_inner(&self, t: &Term, red: &mut usize, memo: &mut Memo) -> Result<Term, Error> {
        // The table is for the expensive case and not for the leaves: a numeral or a
        // name is already a value, and charging a hit on one would make the budget
        // count lookups instead of reductions - measured, that alone took the
        // thirty-monomial statement past sixteen million.
        let cached = matches!(t, Term::App(..));
        if cached {
            if let Some(v) = memo.get(t) {
                *red += 1;
                if *red > FUEL {
                    return Err(Error::Refused(REDUCTION_BUDGET.to_string()));
                }
                return Ok(v);
            }
        }
        if *red > FUEL {
            return Err(Error::Refused(REDUCTION_BUDGET.to_string()));
        }
        let out = match t {
            Term::App(f, args) => {
                let head = self.whnf(f, red, memo)?;
                // Beta: a binder in head position is a function, and applying it is
                // substitution and nothing else. It is a call and not a block here
                // because this is the reducer's own recursion and its frame is what
                // `DEPTH_FUEL` is measured against. An environment with no binder in
                // it pays one comparison and never takes the reduction: `Lam` is the
                // layer's node and no rule in the three lists builds one.
                if let Term::Lam(n, body) = &head {
                    return self.beta_step(n.as_str(), body, args, red, memo);
                }

                // Beta: a binder in head position is a function, and applying it is
                // substitution and nothing else. It is a call and not a block here
                // because this is the reducer's own recursion and its frame is what
                // `DEPTH_FUEL` is measured against: a few locals inlined into
                // `whnf_inner` made `exists k. 19683 + k = 279841` abort on the test
                // harness's stack before the depth guard could refuse it. An
                // environment with no binder in it pays one call and never takes the
                // reduction: `Lam` is the layer's node and no rule in the three lists
                // builds one.

                // The clause body's reduction is the answer for *this* term, so it
                // is taken as a value and cached below rather than returned: a
                // return here would leave every reduced application out of the table,
                // which is what the first cut did and why it measured as no change.
                // A literal fast path: `add` and `mul` on two numerals are their
                // sum and product, and unfolding the Peano recursion to find that
                // out builds a tower one successor deep per unit - a numeral of a
                // few thousand then aborts on the recursive drop, and every numeral
                // costs n reductions instead of one. The recursion's own answer is
                // this literal, so nothing is decided here that the clauses did not
                // already decide; the overflow case falls through to the recursion,
                // which refuses exactly as it did.
                //
                // Guarded on `zero_is_nat`, which only `Env::nat()` sets: a table
                // whose `add` is not Peano addition must not take this path.
                // The two arguments are reduced to head normal form before the
                // path is tried, and that is what the depth bound needs. The
                // clause recursion unfolds `add` once per unit of its first
                // argument, so `add(2275, x)` costs 2275 nested frames and the
                // 512 bound refused `0^6 + 1^6 + ... + 6^6` - a sum the clauses
                // decide - as "nests deeper than 512". Reducing an argument here
                // costs the reduction the clauses would spend anyway (the memo
                // answers the second ask), and the answer is the one the clauses
                // already give. `mul` at a zero first argument is left alone: its
                // first clause answers zero without reading the second argument,
                // so reducing it here would turn a value into a refusal.
                if self.zero_is_nat && args.len() == 2 {
                    if let Some(name) = head.head() {
                        // THE ARGUMENTS ARE REDUCED HERE, AND THE FIRST VERSION OF
                        // THIS PATH DID NOT: it read them as they arrived, so it
                        // fired at the top of a term and never inside a clause
                        // body. A clause body is where `prod` unfolds, which is
                        // why `prod(1,6) = prod(1,6)` refused as "nests deeper
                        // than 512" while the same arithmetic written out -
                        // `mul(prod(1,5), 6) = 720` - closed in one step.
                        //
                        // THE REDUCTION IS BEST-EFFORT. A pair that reduces to two
                        // numerals takes this path; anything else - a variable, a
                        // sign, or a term the depth bound refuses - falls through to
                        // the clauses with the arguments untouched, so no term the
                        // clauses answer is turned into a refusal. That is what makes
                        // it safe to reduce an argument the clauses never read:
                        // `mul(0, x)` still answers zero, because a refused `x`
                        // falls through to the clause that ignores it.
                        if name == "add" || name == "mul" {
                            let a = self.whnf(&args[0], red, memo).ok();
                            let b = self.whnf(&args[1], red, memo).ok();
                            if let (Some(Term::Lit(a)), Some(Term::Lit(b))) = (&a, &b) {
                                let fast = match name {
                                    "add" => a.checked_add(*b),
                                    "mul" => a.checked_mul(*b),
                                    _ => None,
                                };
                                if let Some(v) = fast {
                                    *red += 1;
                                    if *red > FUEL {
                                        return Err(Error::Refused(REDUCTION_BUDGET.to_string()));
                                    }
                                    return Ok(Term::Lit(v));
                                }
                            }
                        }
                    }
                }
                let mut reduced = None;
                if let Some(name) = head.head() {
                    if let Some(def) = self.fn_def(name).cloned() {
                        for (index, c) in def.clauses.iter().enumerate() {
                            if let Some(bind) = self.matches(c, args, red, memo)? {
                                // A condition is decided after the patterns are
                                // bound and before the body is used. FALSE falls
                                // through to the next clause; UNDECIDED does not,
                                // because a clause that might apply is not a clause
                                // that does not: the call is stuck and stays a call.
                                // Falling through on undecided made the table a
                                // guess - `f(k) = if k = 0 then 1 else 2` answered
                                // `2` at a variable, and the kernel proved
                                // `forall k. f(k) = 2`, which is false at `k = 0`.
                                if let Some(cond) = self.conds.get(&(name.to_string(), index)) {
                                    match self.cond_decided(cond, &bind, red, memo)? {
                                        Decided::Holds => {}
                                        Decided::Fails => continue,
                                        Decided::Undecided => break,
                                    }
                                }
                                *red += 1;
                                let body = subst_term(&c.body, &bind);
                                reduced = Some(self.whnf(&body, red, memo)?);
                                break;
                            }
                        }
                    }
                }
                match reduced {
                    Some(v) => Ok(v),
                    // No clause matches: the call is stuck on a variable and stays a
                    // call. A stuck term is a normal form, not an error.
                    None => Ok(Term::App(Box::new(head), args.clone())),
                }
            }
            Term::Succ(a) => Ok(Term::Succ(Box::new(self.whnf(a, red, memo)?))),
            // A sign reduces its own inner term and nothing else. The two signs of
            // a double negation are folded away - `-(-a)` is `a`, and keeping both
            // spellings would leave a normal form that says nothing - and a
            // negated numeral stays as it is, because `Lit` is never negative.
            Term::Neg(a) => Ok(match self.whnf(a, red, memo)? {
                Term::Neg(inner) => *inner,
                other => Term::Neg(Box::new(other)),
            }),
            Term::Name(n) if self.zero_is_nat && n == "zero" => Ok(Term::Lit(0)),
            other => {
                sigha_base::law!(catchall);
                Ok(other.clone())
            }
        }?;
        if cached {
            memo.put(t.clone(), out.clone());
        }
        Ok(out)
    }

    /// What a clause's condition says at the bindings its patterns made.
    ///
    /// Decided on numerals: both sides are substituted and reduced, and only two
    /// numerals answer. Anything else - a variable that did not reduce, a call that
    /// stayed stuck - is `Undecided`, and that is a third answer and not a `false`:
    /// a clause whose condition cannot be decided might still apply, so the call is
    /// stuck rather than handed to the next clause. Reading `Undecided` as `false`
    /// is what let a conditional table answer at a variable, and the answer it gave
    /// was the fallback the condition was there to rule out.
    fn cond_decided(
        &self,
        cond: &Cond,
        bind: &BTreeMap<String, Term>,
        red: &mut usize,
        memo: &mut Memo,
    ) -> Result<Decided, Error> {
        let decide = |t: &Term, red: &mut usize, memo: &mut Memo| -> Result<Option<u128>, Error> {
            let at = subst_term(t, bind);
            let nf = self.nf(&at, red, memo)?;
            Ok(match nf {
                Term::Lit(n) => Some(n),
                _ => {
                    sigha_base::law!(catchall);
                    None
                }
            })
        };
        match cond {
            Cond::Eq(a, b) => match (decide(a, red, memo)?, decide(b, red, memo)?) {
                (Some(p), Some(q)) => Ok(if p == q { Decided::Holds } else { Decided::Fails }),
                _ => Ok(Decided::Undecided),
            },
            Cond::Lt(a, b) => match (decide(a, red, memo)?, decide(b, red, memo)?) {
                (Some(p), Some(q)) => Ok(if p < q { Decided::Holds } else { Decided::Fails }),
                _ => Ok(Decided::Undecided),
            },
        }
    }

    /// Refuse a definition whose conditional clause no unconditional clause follows.
    ///
    /// A clause with a condition is only safe when something answers for the case
    /// where the condition fails: otherwise the function is a hole, and a hole in a
    /// definition is a term that stops reducing at an argument where the mathematics
    /// has a value. The check is per function and it is asked when the definition is
    /// put in the environment.
    pub fn check_clause_conditions(&self, name: &str) -> Result<(), Error> {
        let Some(def) = self.fn_def(name) else {
            return Ok(());
        };
        for (index, clause) in def.clauses.iter().enumerate() {
            if !self.conds.contains_key(&(name.to_string(), index)) {
                continue;
            }
            let covered = def.clauses[index + 1..]
                .iter()
                .enumerate()
                .any(|(offset, later)| {
                    later.pats == clause.pats
                        && !self.conds.contains_key(&(name.to_string(), index + 1 + offset))
                });
            if !covered {
                return Err(Error::Refused(format!(
                    "the definition of `{name}` has a condition on clause {} and no clause without one for the same patterns, so it would be a hole",
                    index + 1
                )));
            }
        }
        Ok(())
    }

    /// Full normal form, with numerals folded: `succ (succ 3)` is `5`.
    fn nf(&self, t: &Term, red: &mut usize, memo: &mut Memo) -> Result<Term, Error> {
        if memo.depth >= DEPTH_FUEL {
            return Err(Error::Refused(format!(
                "identity: the term nests deeper than {DEPTH_FUEL} reductions, so this is refused \
                 rather than run until the stack gives out"
            )));
        }
        memo.depth += 1;
        let out = self.nf_inner(t, red, memo);
        memo.depth -= 1;
        out
    }

    fn nf_inner(&self, t: &Term, red: &mut usize, memo: &mut Memo) -> Result<Term, Error> {
        let cached = !matches!(t, Term::Lit(_) | Term::Name(_) | Term::Var(_) | Term::Succ(_));
        if cached {
            if let Some(v) = memo.normal_get(t) {
                *red += 1;
                if *red > FUEL {
                    return Err(Error::Refused(REDUCTION_BUDGET.to_string()));
                }
                return Ok(v);
            }
        }
        let out = self.nf_uncached(t, red, memo)?;
        if cached {
            memo.normal_put(t.clone(), out.clone());
        }
        Ok(out)
    }

    fn nf_uncached(&self, t: &Term, red: &mut usize, memo: &mut Memo) -> Result<Term, Error> {
        let w = self.whnf(t, red, memo)?;
        match w {
            Term::Succ(a) => {
                let inner = self.nf(&a, red, memo)?;
                Ok(match inner {
                    // A numeral that would not fit is refused, never wrapped:
                    // the old kernel's `eval_lit` keeps the same discipline.
                    Term::Lit(n) => match n.checked_add(1) {
                        Some(k) => Term::Lit(k),
                        None => return Err(Error::Shape("identity: the numeral overflows u128")),
                    },
                    other => Term::Succ(Box::new(other)),
                })
            }
            Term::Sub(a, b) => {
                let a = self.nf(&a, red, memo)?;
                let b = self.nf(&b, red, memo)?;
                Ok(sub_normal(&a, &b, red))
            }
            Term::App(f, args) => {
                let f = self.nf(&f, red, memo)?;
                let args = args
                    .iter()
                    .map(|a| self.nf(a, red, memo))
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
        let mut memo = Memo::new();
        let nf = self.nf(t, &mut red, &mut memo)?;
        Ok((nf, red))
    }

    /// Replace every applied proposition name by the body the table holds.
    ///
    /// The answer is a function of `(self, p)` and `self` is not mutated while a rule
    /// runs, so the first answer for a proposition is the only one it can have and it
    /// is kept. `expand_cache_stats` reports the size and the hit rate, so a cache
    /// that costs more than it saves is a measurement away from being removed.
    pub fn expand(&self, p: &Prop) -> Result<Prop, Error> {
        let cached = self.expand_cache.lock().unwrap_or_else(|e| e.into_inner()).get(p).cloned();
        if let Some(hit) = cached {
            self.expand_hits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return Ok(hit);
        }
        self.expand_misses.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let answer = self.expand_uncached(p)?;
        self.expand_cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(p.clone(), answer.clone());
        Ok(answer)
    }

    /// The size of the cache, and the lookups it answered and missed.
    pub fn expand_cache_stats(&self) -> (usize, u64, u64) {
        (
            self.expand_cache.lock().unwrap_or_else(|e| e.into_inner()).len(),
            self.expand_hits.load(std::sync::atomic::Ordering::Relaxed),
            self.expand_misses.load(std::sync::atomic::Ordering::Relaxed),
        )
    }

    fn expand_uncached(&self, p: &Prop) -> Result<Prop, Error> {
        Ok(match p {
            Prop::Eq(a, b) => Prop::Eq(a.clone(), b.clone()),
            Prop::All(x, b) => Prop::All(*x, Box::new(self.expand(b)?)),
            Prop::AllTy(x, t, b) => {
                Prop::AllTy(*x, *t, Box::new(self.expand(b)?))
            }
            Prop::Exists(x, b) => Prop::Exists(*x, Box::new(self.expand(b)?)),
            Prop::Imp(a, b) => Prop::Imp(Box::new(self.expand(a)?), Box::new(self.expand(b)?)),
            Prop::And(a, b) => Prop::And(Box::new(self.expand(a)?), Box::new(self.expand(b)?)),
            Prop::Or(a, b) => Prop::Or(Box::new(self.expand(a)?), Box::new(self.expand(b)?)),
            Prop::False => Prop::False,
            Prop::Call(name, args) => {
                if self.prop_def(name.as_str()).is_none() && self.is_opaque_pred(name.as_str()) {
                    return Ok(Prop::Call(*name, args.clone()));
                }
                let def = match self.prop_def(name.as_str()) {
                    Some(d) => d.clone(),
                    None => return Err(Error::Unknown(name.clone().to_string())),
                };
                if def.params.len() != args.len() {
                    return Err(Error::Shape("a proposition applied at the wrong arity"));
                }
                let bind: BTreeMap<String, Term> =
                    def.params.iter().cloned().zip(args.iter().cloned()).collect();
                self.expand(&subst_prop(&def.body, &bind)?)?
            }
        })
    }
}

pub(crate) fn subst_prop(p: &Prop, bind: &BTreeMap<String, Term>) -> Result<Prop, Error> {
    // Substitution stops at a binder it would capture into. Without this the
    // statement silently becomes a different one: `Env::le(a, k)` expands a body
    // `exists k. a + k = b` by putting `k` in for `b`, and the `k` that goes in is
    // the `k` that is already bound there - the free variable is gone and nothing
    // raised. `subst_var` already refuses capture; this is the same refusal one
    // level up.
    fn under(
        x: Sym,
        bind: &BTreeMap<String, Term>,
        body: &Prop,
        build: fn(Sym, Box<Prop>) -> Prop,
    ) -> Result<Prop, Error> {
        if bind.contains_key(x.as_str()) || bind.values().any(|t| mentions(t, x.as_str())) {
            return Err(Error::Refused(format!(
                "a substitution under the binder `{x}` would capture it: the statement would \
                 become a different statement"
            )));
        }
        Ok(build(x, Box::new(subst_prop(body, bind)?)))
    }
    Ok(match p {
        Prop::Eq(a, b) => Prop::Eq(subst_term(a, bind), subst_term(b, bind)),
        Prop::All(x, b) => under(*x, bind, b, Prop::All)?,
        Prop::AllTy(x, t, b) => {
            if bind.contains_key(x.as_str()) || bind.values().any(|w| mentions(w, x.as_str())) {
                return Err(Error::Refused(format!(
                    "a substitution under the binder `{x}` would capture it: the statement would \
                     become a different statement"
                )));
            }
            Prop::AllTy(*x, *t, Box::new(subst_prop(b, bind)?))
        }
        Prop::Exists(x, b) => under(*x, bind, b, Prop::Exists)?,
        Prop::Imp(a, b) => Prop::Imp(
            Box::new(subst_prop(a, bind)?),
            Box::new(subst_prop(b, bind)?),
        ),
        Prop::And(a, b) => Prop::And(
            Box::new(subst_prop(a, bind)?),
            Box::new(subst_prop(b, bind)?),
        ),
        Prop::Or(a, b) => Prop::Or(
            Box::new(subst_prop(a, bind)?),
            Box::new(subst_prop(b, bind)?),
        ),
        Prop::False => Prop::False,
        Prop::Call(n, args) => Prop::Call(
            *n,
            args.iter().map(|a| subst_term(a, bind)).collect(),
        ),
    })
}

/// A theorem, and the four numbers the counter keeps.
///
/// The old kernel keeps `steps` and the derivation tree. Here there is a third
/// number: `reductions`, the clause rewrites the rules that compute spent. It was
/// zero on every theorem from the day `convert` left until the rules that normalise
/// were made to say what they spent - `identity`, `neg`, `eval`, `nat_no_confusion`
/// and `quot_lift_compute`, each of them through `with_reductions`, and `conclude`
/// adding a derivation's counts up as it builds the parent. It is not a rule
/// application and the step count cannot see it: a rule that computes has to say
/// how much it computed, or the step count is an accounting artifact.
#[derive(Clone)]
pub struct Thm {
    hyps: Vec<Prop>,
    concl: Prop,
    steps: usize,
    reductions: usize,
    aux: usize,
    rules: BTreeMap<&'static str, usize>,
    /// What this theorem is, for anything outside the kernel that keeps a record
    /// of how it was built. The kernel never reads it.
    ///
    /// It is not part of the theorem: `Debug` and `PartialEq` both leave it out,
    /// because a theorem printed in a message has to print the same bytes on every
    /// run and two independently built copies of one theorem are one theorem.
    id: u64,
}

/// The next handle for a theorem. One counter for the process, so two theorems
/// built from the same rule and the same premises are still two handles.
fn next_thm_id() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

impl std::fmt::Debug for Thm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Thm")
            .field("hyps", &self.hyps)
            .field("concl", &self.concl)
            .field("steps", &self.steps)
            .field("reductions", &self.reductions)
            .field("aux", &self.aux)
            .field("rules", &self.rules)
            .finish()
    }
}

impl PartialEq for Thm {
    /// Two theorems are equal when they say the same thing and cost the same. The
    /// handle is not part of the theorem, and a comparison that included it would
    /// make two identically built copies unequal - a failure that would surface
    /// far from here, in a test that started failing for no reason.
    fn eq(&self, other: &Self) -> bool {
        self.hyps == other.hyps
            && self.concl == other.concl
            && self.steps == other.steps
            && self.reductions == other.reductions
            && self.aux == other.aux
            && self.rules == other.rules
    }
}

impl Thm {
    pub fn hyps(&self) -> &[Prop] {
        &self.hyps
    }
    /// The handle this theorem was built with. Not part of the theorem: see the
    /// field's comment.
    pub fn id(&self) -> u64 {
        self.id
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
    /// The variables a proof introduced by choosing a value: one per
    /// `exists_intro` and one per `exists_elim`.
    ///
    /// `aux_vars` counts the binders a rule makes at a variable nobody chose -
    /// `all_intro`, `induction_on`, `elim_var`, `elim_closed`, `nat_strong_ind` -
    /// so a proof's introduced variables are the two numbers added together.
    /// `witness_intro` delegates to `exists_intro` and returns its theorem, so it
    /// records `exists_intro` and not itself: no binder is counted twice here.
    pub fn witness_vars(&self) -> usize {
        self.rules
            .iter()
            .filter(|(rule, _)| **rule == "exists_intro" || **rule == "exists_elim")
            .map(|(_, n)| *n)
            .sum()
    }
    pub fn rule_uses(&self) -> Vec<(&'static str, usize)> {
        self.rules.iter().map(|(k, v)| (*k, *v)).collect()
    }
    pub fn goal_size(&self) -> usize {
        prop_size(&self.concl)
    }
    pub fn measure_line(&self) -> String {
        format!(
            "assumptions={} goal_size={} kernel_steps={} reductions={} aux_vars={} witness_vars={}",
            self.hyps.len(),
            self.goal_size(),
            self.steps,
            self.reductions,
            self.aux,
            self.witness_vars()
        )
    }
}

fn prop_size(p: &Prop) -> usize {
    1 + match p {
        Prop::Eq(a, b) => term_size(a) + term_size(b),
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => prop_size(a) + prop_size(b),
        Prop::All(_, a) | Prop::Exists(_, a) | Prop::AllTy(_, _, a) => prop_size(a),
        Prop::False => 0,
        Prop::Call(_, args) => args.iter().map(term_size).sum(),
    }
}

fn term_size(t: &Term) -> usize {
    1 + match t {
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => 0,
        Term::Succ(a) => term_size(a),
        Term::Neg(a) => term_size(a),
        Term::Sub(a, b) => term_size(a) + term_size(b),
        Term::Lam(_, a) => term_size(a),
        Term::App(f, args) => term_size(f) + args.iter().map(term_size).sum::<usize>(),
    }
}

/// The three clauses of `Sub`, on terms that are already normal.
///
/// `Sub(a, 0)` is `a`; `Sub(Succ a, Succ b)` is `Sub(a, b)` and recurses, which
/// takes one off both and terminates because `b` shrinks; `Sub(0, Succ _)` is `0`.
/// Every other shape - a variable, a name, an application - has no clause and stays
/// as it is, which is the same discipline `Succ` follows: the reducer computes what
/// it can and refuses to guess the rest.
pub(crate) fn sub_normal(a: &Term, b: &Term, red: &mut usize) -> Term {
    match (a, b) {
        (_, Term::Lit(0)) => a.clone(),
        // Both numerals: `m - n` and `0` when `n` is the larger. `saturating_sub`
        // is the truncation, and writing it as one arm keeps the two cases from
        // drifting apart - the first version had only the `m >= n` half and
        // `Sub(1, 3)` came back unreduced.
        (Term::Lit(m), Term::Lit(n)) => Term::Lit(m.saturating_sub(*n)),
        (Term::Succ(x), Term::Succ(y)) => {
            *red += 1;
            sub_normal(x, y, red)
        }
        (Term::Lit(0), Term::Succ(_)) => Term::Lit(0),
        _ => Term::Sub(Box::new(a.clone()), Box::new(b.clone())),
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
    // Every hypothesis a premise carries was expanded by the rule that made it -
    // `assume` expands its own, and `conclude` expanded every one before it stored it -
    // so expanding it again returns the same proposition at the price of hashing the
    // whole proposition and looking it up in the cache. Measured on the library: the
    // check that each one is already expanded passed on all 684 entries, and skipping
    // the re-expansion took the per-entry total from 16,870 ms to 16,670.
    let concl = env.expand(&concl)?;
    for p in hyps.iter() {
        check_hypothesis_names(env, p)?;
    }
    // An uninterpreted predicate may sit in a hypothesis and may not be a conclusion
    // the theorem does not already assume: `assume` carries it and does not invent
    // it, and no rule hands back a proposition it was not given.
    let mut allowed = hyps.clone();
    check_names(env, &concl, &mut allowed, false)?;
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
        id: next_thm_id(),
    })
}

/// A theorem that came from a citation: the goal, one step, and no binder.
///
/// The cited proof is the library's, and its number stays on its own entry - that is
/// what a library is for. A citation introduces no binder, so it adds no `aux_vars`,
/// and it applies one rule, so it costs one step. Counting the cited proof's steps and
/// binders here instead would make citing an entry cost more than re-deriving it, and
/// the library would be a record nothing could afford to use.
///
/// The cited entry's own hypotheses are empty - `cite` refuses an entry that has any -
/// but the FRAME's premises that the citation spent are not, and they are carried here.
/// This used to build the theorem with `Vec::new()`: the check inside `cite` did spend
/// each premise with `imp_elim`, which records it, and then that theorem was thrown away
/// and a hypothesis-free one was returned in its place. The final theorem of a script
/// still came out right, because the enclosing `imp_intro` re-adds what it discharges, so
/// nothing failed loudly. What it cost was every reader of `Thm::hyps`: `closes` cannot
/// see a hypothesis a citation dropped, and neither can `all_intro`'s escape check, so a
/// step could spend a premise and leave no trace of having spent it.
fn conclude_citation(
    env: &Env,
    rule: &'static str,
    concl: Prop,
    hyps: Vec<Prop>,
) -> Result<Thm, Error> {
    let concl = env.expand(&concl)?;
    check_prop_names(env, &concl)?;
    let mut rules = BTreeMap::new();
    *rules.entry(rule).or_insert(0) += 1;
    Ok(Thm { hyps, concl, steps: 1, reductions: 0, aux: 0, rules, id: next_thm_id() })
}

/// A rule that computed: the theorem it made, with the reductions it spent on it.
///
/// The number is the reducer's own - `Env::normal` answers `(term, reductions)` - and
/// it belongs to the step that paid it. A rule that normalises and throws the count
/// away makes `kernel_steps` an accounting artifact: two proofs that close the same
/// goal, one by reading a polynomial and one by unfolding a definition a thousand
/// times, print the same steps and the same everything else.
fn with_reductions(mut t: Thm, n: usize) -> Thm {
    t.reductions += n;
    t
}

/// A theorem may not carry an unexpanded proposition name, and every term in it
/// is built from names the environment declares.
///
/// An uninterpreted predicate is not an unexpanded name: it is an atom of the
/// language, and a rule may carry it only where something already assumes it - in a
/// hypothesis, in the antecedent of an implication, or as a conclusion the theorem
/// already has among its hypotheses. A rule that concluded `R x` from nothing would
/// be producing a proposition nothing in the tree states, which is the thing the
/// opaque table exists not to be.
fn check_prop_names(env: &Env, p: &Prop) -> Result<(), Error> {
    check_names(env, p, &mut Vec::new(), false)
}

/// The same walk for a proposition a rule assumes rather than concludes: an
/// uninterpreted predicate is allowed there, because assuming one invents nothing.
fn check_hypothesis_names(env: &Env, p: &Prop) -> Result<(), Error> {
    check_names(env, p, &mut Vec::new(), true)
}

/// The walk itself.
///
/// `in_hypothesis` says this proposition is assumed and not concluded; `allowed` is
/// what the theorem already assumes, so a conclusion that is one of its own
/// hypotheses is not a proposition the rule invented.
fn check_names(
    env: &Env,
    p: &Prop,
    allowed: &mut Vec<Prop>,
    in_hypothesis: bool,
) -> Result<(), Error> {
    match p {
        Prop::Eq(a, b) => {
            env.check_term(a)?;
            env.check_term(b)
        }
        Prop::All(_, b) | Prop::Exists(_, b) | Prop::AllTy(_, _, b) => {
            check_names(env, b, allowed, in_hypothesis)
        }
        Prop::Imp(a, b) => {
            // The antecedent is a hypothesis of the consequent: `R x -> R x` is a
            // statement a proof may make, and its second `R x` is its first.
            check_names(env, a, allowed, true)?;
            allowed.push((**a).clone());
            let inner = check_names(env, b, allowed, in_hypothesis);
            allowed.pop();
            inner
        }
        Prop::And(a, b) | Prop::Or(a, b) => {
            check_names(env, a, allowed, in_hypothesis)?;
            check_names(env, b, allowed, in_hypothesis)
        }
        Prop::False => Ok(()),
        Prop::Call(n, args) => {
            // An uninterpreted predicate is an atom, not an unexpanded definition.
            // It may be assumed anywhere; as a conclusion it has to be one the
            // theorem already assumes, or the rule is inventing it.
            if env.is_opaque_pred(n.as_str()) {
                if !in_hypothesis && !allowed.contains(p) {
                    return Err(Error::Refused(format!(
                        "an uninterpreted predicate cannot be the conclusion: `{n}` is an atom \
                         and no rule produces one"
                    )));
                }
                for a in args {
                    env.check_term(a)?;
                }
                return Ok(());
            }
            Err(Error::Unknown(format!("unexpanded proposition `{n}`")))
        }
    }
}

/// Which side of an equation a substitution rewrites.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    Left,
    Right,
    Both,
}


/// Whether a term carries a written negation anywhere inside it: what
/// `exists_intro` refuses, because a witness is a natural number and a negative
/// one makes `a + k = b` true of every pair, so an order written as an existential
/// would be decided by nothing. The hole was real and was open on main: `Le(1, 0)`
/// closed in two steps with `exists (0 - 1)`.
///
/// WHY THIS REFUSES A NEGATED LITERAL AND NOT EVERY `Neg`. The first attempt
/// refused any `Neg` at any depth and it broke `eisenstein_norm_at_shift` and
/// `eisenstein_divmod`: a difference is a term, `library.proofs:1720` writes a
/// witness as a product of differences on purpose, and the parser turns `-` into
/// `Neg` even when the operands are symbolic. So a blanket refusal forbids a legal
/// witness, and a guard that breaks the correct layer is worse than the hole.
///
/// WHY `Neg` IS THE ONLY DOOR, MEASURED AND NOT ARGUED. `Lit` is `u128`, so a
/// literal is never negative and a sign has to be a node; `Sub` is truncated at
/// zero, so it cannot produce one either; `Add`, `Mul` and `Succ` only build up;
/// and seventeen `FnDef`s live in this `Env` and not one body carries a `Neg`, so
/// no call smuggles a negative in from a definition. A witness is negative exactly
/// when it carries a `Neg` node, which is what this walks for at any depth.
///
/// `data::factorial_env()` at `crates/burhan/src/data.rs:1053` is dead code and is
/// not where these tables live: `data::Env` is a different type, there is no
/// bridge to this one, and it has no consumers.
///
/// THE COUNT, because it has been misread twice: the probes table held `653 rows
/// agree` (604 script, 12 refused, 27 consumer, 2 term, 6 goal, 2 search) on
/// `d823e74f`. The file was 696 lines: 42 comment and blank lines and 654 lines
/// that carry a tab. A count taken with `wc -l` is a count of lines, not of
/// measurements.
fn mentions_neg(t: &Term) -> bool {
    match t {
        Term::Neg(a) => matches!(**a, Term::Lit(_)),
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => false,
        Term::Succ(a) => mentions_neg(a),
        Term::Sub(a, b) => mentions_neg(a) || mentions_neg(b),
        Term::Lam(_, a) => mentions_neg(a),
        Term::App(f, args) => mentions_neg(f) || args.iter().any(mentions_neg),
    }
}

pub(crate) fn mentions(t: &Term, name: &str) -> bool {
    match t {
        Term::Var(n) => n == name,
        Term::Lit(_) | Term::Name(_) => false,
        Term::Succ(a) => mentions(a, name),
        Term::Neg(a) => mentions(a, name),
        Term::Sub(a, b) => mentions(a, name) || mentions(b, name),
        // A binder of the same name shadows the one outside it, which is what
        // `all_intro` and `exists_elim` ask for their own binders.
        Term::Lam(n, a) => n.as_str() != name && mentions(a, name),
        Term::App(f, args) => mentions(f, name) || args.iter().any(|a| mentions(a, name)),
    }
}

/// A *free* occurrence: a binder of the same name shadows the one outside it, so
/// `all_intro` and `exists_elim` ask this and not a name scan.
pub(crate) fn mentions_prop(p: &Prop, name: &str) -> bool {
    match p {
        Prop::Eq(a, b) => mentions(a, name) || mentions(b, name),
        Prop::All(x, b) | Prop::Exists(x, b) | Prop::AllTy(x, _, b) => {
            x != name && mentions_prop(b, name)
        }
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            mentions_prop(a, name) || mentions_prop(b, name)
        }
        Prop::False => false,
        Prop::Call(_, args) => args.iter().any(|a| mentions(a, name)),
    }
}

pub(crate) fn subst_in_term(t: &Term, name: &str, with: &Term) -> Term {
    match t {
        Term::Var(n) if n == name => with.clone(),
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => t.clone(),
        Term::Succ(a) => Term::Succ(Box::new(subst_in_term(a, name, with))),
        Term::Neg(a) => Term::Neg(Box::new(subst_in_term(a, name, with))),
        Term::Sub(a, b) => Term::Sub(
            Box::new(subst_in_term(a, name, with)),
            Box::new(subst_in_term(b, name, with)),
        ),
        // Under a binder: one of the same name shadows the substitution, and one
        // that would capture a variable of `with` is renamed first.
        Term::Lam(n, a) => {
            if n.as_str() == name {
                return t.clone();
            }
            let (n, a) = avoid_capture(n.as_str(), a, std::iter::once(with));
            Term::Lam(intern(&n), Box::new(subst_in_term(&a, name, with)))
        }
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
            // Capture is a fact about reach, not about the name appearing somewhere
            // in the body. The refusal is owed only when the substitution goes under
            // this binder - that is, when the body mentions the variable being
            // replaced - and the term would then be captured by it.
            if mentions(with, x.as_str()) && mentions_var(b, name) {
                return Err(Error::Shape(
                    "subst: the term would be captured by a binder, and this refuses rather than renames",
                ));
            }
            Prop::All(*x, Box::new(subst_var(b, name, with)?))
        }
        Prop::Exists(x, b) => {
            if x == name {
                return Ok(p.clone());
            }
            if mentions(with, x.as_str()) && mentions_var(b, name) {
                return Err(Error::Shape(
                    "subst: the term would be captured by a binder, and this refuses rather than renames",
                ));
            }
            Prop::Exists(*x, Box::new(subst_var(b, name, with)?))
        }
        Prop::AllTy(x, t, b) => {
            if x == name {
                return Ok(p.clone());
            }
            if mentions(with, x.as_str()) && mentions_var(b, name) {
                return Err(Error::Shape(
                    "subst: the term would be captured by a binder, and this refuses rather than renames",
                ));
            }
            Prop::AllTy(*x, *t, Box::new(subst_var(b, name, with)?))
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
            *n,
            args.iter().map(|a| subst_in_term(a, name, with)).collect(),
        ),
    })
}

/// A name that occurs nowhere in `p` and nowhere in `with`.
fn fresh_name(base: &str, p: &Prop, with: &Term) -> String {
    let mut n = 0usize;
    loop {
        let candidate = format!("{base}_{n}");
        if !mentions_prop(p, &candidate) && !mentions(with, &candidate) {
            return candidate;
        }
        n += 1;
    }
}

/// Substitute a term for a variable, renaming a binder that would capture it.
///
/// `forall x. p` and `forall x'. p[x := x']` are the same statement, so a term
/// that mentions a binder further in is applied after that binder is renamed,
/// not refused. The refusal `subst_var` gives is right for a definition, where
/// the body is a parameter and the caller cannot rename; it is wrong for
/// `all_elim`, where the binder is the library's and the term is the script's,
/// and a user has no way to know which names a cited lemma binds.
fn subst_var_alpha(p: &Prop, name: &str, with: &Term) -> Result<Prop, Error> {
    Ok(match p {
        Prop::Eq(a, b) => Prop::Eq(
            subst_in_term(a, name, with),
            subst_in_term(b, name, with),
        ),
        Prop::All(x, b) => {
            if x == name {
                return Ok(p.clone());
            }
            if mentions(with, x.as_str()) {
                let fresh = fresh_name(x.as_str(), p, with);
                let renamed = subst_var_alpha(b, x.as_str(), &Term::Var(intern(&fresh)))?;
                Prop::All(intern(&fresh), Box::new(subst_var_alpha(&renamed, name, with)?))
            } else {
                Prop::All(*x, Box::new(subst_var_alpha(b, name, with)?))
            }
        }
        Prop::Exists(x, b) => {
            if x == name {
                return Ok(p.clone());
            }
            if mentions(with, x.as_str()) {
                let fresh = fresh_name(x.as_str(), p, with);
                let renamed = subst_var_alpha(b, x.as_str(), &Term::Var(intern(&fresh)))?;
                Prop::Exists(intern(&fresh), Box::new(subst_var_alpha(&renamed, name, with)?))
            } else {
                Prop::Exists(*x, Box::new(subst_var_alpha(b, name, with)?))
            }
        }
        Prop::AllTy(x, t, b) => {
            if x == name {
                return Ok(p.clone());
            }
            if mentions(with, x.as_str()) {
                let fresh = fresh_name(x.as_str(), p, with);
                let renamed = subst_var_alpha(b, x.as_str(), &Term::Var(intern(&fresh)))?;
                Prop::AllTy(
                    intern(&fresh),
                    *t,
                    Box::new(subst_var_alpha(&renamed, name, with)?),
                )
            } else {
                Prop::AllTy(*x, *t, Box::new(subst_var_alpha(b, name, with)?))
            }
        }
        Prop::Imp(a, b) => Prop::Imp(
            Box::new(subst_var_alpha(a, name, with)?),
            Box::new(subst_var_alpha(b, name, with)?),
        ),
        Prop::And(a, b) => Prop::And(
            Box::new(subst_var_alpha(a, name, with)?),
            Box::new(subst_var_alpha(b, name, with)?),
        ),
        Prop::Or(a, b) => Prop::Or(
            Box::new(subst_var_alpha(a, name, with)?),
            Box::new(subst_var_alpha(b, name, with)?),
        ),
        Prop::False => Prop::False,
        Prop::Call(n, args) => Prop::Call(
            *n,
            args.iter().map(|a| subst_in_term(a, name, with)).collect(),
        ),
    })
}

/// Whether two propositions are the same statement up to the names their binders
/// use.
///
/// `forall x. x = x` and `forall y. y = y` are one statement written twice, and
/// the kernel already says so where it builds: `all_elim` renames a binder that
/// would capture rather than refusing the step, and `subst_var_alpha` is what
/// does it. This is the same fact as a comparison, for the steps that decide
/// whether a conclusion IS the goal.
///
/// The binder is the only thing that is compared by position. A variable that a
/// binder in scope binds is the same variable as one bound at the same depth, and
/// a variable no binder in scope binds is the same variable only under its own
/// name - which is what keeps `exists r. r = x` apart from `exists x. x = x`: the
/// first `x` is free and the second is the binder, so the two are different
/// statements and a renaming that said otherwise would capture.
fn alpha_eq(a: &Prop, b: &Prop) -> bool {
    // The two spellings are the same statement, which is the answer every call that
    // compares a conclusion with a goal gets most of the time: the walk below is for
    // the ones that are not, and it allocates a binder stack per depth.
    if a == b {
        return true;
    }
    /// The depth of the nearest binder that binds `name`, counted from the innermost.
    fn bound(name: &str, binders: &[String]) -> Option<usize> {
        binders.iter().rev().position(|binder| binder == name)
    }
    fn same_var(a: &str, b: &str, left: &[String], right: &[String]) -> bool {
        match (bound(a, left), bound(b, right)) {
            (Some(i), Some(j)) => i == j,
            (None, None) => a == b,
            _ => false,
        }
    }
    fn term(a: &Term, b: &Term, left: &[String], right: &[String]) -> bool {
        match (a, b) {
            (Term::Var(x), Term::Var(y)) => same_var(x.as_str(), y.as_str(), left, right),
            (Term::Lit(x), Term::Lit(y)) => x == y,
            (Term::Name(x), Term::Name(y)) => x == y,
            (Term::Succ(x), Term::Succ(y)) | (Term::Neg(x), Term::Neg(y)) => {
                term(x, y, left, right)
            }
            (Term::App(fa, aa), Term::App(fb, ab)) => {
                term(fa, fb, left, right)
                    && aa.len() == ab.len()
                    && aa.iter().zip(ab.iter()).all(|(x, y)| term(x, y, left, right))
            }
            (Term::Lam(x, body), Term::Lam(y, other)) => {
                let mut left = left.to_vec();
                let mut right = right.to_vec();
                left.push(x.as_str().to_string());
                right.push(y.as_str().to_string());
                term(body, other, &left, &right)
            }
            _ => false,
        }
    }
    fn prop(a: &Prop, b: &Prop, left: &[String], right: &[String]) -> bool {
        match (a, b) {
            (Prop::Eq(x, y), Prop::Eq(u, v)) => {
                term(x, u, left, right) && term(y, v, left, right)
            }
            // A typed binder is alpha-equal when both bind a variable and both name
            // the same type: the type is a name, and nothing here renames it.
            (Prop::AllTy(x, t, p), Prop::AllTy(y, u, q)) => {
                if t != u {
                    return false;
                }
                let mut left = left.to_vec();
                let mut right = right.to_vec();
                left.push(x.clone().to_string());
                right.push(y.clone().to_string());
                prop(p, q, &left, &right)
            }
            (Prop::All(x, p), Prop::All(y, q)) | (Prop::Exists(x, p), Prop::Exists(y, q)) => {
                let mut left = left.to_vec();
                let mut right = right.to_vec();
                left.push(x.clone().to_string());
                right.push(y.clone().to_string());
                prop(p, q, &left, &right)
            }
            (Prop::Imp(p, q), Prop::Imp(a, b))
            | (Prop::And(p, q), Prop::And(a, b))
            | (Prop::Or(p, q), Prop::Or(a, b)) => {
                prop(p, a, left, right) && prop(q, b, left, right)
            }
            (Prop::False, Prop::False) => true,
            (Prop::Call(f, fa), Prop::Call(g, ga)) => {
                f == g
                    && fa.len() == ga.len()
                    && fa.iter().zip(ga.iter()).all(|(x, y)| term(x, y, left, right))
            }
            _ => false,
        }
    }
    prop(a, b, &[], &[])
}

/// The same theorem, with its conclusion spelled the way the goal spells it.
///
/// `alpha_eq` says the two are one statement; a step that spent an arrow whose
/// consequent is the goal under another binder name has built a theorem of that
/// statement, and the walk hands back a theorem of the goal. Nothing is derived
/// here and no rule is applied: the rule was applied on the line above, this is
/// the conclusion written in the names the script used. A conclusion that is not
/// the goal under any names is handed back untouched, so the check that follows
/// still refuses it.
fn spelled_as(t: Thm, goal: &Prop) -> Thm {
    if t.concl == *goal || !alpha_eq(&t.concl, goal) {
        return t;
    }
    Thm { concl: goal.clone(), ..t }
}

fn rewrite(t: &Term, from: &Term, to: &Term) -> Term {
    if t == from {
        return to.clone();
    }
    match t {
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => t.clone(),
        Term::Succ(a) => Term::Succ(Box::new(rewrite(a, from, to))),
        Term::Neg(a) => Term::Neg(Box::new(rewrite(a, from, to))),
        Term::Sub(a, b) => Term::Sub(
            Box::new(rewrite(a, from, to)),
            Box::new(rewrite(b, from, to)),
        ),
        // A rewrite reaches inside a binder, and a binder that would capture a
        // variable of the replacement is renamed first.
        Term::Lam(n, a) => {
            let (n, a) = avoid_capture(n.as_str(), a, std::iter::once(to));
            Term::Lam(intern(&n), Box::new(rewrite(&a, from, to)))
        }
        Term::App(f, args) => Term::App(
            Box::new(rewrite(f, from, to)),
            args.iter().map(|a| rewrite(a, from, to)).collect(),
        ),
    }
}

// --- The seventeen rules ----------------------------------------------------

/// `p |- p`.
pub fn assume(env: &Env, p: &Prop) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    // The rule that introduces an uninterpreted predicate: its hypothesis and its
    // conclusion are the same proposition, so nothing is invented here. Every other
    // rule reaches an opaque conclusion only through `conclude`, which refuses one
    // the theorem does not already assume.
    check_hypothesis_names(env, &p)?;
    let mut rules = BTreeMap::new();
    rules.insert("assume", 1usize);
    Ok(Thm { hyps: vec![p.clone()], concl: p, steps: 1, reductions: 0, aux: 0, rules, id: next_thm_id() })
}

/// `|- a = a`.
pub fn refl(env: &Env, a: &Term) -> Result<Thm, Error> {
    conclude(env, "refl", &[], &[], Prop::Eq(a.clone(), a.clone()))
}

/// `p -> q` from a proof of `q` under the hypothesis `p`.
pub fn imp_intro(env: &Env, p: &Prop, t: &Thm) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    // A premise the proof never assumed is still discharged: the arrow holds, and
    // the hypothesis the branch did not need is not a reason to refuse a theorem
    // that is true. What it must not do is invent a hypothesis, so the premise is
    // recorded as discharged and the proof keeps the hypotheses it had.
    let concl = Prop::Imp(Box::new(p.clone()), Box::new(t.concl.clone()));
    conclude(env, "imp_intro", &[t], std::slice::from_ref(&p), concl)
}

/// Modus ponens.
pub fn imp_elim(env: &Env, t: &Thm, s: &Thm) -> Result<Thm, Error> {
    // THE PREMISE IS THE ARROW'S PREMISE UP TO THE POLYNOMIAL NORMAL FORM, and the
    // exact spelling is tried first. A frame carries a hypothesis in the spelling the
    // kernel normalised it to and an `all_elim` builds its premise in the spelling the
    // script typed, so `(x + a) + c = (b + a) + c` and `x + (a + c) = b + (a + c)` are
    // one equation in two associations and used to be two: the step refused a premise
    // the frame stated, which reads as a missing hypothesis and is a missing
    // rearrangement. The widened condition is the one `identity` decides with, so no
    // rule is added and the twenty-four stay twenty-four; a premise that is not the
    // same polynomial still refuses, and the exact match still costs nothing.
    match t.concl() {
        Prop::Imp(a, b) if **a == s.concl || same_statement(env, a, &s.concl) => {
            conclude(env, "imp_elim", &[t, s], &[], (**b).clone())
        }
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
    let concl = Prop::All(intern(name), Box::new(t.concl.clone()));
    let mut out = conclude(env, "all_intro", &[t], &[], concl)?;
    out.aux += 1;
    Ok(out)
}

pub fn all_elim(env: &Env, t: &Thm, s: &Term) -> Result<Thm, Error> {
    match t.concl() {
        Prop::All(x, p) => {
            // The binders are equivalent up to their names, so a term that mentions
            // one of them is applied after the binder is renamed: the rule states the
            // body at the term, and which name the body used is not part of it.
            let concl = subst_var_alpha(p, x.as_str(), s)?;
            conclude(env, "all_elim", &[t], &[], concl)
        }
        Prop::AllTy(x, ty, _) => Err(Error::Refused(format!(
            "all_elim: `forall {x} : {ty}.` is not applied at a term - a typed universal is eliminated by `elim_var` at the binder, and this kernel has no way to check that a term is of `{ty}`"
        ))),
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
    if mentions_neg(witness) {
        return Err(Error::Refused(
            "exists_intro: the witness contains a negation, and a witness is a natural \
             number: write the value without a minus sign, because a negative witness \
             makes every `a + k = b` true and no order in this tree is decided by it"
                .to_string(),
        ));
    }
    let p = env.expand(p)?;
    let at = subst_var(&p, name, witness)?;
    if &at != t.concl() {
        return Err(Error::Mismatch(
            "exists_intro: the premise is not the body at the witness",
        ));
    }
    let concl = Prop::Exists(intern(name), Box::new(p));
    conclude(env, "exists_intro", &[t], &[], concl)
}

/// `le_intro(a, b, k)`: from `a + k = b`, the order `a <= b`.
///
/// `Le` is a definition in this tree - `exists k. a + k = b` - so every comparison
/// turns into an existential and costs the steps of one. This rule is that
/// introduction read at the order: it takes the two sides and the witness, checks
/// that the premise is the body at that witness, and concludes the order. What it
/// adds over `exists_intro` is the statement a reader sees and the witness a writer
/// cannot forget, not a new way to prove anything.
pub fn le_intro(env: &Env, a: &Term, b: &Term, k: &Term, t: &Thm) -> Result<Thm, Error> {
    env.check_term(a)?;
    env.check_term(b)?;
    env.check_term(k)?;
    if mentions_neg(k) {
        return Err(Error::Refused(
            "le_intro: the witness contains a negation, and a witness is a natural \
             number: a negative witness makes every `a + k = b` true and no order in \
             this tree is decided by it"
                .to_string(),
        ));
    }
    let want = Prop::Eq(Term::add(a.clone(), k.clone()), b.clone());
    if t.concl() != &want {
        return Err(Error::Mismatch(
            "le_intro: the premise is not `a + k = b` at the witness",
        ));
    }
    let concl = env.expand(&Prop::Call(intern("le"), vec![a.clone(), b.clone()]))?;
    conclude(env, "le_intro", &[t], &[], concl)
}

/// `le_elim(fresh)`: the order's own eliminator.
///
/// The premise's body has to be `a + k = b` with the bound variable in the second
/// argument of the addition, and everything after that is `exists_elim`: the branch
/// assumes the body at a fresh variable, the variable does not escape, and the
/// existential is spent. The shape check is the whole of what this rule is for - an
/// existential that is not an order is refused rather than eliminated by the order's
/// name.
pub fn le_elim(env: &Env, t: &Thm, fresh: &str, branch: &Thm) -> Result<Thm, Error> {
    let (x, p) = match t.concl() {
        Prop::Exists(x, p) => (*x, (**p).clone()),
        _ => {
            return Err(Error::Shape(
                "le_elim: the premise is not an order, and `Le` is `exists k. a + k = b`",
            ))
        }
    };
    let Prop::Eq(lhs, rhs) = &p else {
        return Err(Error::Shape(
            "le_elim: the premise is not an order: its body is not an equation",
        ));
    };
    let bound_is_last = match lhs {
        Term::App(f, args) => f.head() == Some("add") && args.len() == 2 && args[1] == Term::var(x.as_str()),
        _ => false,
    };
    if !bound_is_last || rhs == &Term::var(x.as_str()) {
        return Err(Error::Shape(
            "le_elim: the premise is not an order: its body is not `a + k = b`",
        ));
    }
    let assumed = subst_var(&p, x.as_str(), &Term::Var(intern(fresh)))?;
    if !branch.hyps.contains(&assumed) {
        return Err(Error::Shape(
            "le_elim: the branch does not assume the body at the fresh variable",
        ));
    }
    if mentions_prop(branch.concl(), fresh) {
        return Err(Error::Shape("le_elim: the fresh variable escapes into the goal"));
    }
    if branch
        .hyps
        .iter()
        .any(|h| h != &assumed && mentions_prop(h, fresh))
    {
        return Err(Error::Shape(
            "le_elim: the fresh variable escapes into another hypothesis",
        ));
    }
    conclude(
        env,
        "le_elim",
        &[t, branch],
        std::slice::from_ref(&assumed),
        branch.concl.clone(),
    )
}

pub fn exists_elim(env: &Env, t: &Thm, fresh: &str, branch: &Thm) -> Result<Thm, Error> {
    let (x, p) = match t.concl() {
        Prop::Exists(x, p) => (*x, (**p).clone()),
        _ => return Err(Error::Shape("exists_elim: not an existential")),
    };
    let assumed = subst_var(&p, x.as_str(), &Term::Var(intern(fresh)))?;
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
        Prop::All(x, b) => Prop::All(*x, Box::new(rewrite_prop(b, from, to))),
        Prop::AllTy(x, t, b) => {
            Prop::AllTy(*x, *t, Box::new(rewrite_prop(b, from, to)))
        }
        Prop::Exists(x, b) => Prop::Exists(*x, Box::new(rewrite_prop(b, from, to))),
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
            *n,
            args.iter().map(|a| rewrite(a, from, to)).collect(),
        ),
    }
}

// --- identity: a polynomial, and what it costs ------------------------------

pub(crate) type Poly = Vec<(i128, Vec<Term>)>;

fn term_key(t: &Term) -> String {
    format!("{t:?}")
}

/// Two coefficients of one monomial add, and the sum is refused rather than
/// clamped: a clamped coefficient would make two different polynomials compare
/// equal, which is the one thing a decision procedure may not do. The multiply
/// beside it refuses for the same reason, and the two agree on that.
fn push_mono(out: &mut Poly, c: i128, m: Vec<Term>) -> Option<()> {
    if c == 0 {
        return Some(());
    }
    for slot in out.iter_mut() {
        if slot.1 == m {
            slot.0 = slot.0.checked_add(c)?;
            return Some(());
        }
    }
    out.push((c, m));
    Some(())
}

/// Every coefficient of a polynomial, negated. This is what `Term::Neg` means to
/// the decision procedure: a sign on the whole polynomial, so `a - a` is
/// `[(1,[a]), (-1,[a])]`, which adds to nothing and `identity` closes.
fn negate(mut p: Poly) -> Poly {
    for slot in p.iter_mut() {
        slot.0 = -slot.0;
    }
    p
}

pub(crate) fn poly_of(add: &str, mul: &str, t: &Term) -> Option<Poly> {
    let mut out = match t {
        Term::App(f, args) if args.len() == 2 => match f.head() {
            Some(n) if n == add => {
                let mut out = poly_of(add, mul, &args[0])?;
                for (c, m) in poly_of(add, mul, &args[1])? {
                    push_mono(&mut out, c, m)?;
                }
                out
            }
            Some(n) if n == mul => {
                let left = poly_of(add, mul, &args[0])?;
                let right = poly_of(add, mul, &args[1])?;
                let mut out: Poly = Vec::new();
                for (c1, m1) in &left {
                    for (c2, m2) in &right {
                        let c = c1.checked_mul(*c2)?;
                        let mut m = m1.clone();
                        m.extend(m2.iter().cloned());
                        m.sort_by_cached_key(term_key);
                        push_mono(&mut out, c, m)?;
                    }
                }
                out
            }
            _ => vec![(1i128, vec![t.clone()])],
        },
        // The sign is the polynomial's, not an atom's: `Neg(x)` is every
        // coefficient of `x` negated. Falling to the atom arm below would make
        // `a - a` two atoms that never cancel, and `identity` would then refuse a
        // statement that is true - the worst failure this decision procedure can
        // have, because it reports a true equation as unprovable and says nothing.
        Term::Neg(inner) => negate(poly_of(add, mul, inner)?),
        // A tower of successors over a numeral is that numeral. Without this a
        // `Succ` falls to the atom arm below, `S 0` and `1` compare as different
        // atoms, and every law written with a numeral on one side and a successor
        // on the other is refused - `p + 1 = 1 + p` among them.
        Term::Succ(_) => {
            let mut depth = 0u128;
            let mut cur = t;
            while let Term::Succ(inner) = cur {
                depth = depth.checked_add(1)?;
                cur = inner;
            }
            match cur {
                Term::Lit(n) => {
                    let v = n.checked_add(depth)?;
                    if v == 0 { Vec::new() } else { vec![(v as i128, Vec::new())] }
                }
                // `S x` is `x + 1` by the definition, not an atom: `add(m, S 0)`
                // reduces to `S m`, so a successor over a term and that term plus one
                // are one polynomial. Falling to an atom here refused every identity
                // with a `+1` over a non-numeral on the left - `s(t)` compared as a
                // symbol against a sum that the definitions say it equals.
                other => {
                    let mut inner = poly_of("add", "mul", other)?;
                    push_mono(&mut inner, depth as i128, Vec::new())?;
                    inner
                }
            }
        }
        Term::Lit(n) => {
            if *n == 0 {
                Vec::new()
            } else {
                vec![(*n as i128, Vec::new())]
            }
        }
        // A binder is an atom. `identity` decides polynomial equations, and a
        // function is not a monomial: reading inside a `Lam` would compare two
        // bodies that differ only in a bound name, which is the one comparison this
        // decision procedure may not get wrong. Two binders are one atom when they
        // are the same term, and that is the whole of what `identity` says about
        // them.
        Term::Lam(..) => vec![(1i128, vec![t.clone()])],
        _ => vec![(1i128, vec![t.clone()])],
    };
    out.retain(|(c, _)| *c != 0);
    out.sort_by_cached_key(|(_, m)| m.iter().map(term_key).collect::<String>());
    Some(out)
}

/// One side of an `identity` refusal, as it was compared.
///
/// The polynomial when the side is one, and the reduced term when it is not, so a
/// reader can see which side failed to be a polynomial at all rather than only that
/// the two disagreed.
fn show_poly(term: &Term, poly: Option<&[(i128, Vec<Term>)]>) -> String {
    match poly {
        Some(p) => {
            let mut parts = Vec::new();
            for (c, m) in p {
                if m.is_empty() {
                    parts.push(format!("{c}"));
                } else {
                    let mono: Vec<String> = m.iter().map(crate::artifact::show_term).collect();
                    parts.push(format!("{c}*{}", mono.join("*")));
                }
            }
            if parts.is_empty() { "0".to_string() } else { parts.join(" + ") }
        }
        None => format!("not a polynomial: {}", crate::artifact::show_term(term)),
    }
}

/// The shape of a term's head: the function name and how many arguments it takes.
///
/// A variable or a literal has no head, and `(None, 0)` is its shape. Two terms with
/// different heads cannot be the same term at any substitution, so this is the key
/// the library search buckets by.
fn head_shape(t: &Term) -> (Option<&str>, usize) {
    match t {
        Term::App(f, args) => (f.head(), args.len()),
        _ => (None, 0),
    }
}

/// The library's entry conclusions, parsed once for the whole run.
///
/// Building this per goal would put 584 script parses on every `identity` that
/// failed, which is the whole cost of the search. It is built from the same
/// `include_str!` the library is read from, so an entry added to the file is in the
/// index without a second list to keep in step.
fn library_goals() -> &'static Vec<(String, Prop)> {
    static TABLE: std::sync::OnceLock<Vec<(String, Prop)>> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| {
        let text = include_str!("../library.proofs");
        let mut out = Vec::new();
        for entry in text.split("=== ").skip(1) {
            let Some(first) = entry.lines().next() else { continue };
            let name = first.trim().to_string();
            if name.is_empty() || name.contains(' ') {
                continue;
            }
            // Only the goal line is parsed, in a script of one step: parsing the
            // entry's whole body costs its steps again, and 584 of those measured
            // as the whole cost of the search - eight seconds on `probes --check`
            // for an index that reads one line per entry. A goal written over more
            // than one line does not parse here and is left out of the index, which
            // loses a closure and never a refusal.
            let Some(goal_line) = entry.lines().find(|l| l.starts_with("goal: ")) else {
                continue;
            };
            let one_step = format!("script 1\n{goal_line}\nsteps:\n  intros\n");
            let Ok(script) = crate::script::parse_text(&one_step) else { continue };
            let mut goal = script.goal;
            while let Prop::All(_, body) = goal {
                goal = *body;
            }
            out.push((name, goal));
        }
        out
    })
}

/// Whether `concl`, with its own variables read as wildcards, can be `goal`.
///
/// A filter and not a decision: the citation below is what proves the citation, and
/// this only keeps the search from running an entry's whole script to be told the
/// statement does not match. A filter that is too strict loses a closure and is
/// visible as a goal that used to close and does not; one that is too loose costs
/// time and nothing else.
fn matches_with_vars(
    concl: &Term,
    goal: &Term,
    bind: &mut BTreeMap<String, Term>,
) -> bool {
    match (concl, goal) {
        (Term::Var(n), g) => match bind.get(n.as_str()) {
            Some(t) => t == g,
            None => {
                bind.insert(n.clone().to_string(), g.clone());
                true
            }
        },
        (Term::Lit(x), Term::Lit(y)) => x == y,
        (Term::Name(x), Term::Name(y)) => x == y,
        (Term::Succ(x), Term::Succ(y)) | (Term::Neg(x), Term::Neg(y)) => {
            matches_with_vars(x, y, bind)
        }
        (Term::Sub(a1, b1), Term::Sub(a2, b2)) => {
            matches_with_vars(a1, a2, bind) && matches_with_vars(b1, b2, bind)
        }
        (Term::App(f1, a1), Term::App(f2, a2)) => {
            f1.head() == f2.head()
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| matches_with_vars(x, y, bind))
        }
        _ => false,
    }
}

/// Close the goal by an entry of the library, when one of them is this statement at
/// some substitution.
///
/// `identity` is a rule with no premises, so it cannot cite an entry: a citation is
/// its own step, and this is the tactic layer asking the library the question the
/// rule cannot. The search is a lookup by head shape - the goal's two sides and an
/// entry's two sides must have the same heads and the same arities - and the
/// substitution is the citation's own (`cite` refuses a statement that does not
/// match), so a wrong candidate costs one refusal. At most three candidates are
/// tried: the shapes that repeat across hundreds of entries are the algebraic laws,
/// and those are at the front of the file.
fn cite_from_library(env: &Env, goal: &Prop, hyps: &[Prop]) -> Option<Thm> {
    let Prop::Eq(a, b) = goal else { return None };
    let want = (head_shape(a), head_shape(b));
    if want.0 .0.is_none() && want.1 .0.is_none() {
        return None;
    }
    let mut tried = 0usize;
    for (name, concl) in library_goals() {
        let Prop::Eq(ca, cb) = concl else { continue };
        if (head_shape(ca), head_shape(cb)) != want {
            continue;
        }
        let mut bind = BTreeMap::new();
        if !(matches_with_vars(ca, a, &mut bind) && matches_with_vars(cb, b, &mut bind)) {
            continue;
        }
        tried += 1;
        if tried > 3 {
            break;
        }
        let Some(text) = crate::library::script(name) else { continue };
        let Ok(cited) = run_script(env, &text) else { continue };
        if let Ok(t) = cite(env, &cited, goal, hyps, name) {
            return Some(t);
        }
    }
    None
}

/// `|- a = b` when the two sides are one polynomial in the environment's `add`
/// and `mul`.
///
/// The rule reads the function table and nothing else: it looks for the entries
/// named `add` and `mul`, and with no such entry it proves nothing. The old
/// kernel did not have to look: `+` was a constructor. That is the price of the
/// new term language, and it is not a small one.
///
/// What the rule assumes is the definition, not a declaration beside it. It
/// decides equality as if `add` and `mul` were a commutative semiring, and a
/// table of clauses cannot say whether they are: an environment whose `add`
/// entry is not commutative would make this rule prove a false equation. The
/// environment that matters, `Env::nat()`, defines both by Peano recursion, so
/// there the assumption holds by construction.
/// `witness_intro`: the covering's witness, computed and then CHECKED.
///
/// A covering goal is `exists t. Q + t = Q0` under a frame of linear relations, and
/// the witness is `Q0 - Q` with the frame substituted in. `crate::witness` computes
/// it; this function does not trust the computation - it builds the body at the
/// witness and hands it to `identity`, which is the same check every other proof in
/// the tree passes. A witness that does not make the two sides one polynomial is an
/// `Error` and not a theorem, so the rule can be wrong and still prove nothing.
///
/// It is a rule and not a proof because the computation is not a proof: what the
/// kernel accepts is the equation `identity` closed, and the witness is only the
/// term the existential is spent on.
pub fn witness_intro(env: &Env, goal: &Prop) -> Result<Thm, Error> {
    let witness = crate::witness::witness(goal)
        .ok_or(Error::Shape("witness_intro: no witness for this goal"))?;
    let (name, body) = match goal {
        Prop::Exists(name, body) => (*name, body.as_ref().clone()),
        _ => {
            return Err(Error::Shape(
                "witness_intro: the goal is not an existential",
            ))
        }
    };
    let bind = std::collections::BTreeMap::from([(name.as_str().to_string(), witness.clone())]);
    let at = subst_prop(&body, &bind)?;
    let proof = identity(env, &at)?;
    exists_intro(env, goal, name.as_str(), &witness, &proof)
}

pub fn identity(env: &Env, goal: &Prop) -> Result<Thm, Error> {
    // TWO IDENTICAL SIDES ARE PROVED HERE, BEFORE ANY REDUCTION. They used to be
    // refused: `identity` normalised both sides first, and the normal form of
    // `a + 256` is a tower of 256 successors, so the depth bound refused a pair whose
    // two sides were the same term. Measured on 081ce5d8, `forall a. a + 255 = a + 255`
    // closed and `forall a. a + 256 = a + 256` was refused with "the head reduction
    // nests deeper than 512 steps"; `forall a. a * 256 = a * 256` was refused with
    // "the definition did not terminate". A pair whose sides are already the same term
    // needs no reduction at all: there is nothing to normalise towards, and no bound
    // on reducing a term can refuse a term it does not have to reduce. A pair that is
    // not identical pays one structural comparison and goes on exactly as it did, and
    // `prod(1,6) = prod(1,6)` is one `identity` step either way.
    if let Prop::Eq(a, b) = goal {
        if a == b {
            return conclude(env, "identity", &[], &[], env.expand(goal)?);
        }
    }
    for name in ["add", "mul"] {
        if env.fn_def(name).is_none() {
            return Err(Error::Refused(format!(
                "identity: the environment defines no `{name}`, so this rule has no arithmetic to read"
            )));
        }
    }
    // Two sides that are already the same term need no reduction at all: there is
    // nothing to normalise towards, and the answer is the goal itself. The check is
    // here and not after the reduction because the reduction is the expensive half -
    // measured on 081ce5d8, `forall a. a + 256 = a + 256` was refused by the depth
    // bound while the two sides were identical, and an identical pair cannot be
    // refused by a bound on reducing it. A pair that is not identical pays one
    // structural comparison and goes on exactly as it did.
    if let Prop::Eq(a, b) = goal {
        if a == b {
            return conclude(env, "identity", &[], &[], env.expand(goal)?);
        }
    }
    let goal = env.expand(goal)?;
    // The two polynomials, kept so a refusal can print them: "the two sides are not
    // one polynomial" is true and unhelpful, and it cost two agents a round trip
    // before it printed what it compared.
    let mut compared: Option<(String, String)> = None;
    // What the two reductions cost, written on the theorem at the end. `identity` is
    // the rule that decides a goal by computing, so this is the number that says how
    // much computing it took.
    let mut spent = 0usize;
    let same = match &goal {
        Prop::Eq(a, b) => {
            // A goal written as a polynomial needs no reduction to be decided, and
            // `Env::normal` on a side that is already in `add` and `mul` spends the
            // definitions' work to arrive at the term it started from. Measured on
            // the library: 130820 reductions before this, 27237 after, with 476
            // entries improved and none worse, and `proved`, `steps` and `aux_vars`
            // unmoved. It cannot accept a false statement - `poly_of` reads `add`
            // and `mul` as the operations the environment defines them to be and
            // every other head as an atom compared by its own text, so two equal
            // polynomials are two equal terms - and a side that is not a polynomial
            // falls through to the reduction below exactly as it did before.
            if let (Some(x), Some(y)) = (poly_of("add", "mul", a), poly_of("add", "mul", b)) {
                if x == y {
                    return Ok(with_reductions(
                        conclude(env, "identity", &[], &[], goal.clone())?,
                        0,
                    ));
                }
            }
            // Two stages, in this order: reduce each side with the environment's
            // definitions, then compare what is left as polynomials in `add` and
            // `mul`. The reduction is `Env::normal`, the same call `convert` made,
            // and it is bounded by `FUEL`: a definition that does not reduce is a
            // refusal, not a loop.
            let (a, left_spent) = env.normal(a)?;
            let (b, right_spent) = env.normal(b)?;
            spent = left_spent + right_spent;
            let pa = poly_of("add", "mul", &a);
            let pb = poly_of("add", "mul", &b);
            compared = Some((show_poly(&a, pa.as_deref()), show_poly(&b, pb.as_deref())));
            match (pa, pb) {
                (Some(x), Some(y)) => x == y,
                _ => false,
            }
        }
        _ => false,
    };
    if !same {
        return Err(Error::Refused(match compared {
            Some((left, right)) => format!(
                "identity: the two sides are not one polynomial. Left: {left}. Right: {right}"
            ),
            None => "identity: the goal is not an equation".to_string(),
        }));
    }
    Ok(with_reductions(conclude(env, "identity", &[], &[], goal)?, spent))
}

/// The equations the frame carries, both directions, as rewrite candidates.
///
/// Only a top-level equation is a candidate: a hypothesis that is a conjunction
/// or an implication is not one, and reading a part out of it would be a rule
/// this kernel does not have. The direction that shrinks the term comes first, so
/// both sides of a goal are pulled towards the same normal form instead of one
/// side being pushed away from it.
/// Whether two terms are the same polynomial.
///
/// The frame carries a hypothesis in the form the kernel normalised it to, and a script
/// writes the equation the way it reads: `R1p - R1m = (p + Xm) - Xp` in the source is
/// `R1p + Xp = (p + Xm) + R1m` in the frame, the same equation rearranged. `identity`
/// decides that question for a goal, so it decides it here too - one rule, one answer.
fn same_polynomial(env: &Env, a: &Term, b: &Term) -> bool {
    a == b || identity(env, &Prop::Eq(a.clone(), b.clone())).is_ok()
}

/// Whether two statements are the same equation up to the polynomial normal form.
///
/// The equation form of `same_polynomial`: two equations are one when their sides match
/// one for one, or when adding the far side to each side of the first gives the second -
/// `R1p - R1m = (p + Xm) - Xp` and `R1p + Xp = (p + Xm) + R1m` share no side and are the
/// same equation. `find_equation` decides the same question for a whole proposition, and
/// this is the two-statement form of it that a rule's side condition can ask.
fn same_statement(env: &Env, a: &Prop, b: &Prop) -> bool {
    // SIDE FOR SIDE AND NOT BY THE DIFFERENCE. `a = b` and `c = d` with `a + d = c + b`
    // have the same difference, and that is NOT the same statement: `1 = 1` and `2 = 2`
    // have the same difference and one does not state the other. `find_equation` uses
    // the difference form to FIND a hypothesis a script meant, where the wrong find is
    // caught when the rewritten conclusion is checked against the goal; a rule's side
    // condition has no such check after it, so it compares the two sides one at a time.
    match (a, b) {
        (Prop::Eq(l1, r1), Prop::Eq(l2, r2)) => {
            same_polynomial(env, l1, l2) && same_polynomial(env, r1, r2)
        }
        _ => false,
    }
}

/// The frame's statement of `want`, exact spelling first and the polynomial form second.
///
/// The equation half of `find_statement` is `same_statement` and not `find_equation`:
/// a rule's side condition has to compare statements that are the same, and the
/// difference form `find_equation` uses finds statements that are only the same
/// difference.
fn find_statement(env: &Env, hyps: &[Prop], want: &Prop) -> Option<Prop> {
    if let Some(h) = hyps.iter().rev().find(|h| **h == *want) {
        return Some(h.clone());
    }
    hyps.iter()
        .rev()
        .find(|h| same_statement(env, h, want))
        .cloned()
}

/// The frame's equation that states `want`, as the frame states it.
///
/// Exact first, because that is the step a reader wrote and it should keep its meaning;
/// then up to the polynomial normalisation, which is the case a rearranged spelling is.
fn find_equation(env: &Env, hyps: &[Prop], want: &Prop) -> Option<Prop> {
    if let Some(h) = hyps.iter().rev().find(|h| **h == *want) {
        return Some(h.clone());
    }
    let Prop::Eq(want_l, want_r) = want else {
        return None;
    };
    // `a = b` and `c = d` are the same equation when `a + d` and `c + b` are the same
    // polynomial: adding the far side to each side of one equation is a rearrangement
    // of it and nothing else. Comparing the sides one at a time is not enough -
    // `R1p - R1m = (p + Xm) - Xp` and `R1p + Xp = (p + Xm) + R1m` share no side - and
    // that is the case this fallback exists for.
    hyps.iter()
        .rev()
        .find(|h| match h {
            Prop::Eq(l, r) => {
                (same_polynomial(env, l, want_l) && same_polynomial(env, r, want_r))
                    || same_polynomial(
                        env,
                        &Term::add(l.clone(), want_r.clone()),
                        &Term::add(want_l.clone(), r.clone()),
                    )
            }
            _ => false,
        })
        .cloned()
}

fn frame_rewrites(hyps: &[Prop]) -> Vec<(Prop, Term, Term, bool)> {
    let mut out = Vec::new();
    for h in hyps {
        if let Prop::Eq(l, r) = h {
            if l == r {
                continue;
            }
            // The flag is how `subst_eq` has to read the hypothesis to rewrite in
            // this direction: forwards when the direction is the hypothesis's own,
            // backwards when it is the other one.
            if term_size(l) >= term_size(r) {
                out.push((h.clone(), l.clone(), r.clone(), false));
                out.push((h.clone(), r.clone(), l.clone(), true));
            } else {
                out.push((h.clone(), r.clone(), l.clone(), true));
                out.push((h.clone(), l.clone(), r.clone(), false));
            }
        }
    }
    out
}

/// THE ANSWER DEPENDS ON THE ORDER OF THE FRAME, and a reader who writes a proof
/// that closes in one context and is refused in another should read this before
/// looking for a bug in their own script. Three facts, all measured:
///
/// - The budget is TWO rewrites a side. A goal that needs three is refused.
/// - The scan starts at the FRONT of the rewrite list on every step, and
///   `frame_rewrites` builds that list in hypothesis order, both directions per
///   equation. So the first equation in the frame that matches wins, not the one
///   nearest the goal.
/// - Because the scan restarts, a rewrite can undo what the previous step did: with
///   `z = q*m` and `a + u = q*m` both in the frame, `z` becomes `q*m` and the next
///   step rewrites that straight back to `a + u`. The same goal closes at 56 kernel
///   steps with the second hypothesis absent and is refused with "the two sides are
///   not one polynomial" with it present.
///
/// A proof that wants a longer chain or a different one has to say so: order the
/// hypotheses it needs first, or take the intermediate as a `have` of its own, which
/// is one rewrite against a frame it controls. Widening the budget does not help -
/// measured at 32, eleven entries of the 708 stopped closing and four changed their
/// step counts, all upward - because the chain stops at the first rewrite that
/// applies and not at the first one that reaches the goal.
///
/// One side of a goal, rewritten with the frame's equations until none applies,
/// with the theorem that says the side is the term it ended at.
///
/// Every step is `subst_eq` over `refl`, so this is the chain a reader writes by
/// hand one `rewrite` at a time, and it carries the hypotheses it used. The
/// budget bounds it: a frame whose equations undo each other would otherwise
/// rewrite for ever, and the rearrangements in the library take one step.
fn rewrite_chain(
    env: &Env,
    rewrites: &[(Prop, Term, Term, bool)],
    side: &Term,
    budget: usize,
) -> Option<(Term, Thm)> {
    let mut cur = side.clone();
    let mut proof = refl(env, side).ok()?;
    // The terms this chain has already been through. A frame whose equation can
    // be read both ways undoes its own step, and without this the chain spends
    // its whole budget going back and forth and ends where it started.
    let mut seen = vec![side.clone()];
    for _ in 0..budget {
        let mut stepped = false;
        for (h, from, to, back) in rewrites {
            let next = rewrite(&cur, from, to);
            if next == cur {
                continue;
            }
            if seen.contains(&next) {
                continue;
            }
            let eq = assume(env, h).ok()?;
            let step = subst_eq(env, &eq, &refl(env, &cur).ok()?, Side::Right, *back).ok()?;
            proof = trans(env, &proof, &step).ok()?;
            seen.push(next.clone());
            cur = next;
            stepped = true;
            break;
        }
        if !stepped {
            break;
        }
    }
    Some((cur, proof))
}

/// `|- goal` from the frame: rewrite a side with the frame's equations and decide
/// the two sides as one polynomial.
///
/// This is the step a reader writes by hand - `have h : ...`, `rewrite_in`,
/// `identity` - and it is here because the decision procedure was reading the
/// goal alone: `q + q = r` under `2*q = r` is one polynomial after one rewrite,
/// and `identity` refused it because the frame was not part of what it read.
///
/// Nothing new is assumed: the theorem is a chain of `refl`, `subst_eq`, `sym`
/// and `trans` around an `identity`, so it carries the hypotheses it used and the
/// rule list does not grow. One rewrite on one side is tried first, because that
/// is the shape a rearrangement has and every rewrite on a side the goal did not
/// need is steps the proof pays for; a chain of up to two rewrites a side is the
/// fallback.
fn close_by_frame(env: &Env, hyps: &[Prop], goal: &Prop) -> Option<Thm> {
    let Prop::Eq(a, b) = goal else {
        return None;
    };
    let rewrites = frame_rewrites(hyps);
    if rewrites.is_empty() {
        return None;
    }
    let target = env.expand(goal).ok()?;
    // One rewrite, on one side.
    for on_left in [true, false] {
        let side = if on_left { a } else { b };
        for (h, from, to, back) in &rewrites {
            let next = rewrite(side, from, to);
            if next == *side {
                continue;
            }
            let eq = assume(env, h).ok()?;
            let step = subst_eq(env, &eq, &refl(env, side).ok()?, Side::Right, *back).ok()?;
            let other = refl(env, if on_left { b } else { a }).ok()?;
            let (left_term, left_proof, right_term, right_proof) = if on_left {
                (next, step, b.clone(), other)
            } else {
                (a.clone(), other, next, step)
            };
            if let Some(t) = assemble(env, &left_term, &left_proof, &right_term, &right_proof, &target)
            {
                return Some(t);
            }
        }
    }
    // A chain on each side.
    let (a_nf, a_proof) = rewrite_chain(env, &rewrites, a, 2)?;
    let (b_nf, b_proof) = rewrite_chain(env, &rewrites, b, 2)?;
    if let Some(t) = assemble(env, &a_nf, &a_proof, &b_nf, &b_proof, &target) {
        return Some(t);
    }
    None
}

/// The four rules that turn "the two sides are one polynomial at these two
/// terms" into a theorem about the goal: `identity` at the pair, `sym` for the
/// side that was rewritten, and two `trans`.
fn assemble(
    env: &Env,
    left_term: &Term,
    left_proof: &Thm,
    right_term: &Term,
    right_proof: &Thm,
    target: &Prop,
) -> Option<Thm> {
    let middle = identity(env, &Prop::Eq(left_term.clone(), right_term.clone())).ok()?;
    let back = sym(env, right_proof).ok()?;
    let tail = trans(env, &middle, &back).ok()?;
    let t = trans(env, left_proof, &tail).ok()?;
    // The conclusion has to be the goal and not a term that happens to be equal
    // to it: a chain that ends somewhere else is not a proof of this statement.
    if t.concl() == target { Some(t) } else { None }
}

/// `induction_on`: the case principle for the naturals, as a primitive.
///
/// From `|- p[0]` and `|- all n. p -> p[S n]` conclude `|- all n. p`. The rule has
/// one premise per constructor of `Nat`: `zero` is the base, and `succ` is the
/// step, which is handed the value it steps from and its own instance of `p`.
/// That is what makes it an eliminator - it reads the constructor a variable
/// stands for, which nothing else in this kernel does.
///
/// The step's binder is the caller's: the rule reads the shape and compares the
/// body at the successor with `p` renamed, so a step written with `i` is the same
/// step as one written with `n`.
///
/// This is the rule `nat_strong_ind` was standing in for. The strong form is the
/// weak form at an accumulated property, `all m. m <= n -> p m`, so it follows
/// from this one rather than being a second primitive.
pub fn induction_on(env: &Env, name: &str, p: &Prop, base: &Thm, step: &Thm) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    check_prop_names(env, &p)?;
    let at_zero = env.expand(&subst_var(&p, name, &Term::Lit(0))?)?;
    if base.concl() != &at_zero {
        return Err(Error::Mismatch(
            "induction_on: the base is not the body at zero",
        ));
    }
    // A premise of the property is an assumption the branch is entitled to: the
    // property is `H -> body` when the frame is carried into it, so the branch at
    // the successor is asked for `H[S n] -> body[S n]` and assuming `H[S n]` is
    // assuming exactly what the property demands. What the guard refuses is an
    // assumption about the variable that the property does not ask for, because
    // that is a proof of the property at one value pretending to be the property.
    //
    // Measured before this was narrowed: a script whose every branch closed was
    // rejected - `forall a k. S(a) + k = 1 -> S(a) = 1`, `cases k`, both branches
    // closed - because the successor branch assumed `S(a) + S(k) = 1`, which is a
    // premise of the property and therefore sound to assume.
    let demanded = |p: &Prop| -> Vec<Prop> {
        let mut out = Vec::new();
        let mut at = p;
        while let Prop::Imp(a, b) = at {
            out.push((**a).clone());
            at = b;
        }
        out
    };
    let at_zero_demanded = demanded(&at_zero);
    if base
        .hyps
        .iter()
        .any(|h| mentions_prop(h, name) && !at_zero_demanded.contains(h))
    {
        return Err(Error::Shape(
            "induction_on: a hypothesis of the base mentions the variable being inducted on",
        ));
    }
    let at_succ_demanded = demanded(&env.expand(&subst_var(&p, name, &Term::succ(Term::var(name)))?)?);
    if step
        .hyps
        .iter()
        .any(|h| mentions_prop(h, name) && !at_succ_demanded.contains(h))
    {
        return Err(Error::Shape(
            "induction_on: a hypothesis of the step mentions the variable being inducted on",
        ));
    }
    let body = match step.concl() {
        Prop::All(x, body) if x == name => &**body,
        Prop::All(..) => {
            return Err(Error::Mismatch(
                "induction_on: the step is a universal over a variable that is not the one being inducted on",
            ))
        }
        _ => return Err(Error::Shape("induction_on: the step is not a universal")),
    };
    let (from, to) = match body {
        Prop::Imp(a, b) => (&**a, &**b),
        _ => return Err(Error::Shape("induction_on: the step is not an implication")),
    };
    if from != &p {
        return Err(Error::Mismatch(
            "induction_on: the step's hypothesis is not the body",
        ));
    }
    let at_succ = env.expand(&subst_var(&p, name, &Term::succ(Term::var(name)))?)?;
    if to != &at_succ {
        return Err(Error::Mismatch(
            "induction_on: the step does not conclude the body at the successor",
        ));
    }
    let mut out = conclude(
        env,
        "induction_on",
        &[base, step],
        &[],
        Prop::All(intern(name), Box::new(p)),
    )?;
    out.aux += 1;
    Ok(out)
}

/// A case of [`elim_var`]: one constructor of the type being eliminated, and a closed
/// theorem that its induction step holds.
pub struct VarCase<'a> {
    /// The constructor of the type being eliminated.
    pub ctor: String,
    /// One name per argument of that constructor, in the declaration's order.
    pub binders: Vec<String>,
    /// A closed theorem: `P(r1) -> ... -> P(rn) -> P(ctor(binders))`, one arrow per
    /// recursive argument, outermost first, in the declaration's order.
    pub thm: &'a Thm,
}

/// `elim_var`: the induction principle of a declared type, at the binder that names a
/// value of it.
///
/// `elim_closed` splits a value the caller can see. This one concludes
/// `forall xs : T. P(xs)` from one case per constructor of `T`, which is a statement
/// the kernel could not write until the binder carried a type: `forall xs : List.` is
/// an `AllTy`, and before it existed the only universal this kernel had quantified over
/// naturals.
///
/// THE INDUCTION HYPOTHESIS IS AN ARROW IN THE CASE'S CONCLUSION, NOT A HYPOTHESIS OF
/// THE CASE, and the difference is the difference between this rule and a false one. A
/// case that merely assumed `P(r)` would leave that assumption standing while the
/// conclusion bound `r` free - which proves `forall xs. P(xs)` from `P(xs)`. So a case
/// must be closed, and its conclusion must be the arrows themselves: at a constructor
/// with no recursive argument there are none, and the case is `P(ctor(binders))`.
///
/// The order the arrows are read in is the declaration's, which is the order
/// [`crate::data::Signature::recursive_args`] gives: a case written for a different
/// order is refused rather than matched loosely.
pub fn elim_var(
    env: &Env,
    data: &crate::data::Env,
    ty: &str,
    var: &str,
    p: &Prop,
    cases: &[VarCase],
) -> Result<Thm, Error> {
    let sig = match data.signature(ty) {
        Some(sig) => sig.clone(),
        None => {
            return Err(Error::Refused(format!(
                "elim_var: `{ty}` is not a declared type"
            )))
        }
    };
    let p = env.expand(p)?;
    check_prop_names(env, &p)?;
    let mut premises: Vec<&Thm> = Vec::new();
    for declared in &sig.ctors {
        let Some(case) = cases.iter().find(|case| case.ctor == declared.name) else {
            return Err(Error::Refused(format!(
                "elim_var: no case for the constructor `{}` of `{ty}`, and the principle has one case per constructor",
                declared.name
            )));
        };
        if case.binders.len() != declared.args.len() {
            return Err(Error::Refused(format!(
                "elim_var: the case for `{}` binds {} name(s) and the constructor takes {}",
                declared.name,
                case.binders.len(),
                declared.args.len()
            )));
        }
        if !case.thm.hyps().is_empty() {
            return Err(Error::Mismatch(
                "elim_var: the case is not closed - its induction hypotheses are arrows in its conclusion, not hypotheses it carries",
            ));
        }
        let applied = data.normalize(&Term::sym(
            declared.name.clone(),
            case.binders.iter().map(|b| Term::var(b)).collect(),
        ))?;
        let mut want = subst_var(&p, var, &applied)?;
        for at in sig.recursive_args(declared).iter().rev() {
            let ih = subst_var(&p, var, &Term::var(&case.binders[*at]))?;
            want = Prop::Imp(Box::new(ih), Box::new(want));
        }
        if case.thm.concl() != &want {
            return Err(Error::Mismatch(
                "elim_var: the case does not conclude the induction step for its constructor: the motive at the constructor, under one arrow per recursive argument in the declaration's order",
            ));
        }
        premises.push(case.thm);
    }
    for case in cases {
        if sig.ctor(&case.ctor).is_none() {
            return Err(Error::Refused(format!(
                "elim_var: `{}` is not a constructor of `{ty}`",
                case.ctor
            )));
        }
    }
    let concl = Prop::AllTy(intern(var), intern(ty), Box::new(p));
    let mut out = conclude(env, "elim_var", &premises, &[], concl)?;
    out.aux += 1;
    Ok(out)
}


/// The constructor a term is, written or reduced.
///
/// A term of a declared type is written either as the constructor applied to its
/// arguments - `cons(a, nil)` - or as what that application reduces to. The second
/// spelling is the one that matters for a type whose constructors are the kernel's own
/// numerals: `succ(succ(zero))` is `S(S 0)`, and the head of that term is `Succ` and not
/// a name. The rule reads both by asking the environment what each constructor builds
/// and matching that shape against the term.
fn split_ctor(
    data: &crate::data::Env,
    sig: &crate::data::Signature,
    t: &Term,
) -> Option<(String, Vec<Term>)> {
    if let Term::Name(name) = t {
        if sig.ctor(name.as_str()).is_some() {
            return Some((name.clone().to_string(), Vec::new()));
        }
    }
    if let Term::App(head, args) = t {
        if let Term::Name(name) = head.as_ref() {
            if sig.ctor(name.as_str()).is_some() {
                return Some((name.clone().to_string(), args.clone()));
            }
        }
    }
    for ctor in &sig.ctors {
        let placeholders: Vec<Term> = (0..ctor.args.len())
            .map(|at| Term::var(&format!("_{at}")))
            .collect();
        let applied = data
            .normalize(&Term::sym(ctor.name.clone(), placeholders))
            .ok()?;
        if let Some(args) = unify_placeholders(&applied, t) {
            return Some((ctor.name.clone(), args));
        }
    }
    None
}

/// The arguments `t` gives the placeholders in `pattern`, when the two are the same
/// shape.
fn unify_placeholders(pattern: &Term, t: &Term) -> Option<Vec<Term>> {
    match pattern {
        Term::Var(name) if name.as_str().starts_with('_') => Some(vec![t.clone()]),
        Term::Succ(a) => match t {
            Term::Succ(b) => unify_placeholders(a, b),
            _ => {
                sigha_base::law!(catchall);
                None
            },
        },
        Term::Lit(a) => match t {
            Term::Lit(b) if a == b => Some(Vec::new()),
            _ => {
                sigha_base::law!(catchall);
                None
            },
        },
        Term::Name(a) => match t {
            Term::Name(b) if a == b => Some(Vec::new()),
            _ => {
                sigha_base::law!(catchall);
                None
            },
        },
        Term::App(f, args) => match t {
            Term::App(g, other) if args.len() == other.len() => {
                let mut out = unify_placeholders(f, g)?;
                for (a, b) in args.iter().zip(other) {
                    out.extend(unify_placeholders(a, b)?);
                }
                Some(out)
            }
            _ => {
                sigha_base::law!(catchall);
                None
            },
        },
        _ => {
            sigha_base::law!(catchall);
            None
        },
    }
}

/// One case of [`elim_closed`]: the constructor it is about, the names its arguments
/// are bound to, and the theorem that proves the motive at that constructor.
pub struct ClosedCase<'a> {
    /// The constructor of the type being eliminated.
    pub ctor: String,
    /// One name per argument of that constructor, in the declaration's order.
    pub binders: Vec<String>,
    /// A theorem whose conclusion is the motive at `ctor(binders)` and whose hypotheses
    /// are the motive at the binders of the recursive arguments.
    pub thm: &'a Thm,
}

/// `elim_closed`: the motive at a closed value of a declared inductive type.
///
/// A case split on a value and not induction. This kernel registers every variable as
/// `Nat`, because the `forall` binder carries no type, so a variable of a declared type
/// cannot be named yet: what a closed value of the type can be is a constructor at
/// closed arguments, and that is what this rule reads. One case per constructor, the
/// case's hypotheses at the recursive arguments discharged by this same rule at those
/// arguments, and the conclusion is the motive at the term.
///
/// **One normalization and then a refusal.** The term is normalized once, and a term
/// whose head is not a constructor of `ty` after that is refused - not normalized again
/// until a head appears. A loop that searches for a head is a bound nobody recorded, and
/// `gates/trust.tsv` counts exactly the bounds nobody recorded: the refusal is what keeps
/// that count at zero, and it is a refusal and not a restriction, because a closed term
/// of a declared type that does not reduce to a constructor is a term of no value.
///
/// The variable case is not here and the refusal says so: when the binder carries a type,
/// the term to eliminate can be a variable, and that is one more arm in `head` below and
/// not a second rule.
pub fn elim_closed(
    env: &Env,
    data: &crate::data::Env,
    ty: &str,
    var: &str,
    p: &Prop,
    cases: &[ClosedCase],
    t: &Term,
) -> Result<Thm, Error> {
    let sig = match data.signature(ty) {
        Some(sig) => sig.clone(),
        None => {
            return Err(Error::Refused(format!(
                "elim_closed: `{ty}` is not a declared type"
            )))
        }
    };
    let p = env.expand(p)?;
    check_prop_names(env, &p)?;
    let t = data.normalize(t)?;
    if let Term::Var(name) = &t {
        return Err(Error::Refused(format!(
            "elim_closed: `{name}` is a variable, and this rule splits a value it can see - a constructor at a term. A variable of `{ty}` is eliminated by `elim_var`, which concludes `forall {name} : {ty}.` from one case per constructor; this rule is the closed-value arm and stays it"
        )));
    }
    let Some((ctor, args)) = split_ctor(data, &sig, &t) else {
        return Err(Error::Refused(format!(
            "elim_closed: `{}` does not normalize to a constructor of `{ty}`, and this rule does not normalize again to look for one",
            crate::show::show_term(&t)
        )));
    };
    let Some(declared) = sig.ctor(&ctor).cloned() else {
        return Err(Error::Refused(format!(
            "elim_closed: `{ctor}` is not a constructor of `{ty}`"
        )));
    };
    if declared.args.len() != args.len() {
        return Err(Error::Refused(format!(
            "elim_closed: `{ctor}` takes {} argument(s) and is applied to {}",
            declared.args.len(),
            args.len()
        )));
    }
    let Some(case) = cases.iter().find(|case| case.ctor == ctor) else {
        return Err(Error::Refused(format!(
            "elim_closed: no case for the constructor `{ctor}`"
        )));
    };
    if case.binders.len() != args.len() {
        return Err(Error::Refused(format!(
            "elim_closed: the case for `{ctor}` binds {} name(s) and the constructor takes {}",
            case.binders.len(),
            args.len()
        )));
    }
    // The constructor at the case's own binders, in the shape the environment gives it:
    // a declared type whose constructors are the kernel's numerals is applied and then
    // read back as a numeral, so a case written at `S n` matches a constructor called
    // `succ`.
    let applied = data.normalize(&Term::sym(
        ctor.clone(),
        case.binders.iter().map(|b| Term::var(b)).collect(),
    ))?;
    let at_binders = subst_var(&p, var, &applied)?;
    if case.thm.concl() != &at_binders {
        return Err(Error::Mismatch(
            "elim_closed: the case does not conclude the motive at its own constructor and binders",
        ));
    }
    let recursive = sig.recursive_args(&declared);
    let mut demanded = Vec::new();
    for at in &recursive {
        demanded.push(subst_var(&p, var, &Term::var(&case.binders[*at]))?);
    }
    for want in &demanded {
        if !case.thm.hyps().contains(want) {
            return Err(Error::Mismatch(
                "elim_closed: the case does not carry the motive at a recursive argument as a hypothesis",
            ));
        }
    }
    let mut smaller: Vec<Thm> = Vec::new();
    for at in &recursive {
        let ih = elim_closed(env, data, ty, var, &p, cases, &args[*at])?;
        let want = subst_var(&p, var, &args[*at])?;
        if ih.concl() != &want {
            return Err(Error::Mismatch(
                "elim_closed: the case at a recursive argument does not conclude the motive there",
            ));
        }
        smaller.push(ih);
    }
    let mut premises: Vec<&Thm> = vec![case.thm];
    for ih in &smaller {
        premises.push(ih);
    }
    let concl = subst_var(&p, var, &t)?;
    let mut out = conclude(env, "elim_closed", &premises, &demanded, concl)?;
    out.aux += 1;
    Ok(out)
}

/// `nat_strong_ind`: from `|- all n. (all m. m < n -> p[m]) -> p` conclude
/// `|- all n. p`.
///
/// One uniform step and no base case: at `0` the hypothesis is vacuous, so the
/// case at `0` is the step at `0`. `m < n` is the existential the page decides,
/// `exists k. S m + k = n`, and this rule does not add an order to the kernel.
/// The step's binders are the caller's: the rule reads the shape and compares the
/// body at the inner variable with `p` renamed, so a step written with `i` and
/// `j` is the same step as one written with `m` and `k`.
///
/// Ordinary induction does not follow from this rule in this kernel, and the
/// reason is not that the derivation is awkward: it needs a case split on whether
/// a variable is `0` or a successor, and nothing among the rules decides which
/// constructor a variable is. A rule that does is a different rule, and it is not
/// here.
/// `nat_lt_dec`: `a < b \/ not (a < b)`, for any two terms of this sort.
///
/// This is a decision on the order of the naturals and nothing wider. It is a
/// theorem of the naturals and not an assumption: `a < b` is `exists k. a + S k = b`,
/// and for every pair of naturals exactly one of the two disjuncts holds, so a rule
/// that concludes the disjunction cannot prove anything false. It is not like the
/// instance match in `imp_elim`, which needs its three tests because a wrong
/// instantiation is a wrong theorem - there is no false instance of this rule to
/// guard against, and it needs no test of that kind. What it does need is a test
/// that it concludes the statement it says, which is the only thing that can go
/// wrong in writing it down.
///
/// It is a `Prop` and not a computation: the rule hands back a theorem whose
/// conclusion is the disjunction, so a script can put it in the frame and split it
/// with `or_elim`, the way `cite le_total` does. Nothing about it decides which
/// disjunct holds at a term; that is what the split is for.
///
/// The order it decides is `lt`, written `exists k. a + S k = b`. `le` is
/// `exists k. a + k = b`, and the two are different statements: `a <= b` is
/// reflexive and this is not.
pub fn nat_lt_dec(env: &Env, a: &Term, b: &Term) -> Result<Thm, Error> {
    env.check_term(a)?;
    env.check_term(b)?;
    let lt = Prop::Exists(intern("k"),
        Box::new(Prop::Eq(
            Term::add(a.clone(), Term::succ(Term::var("k"))),
            b.clone(),
        )),
    );
    let concl = Prop::Or(Box::new(lt.clone()), Box::new(Prop::Imp(Box::new(lt), Box::new(Prop::False))));
    conclude_citation(env, "nat_lt_dec", concl, Vec::new())
}

/// `divmod(a, k)`: the quotient, the remainder and the gap, computed at two numerals.
///
/// The conclusion is `a = q*k + r /\\ r + 1 + w = k`, with the three numerals written
/// out. `w` is the gap between the remainder and the divisor, which is the form the
/// surface can use without a subtraction: `r + 1 + w = k` says `r < k` and says how
/// much room is left, and it is the shape the library's own division entries carry.
///
/// THE RULE CHECKS ITS OWN ARITHMETIC BEFORE IT RETURNS. Both equations are computed
/// from `a` and `k` and then checked against them, so a mistake in this function is a
/// refusal and not a false theorem: the conclusion is a claim about numerals and the
/// numbers in it are read back off the division that produced them.
///
/// The divisor is checked first. `k = 0` is a named refusal and not a panic: there is
/// no quotient, and a rule that divided by zero would be a rule that answers a
/// question with no answer.
pub fn divmod(env: &Env, a: &Term, k: &Term) -> Result<Thm, Error> {
    env.check_term(a)?;
    env.check_term(k)?;
    let (Term::Lit(a), Term::Lit(k)) = (a, k) else {
        return Err(Error::Shape(
            "divmod: both arguments have to be numerals, and one of them is not",
        ));
    };
    if *k == 0 {
        return Err(Error::Shape(
            "divmod: the divisor is zero, and this kernel has no quotient by zero",
        ));
    }
    let q = *a / *k;
    let r = *a % *k;
    let w = *k - r - 1;
    let Some(product) = q.checked_mul(*k).and_then(|p| p.checked_add(r)) else {
        return Err(Error::Shape("divmod: the quotient overflows u128"));
    };
    if product != *a {
        return Err(Error::Shape("divmod: the quotient does not multiply back to the dividend"));
    }
    if r + 1 + w != *k {
        return Err(Error::Shape("divmod: the remainder and the gap do not add up to the divisor"));
    }
    // The conclusion is the existential the library's own division entries carry,
    // with the three witnesses written in: `exists q. exists r. exists w.
    // (a = q*k + r /\ r + 1 + w = k)`. A caller `obtain`s the witnesses and works
    // with them; a conclusion of two equations with the numerals baked in would make
    // the rule readable and unusable.
    let body = Prop::And(
        Box::new(Prop::Eq(
            Term::lit(*a),
            Term::add(Term::mul(Term::lit(q), Term::lit(*k)), Term::lit(r)),
        )),
        Box::new(Prop::Eq(
            Term::add(Term::succ(Term::lit(r)), Term::lit(w)),
            Term::lit(*k),
        )),
    );
    conclude_citation(env, "divmod", body, Vec::new())
}

/// `neg(a)`: the double negation collapses to the term.
///
/// The kernel is over the naturals, `Sub` truncates at zero and a `Lit` is a `u128`,
/// so a negative is a `Neg` node and nothing else. This rule is what makes that node
/// compute: `-(-a)` is `a`, and the rule returns that equation after checking it
/// against the environment's own normal form rather than asserting it. A `Neg` of a
/// numeral is a canonical form - there is no numeral to fold it into - and the rule's
/// statement is the same for a numeral and for a variable, because the collapse does
/// not read the term under it.
///
/// WHY A RULE WHEN `identity` ALREADY CLOSES THESE LAWS: the rules are the kernel's
/// own surface, and the tactic layer is what spends them. Measured, `-(-a) = a`,
/// `-(3) + 3 = 0` and `-(3) + 4 = 1` are one `identity` step each today, so this adds
/// a named step an artifact can carry and not a capability. The owner's decision put
/// it in the kernel; it is not a gain and the commit does not claim one.
pub fn neg(env: &Env, a: &Term) -> Result<Thm, Error> {
    env.check_term(a)?;
    let lhs = Term::Neg(Box::new(Term::Neg(Box::new(a.clone()))));
    let (l, left_spent) = env.normal(&lhs)?;
    let (r, right_spent) = env.normal(a)?;
    let mut spent = left_spent + right_spent;
    if l != r {
        return Err(Error::Shape(
            "neg: the double negation did not collapse to the term, so the rule has nothing to state",
        ));
    }
    // The canonical form of a negative numeral is the `Neg` node itself: there is no
    // numeral to fold it into, because `Lit` is a `u128` and a negative is not one of
    // its values. The rule checks that rather than asserting it - the normal form of
    // `Neg(Lit n)` has to be `Neg(Lit n)` and not something else the reducer might
    // grow - so a later change to the reducer is a refusal here and not a rule that
    // silently states a different shape.
    if let Term::Lit(_) = a {
        let one = Term::Neg(Box::new(a.clone()));
        let (n, numeral_spent) = env.normal(&one)?;
        spent += numeral_spent;
        if n != one {
            return Err(Error::Shape(
                "neg: the negative of a numeral did not stay the canonical `Neg` node",
            ));
        }
    }
    Ok(with_reductions(
        conclude_citation(env, "neg", Prop::Eq(lhs, a.clone()), Vec::new())?,
        spent,
    ))
}

/// Whether a term has a variable anywhere in it.
///
/// `eval` is about closed numerals, and "closed" is a property of the term and not of
/// its head: `add(2, 3)` is closed and `add(x, 3)` is not, and the difference is the
/// variable inside. The rule refuses the second rather than reducing it to a stuck
/// call, because a stuck call is not a numeral and a rule that returned one would be
/// claiming a computation that did not happen.
fn mentions_a_variable(t: &Term) -> bool {
    match t {
        Term::Var(_) => true,
        Term::App(f, args) => mentions_a_variable(f) || args.iter().any(mentions_a_variable),
        Term::Succ(a) | Term::Neg(a) => mentions_a_variable(a),
        Term::Sub(a, b) => mentions_a_variable(a) || mentions_a_variable(b),
        Term::Lam(_, body) => mentions_a_variable(body),
        Term::Lit(_) | Term::Name(_) => false,
    }
}

/// `eval(t)`: a closed expression and the numeral it is.
///
/// The conclusion is `t = <numeral>`, with the numeral read off the environment's own
/// normal form. The rule refuses a term with a variable in it: a normal form that is
/// still a call is not a numeral, and returning `t = t` for one would be a rule that
/// claims to have computed something it did not.
///
/// WHAT IT ADDS, MEASURED: nothing `identity` cannot do. Seventy-seven closed
/// expressions - numerals, sums, products, nested sums and products - were run through
/// both, and all seventy-seven close with each, with the numeral the rule reports
/// agreeing with the environment's normal form every time. What the rule restores is
/// the `NUMERAL` list, which is empty on purpose today because the numeral rule left
/// with the library at `333e7b89`.
pub fn eval(env: &Env, t: &Term) -> Result<Thm, Error> {
    env.check_term(t)?;
    if mentions_a_variable(t) {
        return Err(Error::Shape(
            "eval: the term has a variable in it, and only a closed expression evaluates to a numeral",
        ));
    }
    let (normal, spent) = env.normal(t)?;
    let Term::Lit(n) = normal else {
        return Err(Error::Shape(
            "eval: the term has no numeral value, so there is nothing to evaluate to",
        ));
    };
    Ok(with_reductions(
        conclude_citation(env, "eval", Prop::Eq(t.clone(), Term::lit(n)), Vec::new())?,
        spent,
    ))
}

pub fn nat_strong_ind(env: &Env, name: &str, p: &Prop, step: &Thm) -> Result<Thm, Error> {
    let p = env.expand(p)?;
    check_prop_names(env, &p)?;
    if step.hyps.iter().any(|h| mentions_prop(h, name)) {
        return Err(Error::Shape(
            "nat_strong_ind: a hypothesis mentions the variable being inducted on",
        ));
    }
    let body = match step.concl() {
        Prop::All(x, body) if x == name => &**body,
        Prop::All(..) => {
            return Err(Error::Mismatch(
                "nat_strong_ind: the step is a universal over a variable that is not the one being inducted on",
            ))
        }
        _ => return Err(Error::Shape("nat_strong_ind: the step is not a universal")),
    };
    let (ih, at_n) = match body {
        Prop::Imp(a, b) => (&**a, &**b),
        _ => return Err(Error::Shape("nat_strong_ind: the step is not an implication")),
    };
    if at_n != &p {
        return Err(Error::Mismatch(
            "nat_strong_ind: the step does not conclude the body at the variable",
        ));
    }
    let (m, below, at_m) = match ih {
        Prop::All(m, inner) => match &**inner {
            Prop::Imp(a, b) => (m, &**a, &**b),
            _ => {
                return Err(Error::Shape(
                    "nat_strong_ind: the hypothesis is not an implication",
                ))
            }
        },
        _ => {
            return Err(Error::Shape(
                "nat_strong_ind: the hypothesis is not a universal",
            ))
        }
    };
    let want_at_m = env.expand(&subst_var(&p, name, &Term::var(m.as_str()))?)?;
    if at_m != &want_at_m {
        return Err(Error::Mismatch(
            "nat_strong_ind: the hypothesis is not the body at the smaller variable",
        ));
    }
    let k = match below {
        Prop::Exists(k, _) if k != m && k != name => k,
        Prop::Exists(..) => {
            return Err(Error::Shape(
                "nat_strong_ind: the witness of `m < n` is named like the variable it compares",
            ))
        }
        _ => {
            return Err(Error::Shape(
                "nat_strong_ind: `m < n` is not an existential, and this rule reads the existential spelling",
            ))
        }
    };
    let want_below = Prop::Exists(
        *k,
        Box::new(Prop::Eq(
            Term::add(Term::succ(Term::var(m.as_str())), Term::var(k.as_str())),
            Term::var(name),
        )),
    );
    if below != &env.expand(&want_below)? {
        return Err(Error::Mismatch(
            "nat_strong_ind: the hypothesis is not `m < n`, spelled `exists k. S m + k = n`",
        ));
    }
    let mut out = conclude(
        env,
        "nat_strong_ind",
        &[step],
        &[],
        Prop::All(intern(name), Box::new(p)),
    )?;
    out.aux += 1;
    Ok(out)
}

// --- What the tree used to get from a rule, now derived ---------------------

/// The head of a constructor term: the successor, or a numeral.
///
/// These two are the kernel's constructors, because the naturals are the only
/// type it has values of. `Name("zero")` is the numeral zero in an environment
/// that says so, and a name that is not that is not a constructor: a defined
/// function is a computation, and two computations that are written differently
/// are not thereby different values.
fn constructor_head(env: &Env, t: &Term) -> Result<(String, Vec<Term>), Error> {
    match t {
        Term::Succ(inner) => Ok(("S".to_string(), vec![(**inner).clone()])),
        // A numeral is `S`-headed and not a constructor of its own. `2` and
        // `S(S(0))` are one value, and a rule that gave them different heads read
        // `S(S(i)) = 2` as two different constructors and concluded `False` from a
        // statement that is true at `i = 0`. One successor is unfolded per read, so
        // the rule stays the one-level rule it is and the two spellings of a number
        // compare as what they are.
        Term::Lit(0) => Ok(("0".to_string(), Vec::new())),
        Term::Lit(n) => Ok(("S".to_string(), vec![Term::Lit(n - 1)])),
        Term::Name(name) if env.zero_is_nat && name == "zero" => Ok(("0".to_string(), Vec::new())),
        // The naturals have no negative values, so a negated side is not a
        // constructor and is refused by name: the polynomial is what decides an
        // equation with a sign in it, and not the two constructor heads.
        Term::Neg(inner) => Err(Error::Refused(format!(
            "nat_no_confusion: `Neg({})` is a sign and not a constructor of the naturals: \
             a negated side is decided by the polynomial and not by the two constructor heads",
            crate::show::show_term(inner)
        ))),
        _ => Err(Error::Refused(format!(
            "nat_no_confusion: `{t:?}` is not a constructor term, and this rule reads the two \
             constructor heads of an equation and nothing else: two terms written differently are \
             not thereby different values, so a rule that compared shapes would refuse `a + b = b + a`"
        ))),
    }
}

/// `nat_no_confusion`: the eliminator for an equation between constructor terms.
///
/// From `|- c(a..) = d(b..)`: when `c` and `d` are different constructors the rule
/// concludes `False`, and when they are the same constructor it concludes the
/// componentwise equalities of the arguments. One rule, and the three facts it is
/// the eliminator for come out of it: `S(a) = S(b)` gives `a = b`, `S(a) = 0` gives
/// `False`, and two different numerals give `False`.
///
/// A numeral is read as the successor it is, so `S(a) = 2` is `S(a) = S(1)` and
/// gives `a = 1`, and `S(S(i)) = 2` gives `S(i) = 1` rather than a falsehood: the
/// two sides are the same constructor and the difference is in the argument.
///
/// It keys on the heads and on nothing else. `a + b` and `b + a` are different
/// terms and the same value, so a rule that read the shapes of the two sides would
/// conclude a falsehood from a true equation; this one refuses a side it cannot
/// read as a constructor, and a defined function is one of those.
pub fn nat_no_confusion(env: &Env, premise: &Thm) -> Result<Thm, Error> {
    let (left, right) = match premise.concl() {
        Prop::Eq(l, r) => (l, r),
        _ => {
            return Err(Error::Shape(
                "nat_no_confusion: the premise is not an equation",
            ))
        }
    };
    // THE SIDES ARE READ AS THEY ARE WRITTEN FIRST, and only a premise that does not
    // decide that way is read at its values. `p*0 = 1` is `0 = 1`, and comparing the
    // trees sees `mul(p, 0)` against `lit 1` with no conflict in a premise that states
    // one; the normalisation is `Env::normal`, the same call `identity` makes. It runs
    // only as a fallback so that a premise the rule already decides keeps the answer it
    // had - `S(2) = S(3)` still peels to `2 = 3` rather than reporting `False` in one
    // read, which is the shape the library's entries are written against.
    let direct = nat_no_confusion_at(env, premise, left, right);
    let Err(first) = direct else { return direct };
    let (l, left_spent) = env.normal(left)?;
    let (r, right_spent) = env.normal(right)?;
    if &l == left && &r == right {
        return Err(first);
    }
    let t = nat_no_confusion_at(env, premise, &l, &r)?;
    Ok(with_reductions(t, left_spent + right_spent))
}


/// `nat_no_confusion` on two sides already chosen: the rule's own reading, with no
/// normalisation, so the caller decides which spelling it is applied to.
fn nat_no_confusion_at(
    env: &Env,
    premise: &Thm,
    left: &Term,
    right: &Term,
) -> Result<Thm, Error> {
    // Two numerals are decided by their values and not by unfolding: `2 = 3` is
    // `False` in one read, and `2 = 2` is the refusal below rather than a peeled
    // `1 = 1`. The unfolding in `constructor_head` is what a mixed equation needs,
    // and it is not what a pair of numerals needs.
    if let (Term::Lit(a), Term::Lit(b)) = (left, right) {
        if a == b {
            return Err(Error::Refused(format!(
                "nat_no_confusion: `{a}` and `{b}` are the same numeral, so the premise states \
                 two equal constructor terms and there is nothing to eliminate"
            )));
        }
        return conclude(env, "nat_no_confusion", &[premise], &[], Prop::False);
    }
    let (lhead, largs) = constructor_head(env, left)?;
    let (rhead, rargs) = constructor_head(env, right)?;
    if lhead != rhead {
        return conclude(env, "nat_no_confusion", &[premise], &[], Prop::False);
    }
    if largs.len() != rargs.len() {
        return Err(Error::Mismatch(
            "nat_no_confusion: one constructor and two arities",
        ));
    }
    let mut parts: Vec<Prop> = largs
        .iter()
        .zip(rargs.iter())
        .map(|(a, b)| Prop::Eq(a.clone(), b.clone()))
        .collect();
    let Some(mut concl) = parts.pop() else {
        return Err(Error::Refused(format!(
            "nat_no_confusion: `{lhead}` takes no argument, so the premise states two equal \
             constructor terms and there is nothing to eliminate"
        )));
    };
    while let Some(p) = parts.pop() {
        concl = Prop::And(Box::new(p), Box::new(concl));
    }
    conclude(env, "nat_no_confusion", &[premise], &[], concl)
}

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

/// `a = b` and `c = d` give `addR(a, c) = addR(b, d)`.
///
/// `add_congr`'s shape, one head over: the real line's addition is an opaque
/// function name and not the natural `add`, so the sum of two equal pairs is
/// equal by the same three steps - `refl` at the sum of the left sides, then one
/// `subst_eq` per premise. A proof about `R` cannot spend `add_congr`, because
/// `addR(a, c)` is not `a + c`.
pub fn add_r_congr(env: &Env, t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, c) = match (t1.concl(), t2.concl()) {
        (Prop::Eq(a, _), Prop::Eq(c, _)) => (a.clone(), c.clone()),
        _ => return Err(Error::Shape("addR_congr: not two equations")),
    };
    let r = refl(env, &Term::call("addR", vec![a, c]))?;
    let step = subst_eq(env, t1, &r, Side::Right, false)?;
    subst_eq(env, t2, &step, Side::Right, false)
}

/// `a = b` and `c = d` give `mulR(a, c) = mulR(b, d)`: `addR_congr` at `mulR`.
pub fn mul_r_congr(env: &Env, t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, c) = match (t1.concl(), t2.concl()) {
        (Prop::Eq(a, _), Prop::Eq(c, _)) => (a.clone(), c.clone()),
        _ => return Err(Error::Shape("mulR_congr: not two equations")),
    };
    let r = refl(env, &Term::call("mulR", vec![a, c]))?;
    let step = subst_eq(env, t1, &r, Side::Right, false)?;
    subst_eq(env, t2, &step, Side::Right, false)
}

#[cfg(test)]
mod real_congruence_tests {
    use super::*;

    /// The two real rules do what their names say: two equations in, the sum (or
    /// the product) of the two left sides equal to the sum of the two right sides,
    /// with the head kept as `addR`/`mulR` and not folded into `add`/`mul`.
    ///
    /// It also pins the read that made the real line's functions usable: `addR` is
    /// in `opaque_fns` and `arity` now asks it, so a term headed `addR` is a term
    /// and not `Unknown("addR")`.
    #[test]
    fn the_real_congruences_put_the_head_on_both_sides() {
        let env = Env::nat();
        let v = |name: &str| Term::Var(intern(name));
        let pair = |head: &str, x: &str, y: &str| {
            Prop::Eq(
                Term::call(head, vec![v(x), v(y)]),
                Term::call(head, vec![v("b"), v("d")]),
            )
        };
        for (head, rule) in [
            ("addR", add_r_congr as fn(&Env, &Thm, &Thm) -> Result<Thm, Error>),
            ("mulR", mul_r_congr),
        ] {
            let t1 = assume(&env, &Prop::Eq(v("a"), v("b"))).unwrap();
            let t2 = assume(&env, &Prop::Eq(v("c"), v("d"))).unwrap();
            let t = rule(&env, &t1, &t2).unwrap();
            assert_eq!(t.concl(), &pair(head, "a", "c"), "{head}_congr");
        }
    }
}

// --- The layer: the quotient's two rules -------------------------------------

/// `quot_lift_compute`: `lift(f, quot(a)) = f(a)`.
///
/// The third rule, and the one that turns the layer from names into arithmetic:
/// without it a proof can say two lifts are equal and can never say what a lift
/// IS, so no law about the classes is stateable. It is the eliminator's
/// computation rule and it is an axiom of the quotient the way `quot_sound` is -
/// which is why it is counted with the rest and still only reachable in an
/// environment that switches the layer on, and why an entry that uses it is marked
/// `closed-layer` rather than `closed`.
///
/// The right side is the function applied to the representative, normalised: a
/// binder as `f` reduces to the body, and the goal may spell that body either way.
pub fn quot_lift_compute(env: &Env, goal: &Prop) -> Result<Thm, Error> {
    if !env.layer {
        return Err(layer_off("quot_lift_compute"));
    }
    let (left, right) = match goal {
        Prop::Eq(a, b) => (a, b),
        _ => return Err(Error::Shape("quot_lift_compute: the goal is not an equation")),
    };
    let (f, argument) = match lift_parts(left) {
        Some((f, a)) => (f, a),
        None => {
            return Err(Error::Mismatch(
                "quot_lift_compute: the goal's left side is not `lift(f, quot(a))`",
            ))
        }
    };
    let Some(a) = quot_argument(argument) else {
        return Err(Error::Mismatch(
            "quot_lift_compute: the second argument of `lift` is not `quot(a)`",
        ));
    };
    let (applied, spent) = env.normal(&Term::apply(f.clone(), vec![a.clone()]))?;
    if &applied != right {
        return Err(Error::Mismatch(
            "quot_lift_compute: the goal's right side is not the function at the \
             representative",
        ));
    }
    Ok(with_reductions(
        conclude(env, "quot_lift_compute", &[], &[], goal.clone())?,
        spent,
    ))
}

/// `quot(a)`: the class of `a`.
#[cfg(test)]
fn quot_of(a: &Term) -> Term {
    Term::call("quot", vec![a.clone()])
}

/// The argument of `quot(a)`, when the term is one.
fn quot_argument(t: &Term) -> Option<&Term> {
    match t {
        Term::App(head, args) if args.len() == 1 => match head.as_ref() {
            Term::Name(n) if n == "quot" => Some(&args[0]),
            _ => { sigha_base::law!(catchall); None }
        },
        _ => { sigha_base::law!(catchall); None }
    }
}

/// The function and the argument of `lift(f, a)`, when the term is one.
fn lift_parts(t: &Term) -> Option<(&Term, &Term)> {
    match t {
        Term::App(head, args) if args.len() == 2 => match head.as_ref() {
            Term::Name(n) if n == "lift" => Some((&args[0], &args[1])),
            _ => { sigha_base::law!(catchall); None }
        },
        _ => { sigha_base::law!(catchall); None }
    }
}

/// The layer is off: a rule of `LAYER` refuses rather than being reachable from a
/// script that never asked for the layer.
fn layer_off(rule: &str) -> Error {
    Error::Refused(format!(
        "{rule}: the layer is off in this environment. The rules of the quotient are not \
         among the twenty-four a proof in the tree may use, and an environment that did not \
         switch the layer on holds exactly the twenty-four"
    ))
}

/// `quot_sound`: from `r(a, b)`, conclude `quot(a) = quot(b)`.
///
/// The quotient's own axiom, and the only one the layer adds: the relation the
/// environment defines is what the classes are, so two terms it holds of are one
/// class. The relation is a `PropDef`, because the kernel has no opaque
/// proposition - an unexpanded `Call` is refused by `check_prop_names` - so what
/// the premise has to be is that definition at the two terms the goal names.
pub fn quot_sound(env: &Env, rel: &str, hyp: &Thm, goal: &Prop) -> Result<Thm, Error> {
    if !env.layer {
        return Err(layer_off("quot_sound"));
    }
    let (a, b) = match goal {
        Prop::Eq(x, y) => match (quot_argument(x), quot_argument(y)) {
            (Some(a), Some(b)) => (a.clone(), b.clone()),
            _ => {
                return Err(Error::Mismatch(
                    "quot_sound: the goal is not `quot(a) = quot(b)`",
                ))
            }
        },
        _ => return Err(Error::Shape("quot_sound: the goal is not an equation")),
    };
    let want = env.expand(&Prop::Call(intern(rel), vec![a, b]))?;
    if hyp.concl() != &want {
        return Err(Error::Mismatch(
            "quot_sound: the hypothesis is not the relation at the two terms the goal names",
        ));
    }
    conclude(env, "quot_sound", &[hyp], &[], goal.clone())
}

/// `quot_lift`: from `forall x. forall y. r(x, y) -> f(x) = f(y)`, conclude
/// `forall x. forall y. r(x, y) -> lift(f, x) = lift(f, y)`.
///
/// The eliminator's computation, read as congruence: `lift(f, .)` is `f` on the
/// class of its argument, so a function that respects the relation respects it
/// once the classes are written. It adds no axiom - the premise is the whole of
/// the reason - and it is the step a proof needs to move from a statement about
/// representatives to a statement about classes.
///
/// The function `f` is read off the goal and the premise is rebuilt from it, so a
/// premise about a different function is refused with both statements rather than
/// accepted by shape.
pub fn quot_lift(env: &Env, rel: &str, respect: &Thm, goal: &Prop) -> Result<Thm, Error> {
    if !env.layer {
        return Err(layer_off("quot_lift"));
    }
    let (x, y, inner) = match goal {
        Prop::All(x, b) => match b.as_ref() {
            Prop::All(y, c) => (*x, *y, c.as_ref()),
            _ => {
                return Err(Error::Mismatch(
                    "quot_lift: the goal is not `forall x. forall y. ...`",
                ))
            }
        },
        _ => return Err(Error::Shape("quot_lift: the goal is not a universal")),
    };
    let (ante, eq) = match inner {
        Prop::Imp(a, b) => (a.as_ref(), b.as_ref()),
        _ => {
            return Err(Error::Mismatch(
                "quot_lift: the goal is not an implication under the two binders",
            ))
        }
    };
    let want_ante = env.expand(&Prop::Call(intern(rel), vec![Term::var(x.as_str()), Term::var(y.as_str())]))?;
    if ante != &want_ante {
        return Err(Error::Mismatch(
            "quot_lift: the goal's premise is not the relation at the two bound variables",
        ));
    }
    let (left, right) = match eq {
        Prop::Eq(a, b) => (a, b),
        _ => return Err(Error::Mismatch("quot_lift: the goal's conclusion is not an equation")),
    };
    let f = match (lift_parts(left), lift_parts(right)) {
        (Some((f1, a1)), Some((f2, a2)))
            if f1 == f2 && *a1 == Term::var(x.as_str()) && *a2 == Term::var(y.as_str()) =>
        {
            f1.clone()
        }
        _ => {
            return Err(Error::Mismatch(
                "quot_lift: the goal's conclusion is not `lift(f, x) = lift(f, y)` at the two \
                 bound variables",
            ))
        }
    };
    let want = Prop::All(
        x,
        Box::new(Prop::All(
            y,
            Box::new(Prop::Imp(
                Box::new(want_ante),
                Box::new(Prop::Eq(
                    Term::apply(f.clone(), vec![Term::var(x.as_str())]),
                    Term::apply(f, vec![Term::var(y.as_str())]),
                )),
            )),
        )),
    );
    if respect.concl() != &want {
        return Err(Error::Mismatch(
            "quot_lift: the premise is not the respect statement for the function the goal \
             names",
        ));
    }
    conclude(env, "quot_lift", &[respect], &[], goal.clone())
}

// --- Two theorems, closed on the seventeen rules ----------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn env() -> Env {
        Env::nat()
    }

    /// The handle is not part of the theorem. Two copies built independently are
    /// equal, they carry different handles, and neither handle is printed - which
    /// is what makes the field safe to have: nothing that compares or prints a
    /// theorem can see it, so a theorem built twice is one theorem everywhere
    /// except in the recorder's own table.
    #[test]
    fn two_builds_of_one_theorem_are_equal_and_carry_different_handles() {
        let a = refl(&env(), &Term::var("a")).expect("refl builds");
        let b = refl(&env(), &Term::var("a")).expect("refl builds");
        assert_eq!(a, b, "two builds of one theorem are one theorem");
        assert_ne!(a.id(), b.id(), "and they are two builds");
        assert_eq!(format!("{a:?}"), format!("{b:?}"), "the handle is not printed");
    }

    /// Truncated subtraction: a declared function that is not a ring operation,
    /// and the counterexample the negative control needs.
    pub(crate) fn sub_def() -> FnDef {
        FnDef {
            params: vec!["m".into(), "n".into()],
            rec: 0,
            clauses: vec![
                Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::zero() },
                Clause {
                    pats: vec![Pat::succ("k"), Pat::Zero],
                    body: Term::succ(Term::var("k")),
                },
                Clause {
                    pats: vec![Pat::succ("k"), Pat::succ("j")],
                    body: Term::call("sub", vec![Term::var("k"), Term::var("j")]),
                },
            ],
        }
    }

    /// A numeral past the depth bound is refused, and the process survives it.
    ///
    /// `add` on a numeral with a variable beside it has no literal fast path, so the
    /// normaliser unfolds it one successor at a time and goes as deep as the numeral
    /// is large. Five thousand frames is past `DEPTH_FUEL` and past the stack, so
    /// before the bound existed this test would not have failed: it would have
    /// aborted the run, which no test can report.
    #[test]
    fn a_numeral_past_the_depth_bound_is_refused_rather_than_run_out_of_stack() {
        let env = env();
        let deep = Term::add(Term::lit(5_000), Term::var("k"));
        match env.normal(&deep) {
            Err(Error::Refused(message)) => {
                assert!(
                    message.contains("nests deeper than"),
                    "the refusal names the bound: {message}"
                );
            }
            other => panic!("expected a refusal, got {other:?}"),
        }
    }

    /// And a numeral under the bound still reduces, so the bound is a ceiling and not
    /// a wall: `add` at a hundred is a hundred unfoldings, which the stack holds.
    #[test]
    fn a_numeral_under_the_depth_bound_still_reduces() {
        let env = env();
        let shallow = Term::add(Term::lit(100), Term::var("k"));
        let (normal, _) = env.normal(&shallow).expect("a hundred unfoldings fit");
        assert_ne!(normal, shallow, "the call was reduced, not left stuck");
    }

    /// The literal fast path and the Peano clauses are the same function.
    ///
    /// `add` and `mul` on two numerals are decided by a literal fast path, and the
    /// clauses decide the same term one successor at a time. The path is a shortcut
    /// only if the two agree, so this probe asks both. Three parts, in the order the
    /// confidence has to come in:
    ///
    /// 1. Every pair in the wide range is checked against the sum or the product
    ///    itself: every `a` and `b` up to forty, every `a` up to two hundred with
    ///    `b = 2`, and 511, 512, 513, 2608 and 100000 against 1, 2 and themselves.
    ///    This is the part that covers the large values, and it costs one reduction
    ///    a pair.
    ///
    /// 2. Every pair the clauses can reach is also checked against the clauses. The
    ///    clauses unfold one frame per unit, so "reach" is a size: `a + b <= 200` for
    ///    `add` and `a * b <= 100` for `mul`, both well inside the 512 bound. Past
    ///    that the clauses refuse, and a refusal is a cost and not a value - but it
    ///    is a cost that has to be shown, so part 3 does it.
    ///
    /// 3. A sample of pairs past the bound refuses by the bound's own name. A
    ///    refusal here is expected and is not a disagreement; a different numeral
    ///    anywhere above would be a bug and fails the test.
    ///
    /// `zero_is_nat` gates the shortcut. It also gates the `zero` spelling, which
    /// these terms never use: the numerals here are `Lit`, and the clause patterns
    /// read `Lit(0)` and `Lit(n)` whatever the flag says. Turning it off is the only
    /// way to ask the clauses what they would have answered.
    #[test]
    fn the_literal_fast_path_and_the_peano_clauses_agree() {
        // On a thread with the stack `DEPTH_FUEL` was measured against. The bound is
        // 512 frames of about four kilobytes, which is the eight megabyte stack of a
        // main thread in a debug build and is past the two megabytes the test harness
        // gives a test: the refusals below would abort the run instead of being
        // caught, which is what the first cut of this probe did.
        std::thread::Builder::new()
            .stack_size(32 << 20)
            .spawn(probe_fast_path_against_the_clauses)
            .expect("the probe thread starts")
            .join()
            .expect("the probe holds");
    }

    fn probe_fast_path_against_the_clauses() {
        fn numeral(t: &Term) -> Option<u128> {
            let mut n = 0u128;
            let mut cur = t;
            loop {
                match cur {
                    Term::Lit(v) => return Some(n + v),
                    Term::Succ(inner) => {
                        n += 1;
                        cur = inner;
                    }
                    _ => return None,
                }
            }
        }
        // `whnf` and not `normal`: a numeral's head normal form is the whole tower,
        // and `nf` re-walks every level of it - measured, that made the probe
        // quadratic and the run outlast the test timeout.
        fn run(env: &Env, op: &str, a: u128, b: u128) -> Result<Option<u128>, Error> {
            let term = Term::call(op, vec![Term::lit(a), Term::lit(b)]);
            let mut red = 0usize;
            let mut memo = Memo::new();
            let w = env.whnf(&term, &mut red, &mut memo)?;
            Ok(numeral(&w))
        }
        // The clauses unfold one frame per unit of the first argument and one per
        // unit of the tower they build, so this is the size they can reach without
        // meeting the 512 bound.
        fn reachable(op: &str, a: u128, b: u128) -> bool {
            if op == "add" {
                a + b <= 200
            } else {
                a * b <= 100
            }
        }

        let fast = env();
        let mut peano = Env::nat();
        peano.zero_is_nat = false;

        let mut pairs = Vec::new();
        for a in 0..=40u128 {
            for b in 0..=40u128 {
                pairs.push((a, b));
            }
        }
        for a in 0..=200u128 {
            pairs.push((a, 2));
        }
        for v in [511u128, 512, 513, 2608, 100_000] {
            pairs.push((v, 1));
            pairs.push((1, v));
            pairs.push((v, 2));
            pairs.push((v, v));
        }

        let mut compared = 0usize;
        let mut values = 0usize;
        for &(a, b) in &pairs {
            for (op, expect) in [("add", a.checked_add(b)), ("mul", a.checked_mul(b))] {
                let expect = match expect {
                    Some(v) => v,
                    None => continue,
                };
                // 1. The fast path is the sum or the product.
                let got = run(&fast, op, a, b)
                    .unwrap_or_else(|e| panic!("{op}({a},{b}) on the fast path: {e:?}"));
                assert_eq!(
                    got,
                    Some(expect),
                    "{op}({a},{b}) on the fast path is not the sum or the product"
                );
                values += 1;
                // 2. And the clauses say the same where they can run.
                if !reachable(op, a, b) {
                    continue;
                }
                match run(&peano, op, a, b) {
                    Ok(Some(v)) => {
                        assert_eq!(v, expect, "{op}({a},{b}) on the clauses");
                        compared += 1;
                    }
                    Ok(None) => panic!("{op}({a},{b}) left the clauses stuck"),
                    Err(e) => panic!("{op}({a},{b}) is inside the clauses' reach but refused: {e:?}"),
                }
            }
        }

        // 3. Past the reach, the clauses refuse, and the refusal is the bound's.
        let mut beyond = 0usize;
        for &(a, b) in &[(40u128, 40u128), (23, 2), (30, 2), (2608, 2), (100_000, 2)] {
            for (op, expect) in [("add", a.checked_add(b)), ("mul", a.checked_mul(b))] {
                let expect = match expect {
                    Some(v) => v,
                    None => continue,
                };
                if reachable(op, a, b) {
                    // Already compared in part 2: this sample is only here to show
                    // the bound refusing.
                    continue;
                }
                beyond += 1;
                assert_eq!(
                    run(&fast, op, a, b).ok(),
                    Some(Some(expect)),
                    "{op}({a},{b}) on the fast path"
                );
                match run(&peano, op, a, b) {
                    Err(Error::Refused(message)) => assert!(
                        message.contains("nests deeper"),
                        "the refusal names the bound: {message}"
                    ),
                    other => panic!("{op}({a},{b}) past the reach: {other:?}"),
                }
            }
        }

        eprintln!(
            "fast path vs clauses: {values} values against the sum or product, \
             {compared} of them also against the clauses, {beyond} past the reach refused"
        );
        assert!(beyond >= 5, "only {beyond} pairs past the reach were shown refusing");
        assert!(
            values > 3_000,
            "the probe checked {values} values, which is too few to mean anything"
        );
        assert!(
            compared > 1_000,
            "the probe compared {compared} pairs against the clauses, which is too few"
        );
    }

    // `add_zero_closes_on_the_nineteen_rules` lived here. The law is a row in
    // `gates/probes.tsv` now - the `add_zero` entry, `intros; identity`, two steps -
    // and the row is a script the kernel runs, so the test that asserted the same
    // theorem by hand has nothing left to add.

    /// The two laws close, and `identity` is the rule that closes them: it reads
    /// the environment's `add` and `mul` as one polynomial, so associativity and
    /// commutativity are decided rather than derived.
    #[test]
    fn add_assoc_closes_on_the_seventeen_rules() {
        let env = env();
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let goal = Prop::Eq(
            Term::add(Term::add(a, b.clone()), c.clone()),
            Term::add(Term::var("a"), Term::add(b, c)),
        );
        let t = identity(&env, &goal).expect("add_assoc closes");
        println!("kernel2 add_assoc {}", t.measure_line());
        assert_eq!(t.concl(), &goal);
        assert!(t.hyps().is_empty(), "a theorem, not a conditional");
        // Both sides are already one polynomial in `add` and `mul`, so the rule
        // decides without reducing anything, and the number says so. It used to
        // spend reductions here because it normalised before it compared; the work
        // was reaching the term it started from.
        assert_eq!(
            t.reductions(),
            0,
            "an associativity is decided as written: {}",
            t.measure_line()
        );
    }

    /// The counter is not a constant: a goal with a side that is NOT a polynomial
    /// still pays, because a definition has to run before the comparison can read
    /// it. `a ^ 1 = a` is the case: `pow` is an atom to the polynomial reader, so the
    /// comparison cannot see the two sides as one and the definition has to run.
    ///
    /// The two tests are the pair that says the number follows the work: zero where
    /// the work was redundant, more than zero where it is not.
    #[test]
    fn a_side_that_is_not_a_polynomial_still_spends_reductions() {
        let env = env();
        let a = Term::var("a");
        let goal = Prop::Eq(Term::pow(a.clone(), Term::lit(1)), a);
        let t = identity(&env, &goal).expect("a ^ 1 = a closes");
        assert!(
            t.reductions() > 0,
            "the definition runs and the count says so: {}",
            t.measure_line()
        );
    }

    /// An identical pair spends nothing, and the theorem says so: `identity` answers
    /// before it normalises anything, so the count it writes is zero. The two cases
    /// together are what says the counter follows the work and not the step.
    #[test]
    fn an_identical_pair_spends_no_reduction() {
        let env = env();
        let a = Term::var("a");
        let goal = Prop::Eq(a.clone(), a);
        let t = identity(&env, &goal).expect("an identical pair closes");
        assert_eq!(t.steps(), 1);
        assert_eq!(t.reductions(), 0, "{}", t.measure_line());
    }

    /// `add_comm` closes the same way. The derivation it used to carry - two
    /// lemmas, seven aux vars - left the tree with the prover at 333e7b89, and
    /// what is left is the statement and the rule that decides it.
    #[test]
    fn add_comm_closes_by_identity() {
        let env = env();
        let (a, b) = (Term::var("a"), Term::var("b"));
        let goal = Prop::Eq(Term::add(a.clone(), b.clone()), Term::add(b, a));
        let t = identity(&env, &goal).expect("add_comm closes");
        println!("kernel2 add_comm {}", t.measure_line());
        assert_eq!(t.concl(), &goal);
        assert!(t.hyps().is_empty(), "a theorem, not a conditional");
    }

    /// The frame is part of what `identity` and `assumption` read, and the two
    /// directions are measured together: a goal the frame states up to one rewrite
    /// closes, and a goal one numeral away from it still refuses.
    ///
    /// The refusal half is the one that matters. A normaliser that made two
    /// different polynomials look equal would make every proof in the library
    /// worthless while still reading as green, so each closing case here is paired
    /// with a case that differs by one and must stay refused.
    #[test]
    fn the_frame_is_read_and_a_near_miss_still_refuses() {
        let env = Env::nat();
        let two_q = "script 1\ngoal: forall q. forall r. (2*q = r) -> (q + q = r)\nsteps:\n  intros\n  assumption\n";
        let proved = run_script(&env, two_q).expect("2*q = r states q + q = r up to one rewrite");
        assert_eq!(proved.steps(), 12, "two intros, the rewrite's chain and the decision");

        let off_by_one = "script 1\ngoal: forall q. forall r. (2*q = r) -> (q + q = r + 1)\nsteps:\n  intros\n  assumption\n";
        let err = run_script(&env, off_by_one).expect_err("one more than r is not r");
        assert!(err.contains("no hypothesis states the goal"), "{err}");

        let swapped = "script 1\ngoal: forall a. forall b. forall c. (a + b = c) -> (b + a = c)\nsteps:\n  intros\n  assumption\n";
        let proved = run_script(&env, swapped).expect("commutativity is one rewrite");
        assert_eq!(proved.steps(), 13, "the same chain at three binders");

        let swapped_off = "script 1\ngoal: forall a. forall b. forall c. (a + b = c) -> (b + a = c + 1)\nsteps:\n  intros\n  assumption\n";
        let err = run_script(&env, swapped_off).expect_err("a rearrangement does not change the value");
        assert!(err.contains("no hypothesis states the goal"), "{err}");

        let unused = "script 1\ngoal: forall a. forall b. (a = b) -> (a + a = b + b + 1)\nsteps:\n  intros\n  assumption\n";
        let err = run_script(&env, unused).expect_err("a hypothesis that does not reach the goal");
        assert!(err.contains("no hypothesis states the goal"), "{err}");

        let product = "script 1\ngoal: forall M. forall D. (M = S(D)) -> (M*M = S(D)*M)\nsteps:\n  intros\n  identity\n";
        let proved = run_script(&env, product).expect("a factor is replaced inside a product");
        assert_eq!(proved.steps(), 12, "the rewrite, its two transports and the decision");

        let product_off = "script 1\ngoal: forall M. forall D. (M = S(D)) -> (M*M = S(D)*M + 1)\nsteps:\n  intros\n  identity\n";
        assert!(
            run_script(&env, product_off).is_err(),
            "a rewrite does not invent the extra one"
        );
    }

    /// The sentence a spent budget prints names the budget. The number is written
    /// out and not interpolated, because a `format!` in the reducer's recursion
    /// overflows the stack a test harness gives a test; this is what keeps the
    /// sentence and `FUEL` from drifting apart.
    #[test]
    fn the_budget_message_names_the_budget() {
        assert!(
            REDUCTION_BUDGET.contains(&FUEL.to_string()),
            "{REDUCTION_BUDGET} does not name FUEL = {FUEL}"
        );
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

    /// `identity` reads `add` and `mul` and nothing else. `sub` is a declared
    /// function, and the rule still refuses it: nothing said it is a commutative
    /// operation, and `sub a b = sub b a` is false (`sub 1 0 = 1`, `sub 0 1 = 0`).
    #[test]
    fn identity_refuses_a_name_the_environment_did_not_declare_as_a_ring() {
        let mut env = env();
        env.insert_fn(
            "sub".to_string(),
            FnDef {
                params: vec!["m".into(), "n".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::zero() },
                    Clause {
                        pats: vec![Pat::succ("m"), Pat::Zero],
                        body: Term::succ(Term::var("m")),
                    },
                    Clause {
                        pats: vec![Pat::succ("m"), Pat::succ("n")],
                        body: Term::call("sub", vec![Term::var("m"), Term::var("n")]),
                    },
                ],
            },
        );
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

    /// The negative control the user asked for: a wrong equality is refused.
    #[test]
    fn a_wrong_equality_is_refused() {
        let env = env();
        let two_plus_two = Term::add(Term::lit(2), Term::lit(2));
        assert!(identity(&env, &Prop::Eq(two_plus_two.clone(), Term::lit(5))).is_err());
        // And the right one is accepted, so the refusal is not a rule that
        // refuses everything.
        assert!(identity(&env, &Prop::Eq(two_plus_two, Term::lit(4))).is_ok());
    }

    /// `n + 0 = n` used to be the example of a statement the rules could not close:
    /// `n` is not a constructor, so no clause of `add` matched it and the term was
    /// stuck. The definition has the clause `add(m, 0) = m` now, so the statement is
    /// a definitional consequence and `identity` closes it by reduction.
    #[test]
    fn a_statement_about_a_variable_closes_when_a_clause_reaches_it() {
        let env = env();
        let n = Term::var("n");
        assert!(identity(&env, &Prop::Eq(Term::add(n.clone(), Term::lit(0)), n)).is_ok());
    }

    /// `x < y`, the spelling section 3 of the page decides: `le` at a successor,
    /// and `le` is a definition in the environment, so the rule reads the
    /// existential the definition expands to and not a proposition of its own.
    fn below(x: &Term, y: &Term) -> Prop {
        Env::le(Term::succ(x.clone()), y.clone())
    }

    /// `all j. j < x -> j = j`: a course of values statement, and the body the
    /// rule inducts on.
    fn below_is_reflexive_at(x: &Term) -> Prop {
        let j = Term::var("j");
        Prop::All(intern("j"),
            Box::new(Prop::Imp(
                Box::new(below(&j, x)),
                Box::new(Prop::Eq(j.clone(), j)),
            )),
        )
    }

    /// Strong induction is one rule and one uniform step: at `0` the hypothesis is
    /// vacuous, so there is no base case to write and no case to split. This closes
    /// `all n. all j. j < n -> j = j` for 12 steps, and most of them are not the
    /// induction: a premise that does not assume a hypothesis cannot be discharged
    /// by `imp_intro`, so carrying one costs `and_intro` and `and_elim_right` twice.
    ///
    /// Ordinary induction does not follow from this rule in this kernel, because
    /// going from the uniform step to `p 0` and `all n. p n -> p (S n)` needs a
    /// case split on whether a variable is `0` or a successor, and no rule here
    /// decides which constructor a variable is.
    #[test]
    fn strong_induction_closes_a_statement_about_every_smaller_number() {
        let env = env();
        let n = Term::var("n");
        let m = Term::var("m");
        let j = Term::var("j");
        let p = below_is_reflexive_at(&n);
        // The body at `j`, under the hypothesis `j < n`.
        let assumed = assume(&env, &below(&j, &n)).unwrap();
        let r = refl(&env, &j).unwrap();
        let carried = and_intro(&env, &assumed, &r).unwrap();
        let at_j_eq = and_elim_right(&env, &carried).unwrap();
        let arrow = imp_intro(&env, &below(&j, &n), &at_j_eq).unwrap();
        let at_j = all_intro(&env, "j", &arrow).unwrap();
        assert_eq!(at_j.concl(), &env.expand(&p).unwrap());
        // The step: `all n. (all m. m < n -> p[m]) -> p`.
        let ih = Prop::All(intern("m"),
            Box::new(Prop::Imp(
                Box::new(below(&m, &n)),
                Box::new(below_is_reflexive_at(&m)),
            )),
        );
        let ih_thm = assume(&env, &ih).unwrap();
        let carried = and_intro(&env, &ih_thm, &at_j).unwrap();
        let at_n = and_elim_right(&env, &carried).unwrap();
        let discharged = imp_intro(&env, &ih, &at_n).unwrap();
        assert!(discharged.hyps().is_empty());
        let step = all_intro(&env, "n", &discharged).unwrap();
        let proved = nat_strong_ind(&env, "n", &p, &step).unwrap();
        assert_eq!(
            proved.concl(),
            &Prop::All(intern("n"), Box::new(env.expand(&p).unwrap()))
        );
        assert!(proved.hyps().is_empty());
        assert_eq!(proved.steps(), 12);
        assert_eq!(proved.aux_vars(), 3);
    }

    /// The one rule that is the eliminator for an equation between constructors, and
    /// the three facts it is the eliminator for: `succ_inj`, `succ_ne_zero` and
    /// `lit_ne` are lemmas again rather than the names of rules.
    #[test]
    fn no_confusion_gives_the_successor_lemmas() {
        let env = env();
        let a = Term::var("a");
        let b = Term::var("b");
        // `S(a) = S(b)` gives `a = b`.
        let hyp = Prop::Eq(Term::succ(a.clone()), Term::succ(b.clone()));
        let premise = assume(&env, &hyp).unwrap();
        let at = nat_no_confusion(&env, &premise).unwrap();
        assert_eq!(at.concl(), &Prop::Eq(a.clone(), b.clone()));
        let closed = imp_intro(&env, &hyp, &at).unwrap();
        assert!(closed.hyps().is_empty());
        assert_eq!(closed.steps(), 3);
        // `S(a) = 0` gives `False`: the two heads are different constructors.
        let hyp = Prop::Eq(Term::succ(a.clone()), Term::zero());
        let premise = assume(&env, &hyp).unwrap();
        let at = nat_no_confusion(&env, &premise).unwrap();
        assert_eq!(at.concl(), &Prop::False);
        assert_eq!(imp_intro(&env, &hyp, &at).unwrap().steps(), 3);
        // Two different numerals, in one application and not two: a numeral is a
        // constructor with no argument in this kernel, so `2 = 3` is read by its
        // heads directly. Written as successors it takes two, and the last check
        // here is that spelling.
        let hyp = Prop::Eq(Term::lit(2), Term::lit(3));
        let premise = assume(&env, &hyp).unwrap();
        let at = nat_no_confusion(&env, &premise).unwrap();
        assert_eq!(at.concl(), &Prop::False);
        assert_eq!(imp_intro(&env, &hyp, &at).unwrap().steps(), 3);
        let hyp = Prop::Eq(Term::succ(Term::lit(2)), Term::succ(Term::lit(3)));
        let premise = assume(&env, &hyp).unwrap();
        let once = nat_no_confusion(&env, &premise).unwrap();
        assert_eq!(once.concl(), &Prop::Eq(Term::lit(2), Term::lit(3)));
        assert_eq!(nat_no_confusion(&env, &once).unwrap().concl(), &Prop::False);
    }

    /// And it refuses a side it cannot read as a constructor, which is the whole
    /// difference between this rule and "different shapes are different values":
    /// `a + b = b + a` is true, and a rule that compared the two sides would
    /// conclude a falsehood from it.
    #[test]
    fn no_confusion_refuses_a_side_that_is_not_a_constructor() {
        let env = env();
        let a = Term::var("a");
        let b = Term::var("b");
        let sum = Prop::Eq(Term::add(a.clone(), b.clone()), Term::add(b.clone(), a.clone()));
        let premise = assume(&env, &sum).unwrap();
        assert!(matches!(
            nat_no_confusion(&env, &premise),
            Err(Error::Refused(message)) if message.contains("is not a constructor term")
        ));
        let premise = assume(&env, &Prop::Eq(a.clone(), b.clone())).unwrap();
        assert!(nat_no_confusion(&env, &premise).is_err());
        // A constructor with no argument has nothing to eliminate, and refusing is
        // not concluding `False`: `2 = 2` is true.
        let premise = assume(&env, &Prop::Eq(Term::lit(2), Term::lit(2))).unwrap();
        assert!(matches!(
            nat_no_confusion(&env, &premise),
            Err(Error::Refused(message)) if message.contains("nothing to eliminate")
        ));
    }

    /// The rule reads the step's shape and refuses the two ways a step is not that
    /// shape: a hypothesis that is not the one at a smaller variable, and a
    /// universal over a variable that is not the one being inducted on.
    #[test]
    fn strong_induction_refuses_a_step_that_is_not_the_uniform_step() {
        let env = env();
        let n = Term::var("n");
        let p = Prop::Eq(n.clone(), n);
        let assumed = assume(&env, &p).unwrap();
        let inner = imp_intro(&env, &p, &assumed).unwrap();
        let not_uniform = all_intro(&env, "n", &inner).unwrap();
        assert!(matches!(
            nat_strong_ind(&env, "n", &p, &not_uniform),
            Err(Error::Shape(message)) if message.contains("not a universal")
        ));
        let other_variable = all_intro(&env, "x", &inner).unwrap();
        assert!(matches!(
            nat_strong_ind(&env, "n", &p, &other_variable),
            Err(Error::Mismatch(message)) if message.contains("not the one being inducted on")
        ));
    }

    /// The rule's two other refusals, kept as the rule's own witness: a name the
    /// goal does not have, and a hypothesis whose successor is not the one the rule
    /// reads.
    ///
    /// Rule coverage belongs here and not in the library. A proof whose statement
    /// does not need an induction is not an exercise of this rule, and keeping one
    /// in `library.proofs` to touch the rule would make the library a list of
    /// statements nobody needed.
    #[test]
    fn strong_induction_refuses_a_name_the_goal_does_not_have_and_a_successor_it_does_not_read() {
        let env = env();
        let n = Term::var("n");
        let m = Term::var("m");
        let p = Prop::Eq(n.clone(), n.clone());
        // A well formed step for `n`, and a name the goal does not have: the rule
        // reads the step's binder against the name it was given and refuses.
        let step_for_n = {
            let n = n.clone();
            let ih = Prop::All(intern("m"),
                Box::new(Prop::Imp(
                    Box::new(below(&m, &n)),
                    Box::new(Prop::Eq(m.clone(), m.clone())),
                )),
            );
            let assumed = assume(&env, &ih).unwrap();
            let at_n = refl(&env, &n).unwrap();
            let carried = and_intro(&env, &assumed, &at_n).unwrap();
            let body = and_elim_right(&env, &carried).unwrap();
            let arrow = imp_intro(&env, &ih, &body).unwrap();
            all_intro(&env, "n", &arrow).unwrap()
        };
        assert!(matches!(
            nat_strong_ind(&env, "q", &p, &step_for_n),
            Err(Error::Mismatch(message)) if message.contains("not the one being inducted on")
        ));
        // The same step, with `S (S m)` where the rule reads `S m`.
        let two_successors = Prop::Exists(intern("k"),
            Box::new(Prop::Eq(
                Term::add(Term::succ(Term::succ(m.clone())), Term::var("k")),
                n.clone(),
            )),
        );
        let ih = Prop::All(intern("m"),
            Box::new(Prop::Imp(
                Box::new(two_successors),
                Box::new(Prop::Eq(m.clone(), m.clone())),
            )),
        );
        let assumed = assume(&env, &ih).unwrap();
        let at_n = refl(&env, &n).unwrap();
        let carried = and_intro(&env, &assumed, &at_n).unwrap();
        let body = and_elim_right(&env, &carried).unwrap();
        let arrow = imp_intro(&env, &ih, &body).unwrap();
        let step = all_intro(&env, "n", &arrow).unwrap();
        assert!(matches!(
            nat_strong_ind(&env, "n", &p, &step),
            Err(Error::Mismatch(message)) if message.contains("`m < n`")
        ));
    }

    /// The model the user asked for: one theorem, its proof a script on this
    /// kernel, and the axiom the old kernel stated for it gone.
    #[test]
    fn zero_add_is_a_script_and_not_an_axiom() {
        let env = env();
        let zero_add = "script 1\ngoal: forall n. 0 + n = n\nsteps:\n  intros\n  identity\n";
        let t = run_script(&env, zero_add).expect("the script runs");
        println!("script zero_add {}", t.measure_line());
        assert_eq!(
            t.concl(),
            &Prop::All(intern("n"),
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

    /// A witness is counted apart from a binder: `exists n` names a value the proof
    /// chose, `intros` names a variable nobody chose, and one column for both would
    /// hide which of the two a proof is spending.
    #[test]
    fn a_witness_is_counted_apart_from_a_binder() {
        let t = run_script(
            &env(),
            "script 1\ngoal: forall n. exists j. n = j\nsteps:\n  intros\n  exists n\n  rfl\n",
        )
        .expect("the proof builds");
        assert_eq!(t.aux_vars(), 1, "the `intros` binder");
        assert_eq!(t.witness_vars(), 1, "the `exists n`");
        assert_eq!(t.aux_vars() + t.witness_vars(), 2, "the introduced variables");
    }

    /// A proof that chooses no value introduces no witness, and the column says zero
    /// rather than inheriting the binders beside it.
    #[test]
    fn an_all_intro_introduces_no_witness() {
        let t = run_script(&env(), "script 1\ngoal: forall n. n = n\nsteps:\n  intros\n  rfl\n")
            .expect("the proof builds");
        assert_eq!(t.aux_vars(), 1, "the `intros` binder");
        assert_eq!(t.witness_vars(), 0, "nothing was chosen");
    }

    /// An `obtain` is a value handed to the proof by a hypothesis, and it is a
    /// witness in the same sense an `exists` names one: the entry that uses both
    /// counts them in the witness column and its `intros` in `aux_vars`.
    #[test]
    fn a_library_entry_that_obtains_counts_the_value_it_is_handed() {
        let text = crate::library::script("even_or_odd").expect("the entry is in the library");
        let t = run_script(&env(), &text).expect("the entry closes");
        assert_eq!(t.aux_vars(), 2, "the two `intros` binders");
        let handed: usize = t
            .rule_uses()
            .iter()
            .filter(|(rule, _)| *rule == "exists_elim")
            .map(|(_, n)| *n)
            .sum();
        assert_eq!(handed, 2, "the two `obtain k`");
        assert_eq!(t.witness_vars(), handed + 3, "the three `exists` the proof writes");
    }

    /// `witness_intro` ends by spending `exists_intro`, and the theorem it returns
    /// records that rule and not its own name - so a column that summed every rule a
    /// theorem names would count one chosen variable twice.
    ///
    /// This is a trade of one check for another: `witness_intro` needs a covering goal
    /// and the goals this test can build are not in the shape `crate::witness` reads,
    /// so what is asserted here is the counting contract on a proof built by the same
    /// rule `witness_intro` delegates to, plus the fact that the delegation names
    /// `exists_intro` at all. It is not a measurement of a `witness_intro` theorem.
    #[test]
    fn the_witness_column_sums_the_two_existential_rules() {
        let t = run_script(
            &env(),
            "script 1\ngoal: forall n. exists j. n = j\nsteps:\n  intros\n  exists n\n  rfl\n",
        )
        .expect("the proof builds");
        let counted: usize = t
            .rule_uses()
            .iter()
            .filter(|(rule, _)| *rule == "exists_intro" || *rule == "exists_elim")
            .map(|(_, n)| *n)
            .sum();
        assert_eq!(t.witness_vars(), counted, "the column is the sum over those two rules");
        assert_eq!(t.witness_vars(), 1, "and this proof chose one value");
        assert!(
            !t.rule_uses().iter().any(|(r, _)| *r == "witness_intro"),
            "a rule that delegates records the rule it spends, not itself"
        );
    }

    /// The same script on a statement that is not true is refused, and the
    /// refusal is the kernel's, not the interpreter's.
    ///
    /// The step is `identity`, which is a word this kernel has: the goal reaches
    /// the rule and the rule declines it, so the error names the rule rather than
    /// the parser. It was written with `convert` until that word left the
    /// grammar, and a refusal by the parser would have been the wrong evidence
    /// for the claim this test makes.
    #[test]
    fn a_script_that_claims_a_wrong_equality_is_refused() {
        let env = env();
        let bad = "script 1\ngoal: forall n. 0 + n = 1\nsteps:\n  intros\n  identity\n";
        let error = run_script(&env, bad).expect_err("the script must not close");
        assert!(error.contains("identity"), "{error}");
        assert!(!error.contains("unknown tactic"), "{error}");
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
        // This test used to go on to run the same statement with the induction
        // kept, and assert that the kernel refused the step for not assuming the
        // hypothesis. It cannot: `induction` left the grammar, so that script now
        // stops at the parser and the refusal would be a syntax error wearing the
        // old assertion's clothes. The measurement it recorded belongs to a
        // kernel that had the word, and the three scripts that named it - the
        // chain, the rewrite and the induction - went with the word.
    }

    /// A power in a term position, not only as the whole side of an equation.
    ///
    /// `^` used to be readable in exactly one place: the left side of an `=`. So
    /// `a ^ 2 * b` was not a term, and every binomial expansion past the square was
    /// unwritable - the cube needs `a ^ 2 * b`. The kernel's `pow` was a declared
    /// function with its two clauses the whole time, so this is the reader catching
    /// up with the term language and not a rule being added.
    #[test]
    fn a_power_in_a_term_position_lowers_and_closes() {
        let env = env();
        let product =
            "script 1\ngoal: forall a. forall b. (a ^ 2) * b = (a * a) * b\nsteps:\n  intros\n  identity\n";
        assert!(run_script(&env, product).is_ok(), "a power inside a product lowers");
        let cube = "script 1\ngoal: forall a. forall b. (a + b) ^ 3 = a^3 + 3*(a^2*b) + 3*(a*b^2) + b^3\nsteps:\n  intros\n  identity\n";
        assert!(run_script(&env, cube).is_ok(), "the cube expands");
        // Both sides of an equation, which refused for the same reason: the right
        // side went through the term reader too.
        let both = "script 1\ngoal: forall a. a ^ 4 = a ^ 4\nsteps:\n  intros\n  identity\n";
        assert!(run_script(&env, both).is_ok(), "a power on both sides lowers");
    }

    /// `^` in a statement, and `<=`, both read by the tree's own grammar.
    #[test]
    fn a_statement_with_a_power_lowers_and_closes() {
        let env = env();
        let pow_two = "script 1\ngoal: forall a. a ^ 2 = a * a\nsteps:\n  intros\n  identity\n";
        let t = run_script(&env, pow_two).expect("the script runs");
        println!("script a^2=a*a {}", t.measure_line());
        assert_eq!(t.steps(), 2);
        let order = crate::script::parse_goal("forall a. a <= a (witness k)").expect("parses");
        let lowered = env.expand(&order).expect("lowers");
        assert_eq!(
            lowered,
            Prop::All(intern("a"),
                Box::new(Prop::Exists(intern("k"),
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
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let identity_at = |goal: &Prop| identity(&env, goal).expect("closes");
        let all = vec![
            refl(&env, &a).expect("closes"),
            identity_at(&Prop::Eq(
                Term::add(a.clone(), Term::lit(0)),
                a.clone(),
            )),
            identity_at(&Prop::Eq(
                Term::add(a.clone(), b.clone()),
                Term::add(b.clone(), a.clone()),
            )),
            identity_at(&Prop::Eq(
                Term::add(Term::add(a.clone(), b.clone()), c.clone()),
                Term::add(a.clone(), Term::add(b.clone(), c.clone())),
            )),
            identity_at(&Prop::Eq(
                Term::mul(Term::lit(2), a.clone()),
                Term::add(a.clone(), a.clone()),
            )),
            // A rule with a premise: `imp_intro` over an assumption, and
            // `all_intro` over that, so the count is more than one rule deep.
            all_intro(
                &env,
                "q",
                &imp_intro(
                    &env,
                    &Prop::Eq(a.clone(), a.clone()),
                    &assume(&env, &Prop::Eq(a.clone(), a.clone())).expect("assumes"),
                )
                .expect("discharges"),
            )
            .expect("generalises"),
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
            Prop::Exists(intern("k"),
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

// --- The script interpreter, on this kernel ---------------------------------

/// The script that replaces the axiom `zero_add`: `0 + n = n`.
///
/// The text is the tree's own script format, read by `script::parse_text`, and
/// the steps are the tree's own tactic words. Nothing here is a second language.
/// `n + 0 = n`, the theorem that needs a real induction: the base is a
/// computation, and the step is the hypothesis used under a successor.
pub const ADD_ZERO_RIGHT_BY_IDENTITY: &str = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  intros\n  identity\n";

/// Run a script on this kernel.
///
/// Ten words: `intros`, `intro`, `rfl`, `rewrite`, `identity`, `exists`, `obtain`,
/// `left`, `right` and `assumption`. This said seven until 17 December, and the seven
/// were the ones a report had listed rather than the ones the grammar parses: `left`,
/// `right` and `assumption` were reachable, with arms, the whole time. A vocabulary
/// count read off a summary is the same defect as a pin read off a description.
///
/// Every other word the grammar can write is refused by name, and each
/// refusal says which step this kernel does not have: `le` and `zeq` lower a
/// proposition that is a definition here rather than a shape, `auto` would need a
/// search this kernel does not carry, and `exact_law` lost its law table when the
/// engine's library went. `induction` and `convert` are not refused here - they are
/// not in the grammar, so a script that writes one stops at the parser.
/// Whether `pattern` is the goal at a substitution of the entry's own binders,
/// with the substitution written into `bind`.
///
/// The match is exact: a name that is not one of the entry's binders has to be the
/// same name on both sides, and an inner binder has to be the same binder. Nothing
/// here rewrites, reorders or normalises - a citation that needed any of that would
/// be a citation of a different statement.
fn cite_terms(
    pattern: &Term,
    goal: &Term,
    binders: &[String],
    bind: &mut BTreeMap<String, Term>,
) -> bool {
    if let Term::Var(name) = pattern {
        if binders.iter().any(|b| b.as_str() == name.as_str()) {
            return match bind.get(name.as_str()) {
                Some(seen) => seen == goal,
                None => {
                    bind.insert(name.clone().to_string(), goal.clone());
                    true
                }
            };
        }
    }
    match (pattern, goal) {
        (Term::Var(a), Term::Var(b)) => a == b,
        (Term::Lit(a), Term::Lit(b)) => a == b,
        (Term::Name(a), Term::Name(b)) => a == b,
        (Term::Succ(a), Term::Succ(b)) => cite_terms(a, b, binders, bind),
        (Term::App(h, a), Term::App(h2, b)) => {
            a.len() == b.len()
                && cite_terms(h, h2, binders, bind)
                && a.iter().zip(b.iter()).all(|(x, y)| cite_terms(x, y, binders, bind))
        }
        _ => false,
    }
}

fn cite_props(
    pattern: &Prop,
    goal: &Prop,
    binders: &[String],
    bind: &mut BTreeMap<String, Term>,
) -> bool {
    match (pattern, goal) {
        (Prop::Eq(a, b), Prop::Eq(c, d)) => {
            cite_terms(a, c, binders, bind) && cite_terms(b, d, binders, bind)
        }
        (Prop::Imp(a, b), Prop::Imp(c, d))
        | (Prop::And(a, b), Prop::And(c, d))
        | (Prop::Or(a, b), Prop::Or(c, d)) => {
            cite_props(a, c, binders, bind) && cite_props(b, d, binders, bind)
        }
        (Prop::All(x, a), Prop::All(y, c)) | (Prop::Exists(x, a), Prop::Exists(y, c)) => {
            x == y && cite_props(a, c, binders, bind)
        }
        (Prop::False, Prop::False) => true,
        (Prop::Call(n, a), Prop::Call(m, b)) => {
            n == m
                && a.len() == b.len()
                && a.iter().zip(b.iter()).all(|(x, y)| cite_terms(x, y, binders, bind))
        }
        _ => false,
    }
}

/// The entry's statement at the goal, built by `all_elim` and `imp_elim` and checked
/// against the goal twice: once as the simultaneous instance the substitution says it
/// should be, and once as the theorem the kernel actually built.
///
/// The second check is not redundant. `all_elim` substitutes one binder at a time, so
/// a substitution whose image mentions a later binder lands somewhere else, and the
/// kernel's own rule is right to refuse to be told otherwise - the citation refuses
/// with both statements instead of closing a goal it did not prove.
///
/// A law with premises is spent the way a proof spends one: the premises are matched
/// against the frame's hypotheses exactly, one `imp_elim` each. That is the shape the
/// region bridge needs - two equations in hand, the law turning them into a third.
fn cite(env: &Env, cited: &Thm, goal: &Prop, hyps: &[Prop], name: &str) -> Result<Thm, String> {
    if !cited.hyps().is_empty() {
        return Err(format!(
            "the entry `{name}` is proved from {} hypothesis(es), so it is not a law a citation \
             can close a goal with",
            cited.hyps().len()
        ));
    }
    let mut binders: Vec<String> = Vec::new();
    let mut body = cited.concl();
    while let Prop::All(x, b) = body {
        binders.push(x.clone().to_string());
        body = b;
    }
    let mut premises: Vec<Prop> = Vec::new();
    let mut conclusion = body.clone();
    while let Prop::Imp(p, q) = conclusion {
        premises.push((*p).clone());
        conclusion = *q;
    }
    let mut bind = BTreeMap::new();
    if !cite_props(&conclusion, goal, &binders, &mut bind) {
        return Err(format!(
            "`{name}` states `{}` and the goal is `{}`, which is not that statement at any \
             substitution of its {} binder(s)",
            crate::show::show(cited.concl()),
            crate::show::show(goal),
            binders.len()
        ));
    }
    let expected = subst_prop(&conclusion, &bind).map_err(|e| format!("`{name}`: {e:?}"))?;
    if &expected != goal {
        return Err(format!(
            "`{name}` at that substitution concludes `{}` and the goal is `{}`",
            crate::show::show(&expected),
            crate::show::show(goal)
        ));
    }
    // THE BINDERS THE CONCLUSION DOES NOT FIX ARE READ OFF THE PREMISES.
    //
    // `cite_props` binds what the goal says and nothing else, so a binder that appears
    // only in the premises stayed unbound and `all_elim` refused it below - which made
    // a law like `divmod_remainder_unique` uncitable at a divisor, because its
    // conclusion is `r = rp` and `k` is nowhere in it. The premises are in the frame,
    // so the substitution is read there: one premise at a time, a premise already
    // stated under the current substitution binds nothing, and a premise that is not
    // stated is matched against every hypothesis and the substitution it makes is kept.
    //
    // WHAT THIS DOES NOT WIDEN. The conclusion still has to BE the goal at the
    // substitution - the check above is unchanged and runs first - so a goal the law
    // does not entail is refused exactly as before. What changes is where the
    // substitution comes from, not what the citation proves: every binder is still
    // instantiated with `all_elim` and every premise still has to be a hypothesis.
    for premise in &premises {
        // A PREMISE THAT STILL MENTIONS AN UNBOUND BINDER IS NOT "ALREADY STATED": the
        // binder left as a variable looks exactly like a hypothesis's variable of the
        // same name, so the match would succeed and the binder would stay unbound. That
        // is the shape the second division has - `(a = qp*k + rp) /\ (S(rp) + wp = k)`
        // against a hypothesis that spells the same letters - and it is why `qp` was
        // still unbound when `all_elim` reached it.
        let open = crate::show::free_vars(premise)
            .iter()
            .any(|v| binders.iter().any(|b| b == v) && !bind.contains_key(v.as_str()));
        if !open {
            if let Ok(stated) = subst_prop(premise, &bind) {
                if hyps.iter().any(|h| alpha_eq(h, &stated)) {
                    continue;
                }
            }
        }
        let mut solved = None;
        for h in hyps {
            let mut trial = bind.clone();
            if cite_props(premise, h, &binders, &mut trial)
                && subst_prop(premise, &trial).map(|p| alpha_eq(&p, h)).unwrap_or(false)
            {
                solved = Some(trial);
                break;
            }
        }
        if let Some(trial) = solved {
            bind = trial;
        }
    }
    let mut out = cited.clone();
    for x in &binders {
        let s = bind
            .get(x)
            .ok_or_else(|| format!("`{name}`: the goal does not fix the binder `{x}`"))?;
        out = all_elim(env, &out, s)
            .map_err(|e| format!("`{name}` at `{}`: {e:?}", crate::show::show_term(s)))?;
    }
    for premise in &premises {
        let at = subst_prop(premise, &bind).map_err(|e| format!("`{name}`: {e:?}"))?;
        let Some(h) = hyps.iter().find(|h| alpha_eq(h, &at)) else {
            return Err(format!(
                "`{name}` needs `{}` as a premise and no hypothesis states it",
                crate::show::show(&at)
            ));
        };
        let assumed = spelled_as(
            assume(env, h).map_err(|e| format!("`{name}`: {e:?}"))?,
            &at,
        );
        out = imp_elim(env, &out, &assumed)
            .map_err(|e| format!("`{name}` spending `{}`: {e:?}", crate::show::show(&at)))?;
    }
    if !alpha_eq(out.concl(), goal) {
        return Err(format!(
            "`{name}` instantiates to `{}` and the goal is `{}`, so the substitution captured a \
             variable and the step would prove a different statement",
            crate::show::show(out.concl()),
            crate::show::show(goal)
        ));
    }
    // The theorem the kernel built above is the check, not the answer: the answer is the
    // goal at the cost of a citation, which is one step and no binder. The cited entry
    // keeps its own number where it lives.
    // The theorem built above is the answer's warrant: its conclusion is the goal and its
    // hypotheses are the frame premises this citation spent. The cost is the citation's -
    // one step and no binder - but what it depends on is not the citation's to drop.
    let spent = out.hyps().to_vec();
    conclude_citation(env, "exact_law", goal.clone(), spent)
        .map_err(|e| format!("`{name}`: {e:?}"))
}

/// The falsehood a hypothesis states, peeling one constructor per application.
///
/// `nat_no_confusion` reads one level: `S(a) = S(b)` gives `a = b` and two
/// different constructors give `False`. A falsehood between two numerals, or
/// between a numeral and a successor chain, is therefore several applications
/// deep - `3 + t = 1` is `S(S(S(t))) = S(0)`, then `S(S(t)) = 0`, then `False` -
/// and this is that chain, each step the same rule applied to what it just
/// concluded. It stops at the first side the rule cannot read, which is what makes
/// `S(S(i)) = 2` not a falsehood: it peels to `S(i) = 1` and then to `i = 0`, and a
/// variable is not a constructor. Every step is the rule, so a theorem this returns
/// is a theorem the kernel built.
fn false_by_peeling(env: &Env, start: &Thm) -> Option<Thm> {
    let mut current = nat_no_confusion(env, start).ok()?;
    loop {
        // Each conclusion is either `False` or an equation strictly smaller than
        // the one it came from, so the loop ends: on a falsehood, or on the first
        // equation the rule will not read.
        if current.concl() == &Prop::False {
            return Some(current);
        }
        if !matches!(current.concl(), Prop::Eq(..)) {
            return None;
        }
        current = nat_no_confusion(env, &current).ok()?;
    }
}

/// Why a script did not close the goal it stated.
///
/// This is a type and not a rule. The interpreter already told these two apart, by
/// writing one of two sentences, and a caller that needed the difference had to match
/// the text. Which scripts apply, and what a step means, are exactly what they were.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScriptEnd {
    /// Every step applied and the goal is still open.
    OutOfSteps,
    /// The run stopped for another reason: a step that did not apply, a theorem that is
    /// not the goal, a composition that failed. The sentence is the one the kernel has
    /// always written.
    Stopped(String),
}

impl ScriptEnd {
    /// The sentence `run_script` returns for this end.
    pub fn message(&self) -> &str {
        match self {
            ScriptEnd::OutOfSteps => "the script ran out of steps with the goal open",
            ScriptEnd::Stopped(why) => why,
        }
    }
}

impl std::fmt::Display for ScriptEnd {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.message())
    }
}

/// Every other stop in the interpreter already carries a sentence, so `?` keeps working
/// and no message moves.
impl From<String> for ScriptEnd {
    fn from(why: String) -> Self {
        ScriptEnd::Stopped(why)
    }
}

pub fn run_script(env: &Env, text: &str) -> Result<Thm, String> {
    run_script_typed(env, text).map_err(|end| end.message().to_string())
}

/// The same run, with the reason it stopped as a value rather than a sentence.
pub fn run_script_typed(env: &Env, text: &str) -> Result<Thm, ScriptEnd> {
    run_script_traced_typed(env, text, &mut |_, _, _| {}, &mut |_, _, _, _| {})
}

/// The same interpreter, reporting the goal it is about to attack at each step.
///
/// `on_goal` is called with the step's number and the goal as that step sees it,
/// before the step runs, so a caller can print the state a refusal happened in.
/// The interpreter does not format anything itself: presentation is the caller's.
/// One goal on a script's stack, and everything the steps that follow it need.
///
/// The interpreter kept these four as locals while a script had one goal. A rule
/// whose premise is a theorem about a different proposition - `and_intro` with two
/// subgoals, `or_elim` with two branches, `exists_elim` with a branch,
/// `nat_strong_ind` with its step - has nowhere to put that theorem in a single
/// goal, so the four move into a frame and the interpreter holds a stack of them.
///
/// `hyps` is the frame's own: a branch that assumes a hypothesis must not leave it
/// for its sibling to use, which a flat list cannot say.
struct Frame<'e> {
    goal: Prop,
    hyps: Vec<Prop>,
    builds: Vec<StepBuild<'e>>,
    closed: Option<Thm>,
    /// What this frame waits for once a step has split it, innermost last.
    ///
    /// A stack and not one slot: a branch of a split can split again, and one slot
    /// meant the inner split overwrote the outer one - the outer split's remaining
    /// branches were dropped with no error, and the script closed a theorem that
    /// was a branch of a split nobody was waiting for. Nothing here may drop work:
    /// every split the steps made is on this stack until its branches are proved.
    splits: Vec<Split<'e>>,
}

/// The subgoals a split frame is waiting for.
///
/// `todo` holds the branches still to prove with the hypotheses each one starts
/// from, `done` the proofs that have arrived, and `combine` turns them into this
/// frame's own theorem. A branch's hypotheses are its own: that is why they travel
/// here and not in one list shared by the frame.
struct Split<'e> {
    todo: Vec<(Prop, Vec<Prop>)>,
    done: Vec<Thm>,
    combine: Box<dyn FnOnce(Vec<Thm>) -> Result<Thm, Error> + 'e>,
    /// How many builders the frame held when it split. The ones below the
    /// watermark were steps taken before the split and belong to the frame; the
    /// ones above it were taken inside a branch and belong to that branch.
    watermark: usize,
}

/// A variable's two constructors, as the two subgoals `induction_on` reads.
///
/// `p 0` is the goal from here and `all n. p n -> p (S n)` waits in the split, so
/// the word and the rule see the same two premises in the same order. `read_back`
/// is for a variable that is free in the goal rather than bound by it: the step
/// concludes `all n. p`, and `all_elim` at the variable is what turns that back
/// into the goal the frame is on. The kernel's one case principle is `Nat`'s -
/// `induction_on` is the only eliminator that reads a constructor - so the two
/// constructors are `0` and `S n` and there is no third.
fn constructor_split<'e>(
    env: &'e Env,
    name: &str,
    body: &Prop,
    hyps: &[Prop],
    watermark: usize,
    read_back: bool,
) -> Result<(Split<'e>, Prop, Vec<Prop>), Error> {
    // `read_back` is the variable free in the goal, and then the case split has to
    // substitute it in the frame as well as in the goal: a hypothesis about
    // `r + 1 + w` is about `r + 1 + 0` in the branch where `w` is zero. What makes
    // that sound is that the property inducted on is the frame's own - every
    // hypothesis in scope, then the goal - so the branch proves `H[0] -> goal[0]`,
    // which is that property at zero, and the last steps spend the original
    // hypotheses again to give the goal back.
    //
    // A goal that is a universal is the other case: its binder is inside the goal and
    // no hypothesis can mention it, so the property is the body and the hypotheses
    // stay where they are.
    let property = if read_back {
        hyps.iter().rev().fold(body.clone(), |acc, h| {
            Prop::Imp(Box::new(h.clone()), Box::new(acc))
        })
    } else {
        body.clone()
    };
    let at_zero = subst_var(body, name, &Term::Lit(0))?;
    let _at_succ = subst_var(body, name, &Term::succ(Term::var(name)))?;
    let property_at_succ = subst_var(&property, name, &Term::succ(Term::var(name)))?;
    let step_goal = Prop::All(intern(name),
        Box::new(Prop::Imp(Box::new(property.clone()), Box::new(property_at_succ))),
    );
    let substitute = |with: &Term| -> Result<Vec<Prop>, Error> {
        hyps.iter()
            .map(|h| subst_var(h, name, with))
            .collect::<Result<Vec<_>, _>>()
    };
    // The base branch carries the frame at zero, because the base it must prove is
    // `property[0]` and the property's premises are exactly those hypotheses.
    //
    // The step branch does not carry them. Its goal is `property -> property[S n]`,
    // and `property[S n]` is `H[S n] -> body[S n]`: the hypotheses the branch needs
    // are the premises of its own goal, and `intros` puts them in the frame. Putting
    // them in the frame as well is what made a script whose every branch closed
    // unable to generalise - an assumption mentioning `n` cannot be generalised
    // over `n`, and it does not have to be, because the goal already asks for it.
    let (base_hyps, step_hyps) = if read_back {
        (substitute(&Term::Lit(0))?, Vec::new())
    } else {
        (hyps.to_vec(), hyps.to_vec())
    };
    let proved = property;
    let variable = name.to_string();
    let frame_hyps = hyps.to_vec();
    let branch_hyps = base_hyps.clone();
    let split = Split {
        watermark,
        todo: vec![(step_goal, step_hyps)],
        done: Vec::new(),
        combine: Box::new(move |mut proofs| {
            let branch = proofs.remove(0);
            let step = proofs.remove(0);
            let mut base = branch;
            for h in branch_hyps.iter().rev() {
                base = imp_intro(env, h, &base)?;
            }
            let all = induction_on(env, &variable, &proved, &base, &step)?;
            if !read_back {
                return Ok(all);
            }
            let at_variable = all_elim(env, &all, &Term::var(&variable))?;
            // The original hypotheses, spent one at a time, give the goal back.
            let mut out = at_variable;
            for h in frame_hyps.iter() {
                out = imp_elim(env, &out, &assume(env, h)?)?;
            }
            Ok(out)
        }),
    };
    Ok((split, at_zero, base_hyps))
}

/// A disjunction hypothesis's two sides, as the two branches `or_elim` reads.
///
/// The branch that runs first is the left side's, and the right side waits: each
/// branch sees the context it started from plus its own side and nothing else. The
/// hypothesis is found by shape and newest first, which is the same rule `or_elim`
/// has always used - `cases` and `or_elim` are one route, measured once.
fn disjunction_split<'e>(
    env: &'e Env,
    goal: &Prop,
    hyps: &[Prop],
    watermark: usize,
) -> Option<(Split<'e>, Prop, Vec<Prop>)> {
    disjunction_split_at(env, goal, hyps, watermark, None)
}

/// The same split at a chosen hypothesis.
///
/// `None` is the newest disjunction, which is the step every entry written before
/// `or_elim <name>` was. `Some(at)` is that hypothesis: a frame with two
/// disjunctions in it has no other way to say which one the step splits, and the
/// newest is not always the one the script means.
fn disjunction_split_at<'e>(
    env: &'e Env,
    goal: &Prop,
    hyps: &[Prop],
    watermark: usize,
    at: Option<usize>,
) -> Option<(Split<'e>, Prop, Vec<Prop>)> {
    let disjunction = match at {
        Some(at) => {
            let h = hyps.get(at)?;
            if !matches!(h, Prop::Or(..)) {
                return None;
            }
            h.clone()
        }
        None => hyps.iter().rev().find(|h| matches!(h, Prop::Or(..)))?.clone(),
    };
    let (p, q) = match &disjunction {
        Prop::Or(p, q) => ((**p).clone(), (**q).clone()),
        _ => return None,
    };
    let mut left_hyps = hyps.to_vec();
    left_hyps.push(p.clone());
    let mut right_hyps = hyps.to_vec();
    right_hyps.push(q.clone());
    let split = Split {
        watermark,
        todo: vec![(goal.clone(), right_hyps)],
        done: Vec::new(),
        combine: Box::new(move |mut proofs| {
            let left = proofs.remove(0);
            let right = proofs.remove(0);
            let left = imp_intro(env, &p, &left)?;
            let right = imp_intro(env, &q, &right)?;
            or_elim(env, &assume(env, &disjunction)?, &left, &right)
        }),
    };
    Some((split, goal.clone(), left_hyps))
}

/// One rewrite step: the goal with the hypothesis's equation spent on it, and the
/// builder that turns the rewritten proof back into the proof of the goal as it
/// was written.
///
/// `word` is the step as the script spelled it, so a refusal names what the script
/// wrote. The hypothesis bites wherever it occurs, on either side of the goal and
/// not only on the left: a goal whose two sides both carry the term is the ordinary
/// case, and the side reported to `subst_eq` is the side that actually changed.
fn rewrite_goal<'e>(
    env: &'e Env,
    h: &Prop,
    goal: &Prop,
    word: &str,
    number: usize,
) -> Result<(Prop, StepBuild<'e>), String> {
    let (from, to) = match h {
        Prop::Eq(a, b) => (a.clone(), b.clone()),
        _ => {
            return Err(format!(
                "step {number} (`{word}`): the hypothesis is not an equation"
            ))
        }
    };
    let (l, r) = match goal {
        Prop::Eq(l, r) => (l.clone(), r.clone()),
        _ => {
            return Err(format!(
                "step {number} (`{word}`): the goal is not an equation"
            ))
        }
    };
    let l2 = rewrite(&l, &from, &to);
    let r2 = rewrite(&r, &from, &to);
    let side = match (l2 != l, r2 != r) {
        (true, true) => Side::Both,
        (true, false) => Side::Left,
        (false, true) => Side::Right,
        (false, false) => {
            return Err(format!(
                "step {number} (`{word}`): the hypothesis does not occur in the goal"
            ))
        }
    };
    // Whether the whole-side substitution backward is the EXACT inverse of the
    // whole-side substitution forward. It is not when the term being written already
    // occurs on the side: the second rewrite writes `k` into a side that already
    // contains `S(k)`, the backward step replaces both, and `subst_eq` refuses
    // because the occurrence the forward step made is gone. Measured on
    // `forall a q r k. a = q*S(k) + r -> r = k -> S(a) = (q+1)*S(k) + 0`, which
    // failed at composition while every step before it had closed.
    //
    // The inverse is checked rather than guessed: substituting back over the whole
    // side and comparing with the side the goal stated. When that is the side, the
    // step costs one rule, which is what every entry in the library measures; when
    // it is not, the positions are recorded and the discharge substitutes at them.
    let inverse_l = rewrite(&l2, &to, &from) == l;
    let inverse_r = rewrite(&r2, &to, &from) == r;
    let exact = match side {
        Side::Both => inverse_l && inverse_r,
        Side::Left => inverse_l,
        Side::Right => inverse_r,
    };
    let paths_l = if exact { Vec::new() } else { term_paths(&l, &from) };
    let paths_r = if exact { Vec::new() } else { term_paths(&r, &from) };
    let h = h.clone();
    let build: StepBuild<'e> = Box::new(move |t| {
        let eq = assume(env, &h)?;
        // Backwards: the proof is of the rewritten statement and the step hands
        // back the statement before it. With `convert` gone there is no
        // normalisation to spend first, so the hypothesis has to bite the goal
        // exactly as it is written.
        if exact {
            return subst_eq(env, &eq, &t, side, true);
        }
        // The positions the forward step wrote, put back one at a time. This costs a
        // rule per occurrence, which is why it is the fallback and not the rule.
        let back = sym(env, &eq)?;
        let mut t = t;
        for path in &paths_l {
            t = subst_eq_at(env, &back, &t, Side::Left, path)?;
        }
        for path in &paths_r {
            t = subst_eq_at(env, &back, &t, Side::Right, path)?;
        }
        Ok(t)
    });
    Ok((Prop::Eq(l2, r2), build))
}

/// The subterm of `t` whose polynomial is `part`, in the spelling `t` uses.
///
/// The match is made in normal forms, and a normal form is not a spelling: `2*R2` and
/// Every path of an exact occurrence of `target` inside `t`.
fn term_paths(t: &Term, target: &Term) -> Vec<Vec<Step>> {
    /// Every path under `t`, each prefixed with `step`, or `None` when `t` is a
    /// shape the walk cannot enter.
    fn under(t: &Term, target: &Term, step: Step) -> Option<Vec<Vec<Step>>> {
        Some(walk(t, target)?.into_iter().map(|mut p| {
            p.insert(0, step);
            p
        }).collect())
    }
    /// The paths in `t`, or `None` when `t` is a shape this walk does not know.
    fn walk(t: &Term, target: &Term) -> Option<Vec<Vec<Step>>> {
        if t == target {
            return Some(vec![Vec::new()]);
        }
        match t {
            Term::App(f, args) => {
                // A child the walk cannot enter holds no occurrence of the target,
                // so it costs its own paths and not the side's: skipping it is the
                // difference between one unknown leaf and no path at all.
                let mut out = Vec::new();
                if let Some(ps) = under(f, target, Step::Head) {
                    out.extend(ps);
                }
                for (i, a) in args.iter().enumerate() {
                    if let Some(ps) = under(a, target, Step::Arg(i)) {
                        out.extend(ps);
                    }
                }
                Some(out)
            }
            Term::Succ(a) => under(a, target, Step::Succ),
            _ => {
                sigha_base::law!(catchall);
                None
            }
        }
    }
    walk(t, target).unwrap_or_default()
}

/// `R2 + R2` are one polynomial and two terms. The substitution has to bite the term
/// the goal actually carries, so the part is looked up again in the side's own terms
/// rather than spelled from the polynomial.
/// The path of an exact occurrence of `target` inside `t`, if there is one.
fn term_path(t: &Term, target: &Term) -> Option<Vec<Step>> {
    if t == target {
        return Some(Vec::new());
    }
    let deeper = |a: &Term, step: Step| -> Option<Vec<Step>> {
        let mut path = term_path(a, target)?;
        path.insert(0, step);
        Some(path)
    };
    match t {
        Term::App(f, args) => {
            if let Some(path) = deeper(f, Step::Head) {
                return Some(path);
            }
            args.iter()
                .enumerate()
                .find_map(|(i, a)| deeper(a, Step::Arg(i)))
        }
        Term::Succ(a) => deeper(a, Step::Succ),
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

fn subterm_path_with_poly(t: &Term, part: &Poly) -> Option<Vec<Step>> {
    if poly_of("add", "mul", t).as_deref() == Some(part) {
        return Some(Vec::new());
    }
    let deeper = |a: &Term, step: Step| -> Option<Vec<Step>> {
        let mut path = subterm_path_with_poly(a, part)?;
        path.insert(0, step);
        Some(path)
    };
    match t {
        Term::App(f, args) => {
            if let Some(path) = deeper(f, Step::Head) {
                return Some(path);
            }
            args.iter()
                .enumerate()
                .find_map(|(i, a)| deeper(a, Step::Arg(i)))
        }
        Term::Succ(a) => deeper(a, Step::Succ),
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// `t` with the subterm at `path` replaced: one occurrence, where the match was made.
fn rewrite_at(t: &Term, path: &[Step], new: &Term) -> Term {
    let Some((step, rest)) = path.split_first() else {
        return new.clone();
    };
    match (step, t) {
        (Step::Succ, Term::Succ(a)) => Term::Succ(Box::new(rewrite_at(a, rest, new))),
        (Step::Head, Term::App(f, args)) => Term::App(
            Box::new(rewrite_at(f, rest, new)),
            args.clone(),
        ),
        (Step::Arg(i), Term::App(f, args)) => {
            let mut args = args.clone();
            if let Some(a) = args.get_mut(*i) {
                *a = rewrite_at(a, rest, new);
            }
            Term::App(f.clone(), args)
        }
        _ => t.clone(),
    }
}

/// Where a step sits inside a term: the function of an application, one of its
/// arguments, or the successor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Head,
    Arg(usize),
    Succ,
}

/// `subst_eq` at one occurrence: the equation's left side is the subterm at `path`,
/// and only that subterm changes. The plain `subst_eq` replaces every occurrence,
/// which is wrong for a step that means one of them - `D` appears twice on a side
/// that has already had one `D` substituted into it.
fn subst_eq_at(
    env: &Env,
    eq: &Thm,
    p: &Thm,
    side: Side,
    path: &[Step],
) -> Result<Thm, Error> {
    let (_, b) = match eq.concl() {
        Prop::Eq(a, b) => (a.clone(), b.clone()),
        _ => return Err(Error::Shape("subst_eq_at: the first premise is not an equation")),
    };
    let concl = match (side, p.concl()) {
        (Side::Left, Prop::Eq(l, r)) => Prop::Eq(rewrite_at(l, path, &b), r.clone()),
        (Side::Right, Prop::Eq(l, r)) => Prop::Eq(l.clone(), rewrite_at(r, path, &b)),
        _ => {
            return Err(Error::Shape(
                "subst_eq_at: a side needs an equation to rewrite",
            ))
        }
    };
    conclude(env, "subst_eq", &[eq, p], &[], concl)
}

/// A polynomial back to a term: the monomials summed, a coefficient as a product.
///
/// `poly_of` is what `identity` decides with, so a term built from a `Poly` is a
/// term `identity` will read as that polynomial - which is what lets the step below
/// show each side equal to a spelling that has the matched part as a subterm.
fn poly_to_term(p: &Poly) -> Term {
    let mut sum: Option<Term> = None;
    for (c, m) in p {
        if *c == 0 {
            continue;
        }
        let mut mono: Option<Term> = None;
        for v in m {
            mono = Some(match mono {
                None => v.clone(),
                Some(a) => Term::mul(a, v.clone()),
            });
        }
        let atom = mono.unwrap_or_else(|| Term::lit(1));
        let term = if *c == 1 {
            atom
        } else if *c < 0 {
            // A negative coefficient is the sign on the monomial: `Lit` stays a
            // non-negative numeral, so the term that carries `-3` is `Neg(3*a)`
            // and not a literal `-3`.
            Term::Neg(Box::new(if *c == -1 {
                atom
            } else {
                Term::mul(Term::lit((-*c) as u128), atom)
            }))
        } else {
            Term::mul(Term::lit(*c as u128), atom)
        };
        sum = Some(match sum {
            None => term,
            Some(a) => Term::add(a, term),
        });
    }
    sum.unwrap_or_else(|| Term::lit(0))
}

/// `goal - part`, monomial by monomial, or `None` when `part` is not a
/// sub-multiset of `goal`.
///
/// This is the matcher the rewrite below needs: `1 + k0*q + q + r` does not contain
/// `r + 1` as a term, and it does contain it as a sub-polynomial. Coefficients count:
/// `2*x` is not a sub-polynomial of `x`.
fn sub_poly(goal: &Poly, part: &Poly) -> Option<Poly> {
    let mut rest = goal.clone();
    for (c, m) in part {
        let mut found = false;
        for (rc, rm) in rest.iter_mut() {
            if rm == m && *rc >= *c {
                *rc -= *c;
                found = true;
                break;
            }
        }
        if !found {
            return None;
        }
    }
    rest.retain(|(c, _)| *c != 0);
    Some(rest)
}

/// What a step hands back: the goal after it, and the builder that turns a proof of
/// that goal into a proof of the goal the step was written against.
type StepBuild<'e> = Box<dyn FnOnce(Thm) -> Result<Thm, Error> + 'e>;

/// Every hypothesis of the frame with `from` replaced by `to`, one occurrence at a
/// time, and the build that derives each rewritten hypothesis from the one it came
/// from.
///
/// `subst_in` is `subst` without the restriction to the goal, so the hypothesis half
/// is `rewrite_in`'s: assume the hypothesis, substitute the equation at a path, and
/// repeat until no occurrence of `from` is left - `rewrite_in` stops after one
/// occurrence, which is why the same leaf needed four of them. The rewritten
/// hypothesis goes into the frame BESIDE the original, exactly as `rewrite_in`
/// leaves it: the frame is what the steps before this one built, and this step reads
/// it rather than replacing it.
///
/// What it does NOT reach: a hypothesis that is not an equation. `subst_eq_at` is
/// the rule that rewrites a hypothesis, and it rewrites a side of an equation, so a
/// disjunction or a quantified statement that mentions `from` is left in the frame
/// exactly as the step before wrote it. That is the scope of the rule and not a
/// silent pass: the equations are the ones this step moves, and a script that needs a
/// statement rewritten says so with the statement's own rules.
fn subst_in_frame<'e>(
    env: &'e Env,
    from: &Term,
    to: &Term,
    hyps: &mut Vec<Prop>,
    builds: &mut Vec<StepBuild<'e>>,
    number: usize,
) -> Result<(), String> {
    let eq_h = Prop::Eq(from.clone(), to.clone());
    let eq_thm = assume(env, &eq_h).map_err(|e| format!("step {number} (`subst_in`): {e:?}"))?;
    let mut rewritten: Vec<(Prop, Thm)> = Vec::new();
    for h in hyps.iter() {
        if *h == eq_h {
            continue;
        }
        if !matches!(h, Prop::Eq(..)) {
            continue;
        }
        let mut thm =
            assume(env, h).map_err(|e| format!("step {number} (`subst_in`): {e:?}"))?;
        let mut moved = false;
        loop {
            let next = match thm.concl() {
                Prop::Eq(l, r) => {
                    let mut found = None;
                    for (side, term) in [(Side::Left, l), (Side::Right, r)] {
                        if let Some(path) = term_path(term, from) {
                            found = Some((side, path));
                            break;
                        }
                    }
                    found
                }
                _ => {
                    sigha_base::law!(catchall);
                    None
                }
            };
            let Some((side, path)) = next else { break };
            thm = subst_eq_at(env, &eq_thm, &thm, side, &path)
                .map_err(|e| format!("step {number} (`subst_in`): {e:?}"))?;
            moved = true;
        }
        if moved {
            rewritten.push((thm.concl().clone(), thm));
        }
    }
    for (statement, thm) in rewritten {
        hyps.push(statement.clone());
        builds.push(Box::new(move |t| {
            let arrow = imp_intro(env, &statement, &t)?;
            imp_elim(env, &arrow, &thm)
        }));
    }
    Ok(())
}

/// `subst <a> = <b>`: the goal with EVERY occurrence of `a` replaced by `b`.
///
/// This is the step `rewrite` is not. `rewrite` reaches one occurrence per side per
/// step, and its polynomial fallback tries the reverse orientation first, so two
/// consecutive steps can undo each other: substituting `a := b + j` across a goal
/// that mentions `a` three times does not converge. Measured on
/// `b + j = a -> 3*(a*a + b*b) <= 3*(a*a) + 3*(a*b)`: four rewrites, and the two
/// sides end one term apart.
///
/// The step itself is substitution of equals and nothing wider: the whole
/// proposition rewritten forward, which is one `subst_eq`. The reverse substitution
/// is checked rather than assumed - writing `b` back over `a` on the new sides gives
/// the sides the goal stated exactly when `b` did not already occur on them - and when
/// it does not, the positions the step wrote are recorded and the discharge
/// substitutes at them, a rule per occurrence instead of one. The forward direction
/// is the only direction tried; a step that also searched backwards is the defect
/// this one exists to avoid.
fn subst_goal<'e>(
    env: &'e Env,
    from: &Term,
    to: &Term,
    goal: &Prop,
    number: usize,
    flip: bool,
) -> Result<(Prop, StepBuild<'e>), String> {
    if binder_captures(goal, to) {
        return Err(format!(
            "step {number} (`subst {} = {}`): `{}` would be captured by a binder in the goal, \
             and this refuses rather than renames",
            crate::show::show_term(from),
            crate::show::show_term(to),
            crate::show::show_term(to)
        ));
    }
    let new_goal = rewrite_prop(goal, from, to);
    if new_goal == *goal {
        return Err(format!(
            "step {number} (`subst {} = {}`): the equation does not occur in the goal",
            crate::show::show_term(from),
            crate::show::show_term(to)
        ));
    }
    // Whether writing `b` back for `a` over the new goal is the exact inverse of what
    // the step wrote. It is not when `b` already occurred where the step wrote, which
    // is the case the positions below are for.
    let exact = rewrite_prop(&new_goal, to, from) == *goal;
    // Deepest first: an occurrence inside another occurrence has to be put back
    // before the one that contains it, or the outer substitution replaces the term
    // the inner path was about.
    let (mut paths_l, mut paths_r) = if exact || !matches!(goal, Prop::Eq(_, _)) {
        (Vec::new(), Vec::new())
    } else {
        match goal {
            Prop::Eq(l, r) => (term_paths(l, from), term_paths(r, from)),
            _ => (Vec::new(), Vec::new()),
        }
    };
    paths_l.sort_by_key(|p| std::cmp::Reverse(p.len()));
    paths_r.sort_by_key(|p| std::cmp::Reverse(p.len()));
    // The hypothesis as the frame states it: the equation the step named, or the
    // same equation the other way round, which is how a premise arrives from an
    // existential (`b <= a` opens as `b + j = a`). The substitution still runs in one
    // direction - `a` becomes `b` - and the flip costs one `sym`.
    let h = if flip {
        Prop::Eq(to.clone(), from.clone())
    } else {
        Prop::Eq(from.clone(), to.clone())
    };
    let goal_is_eq = matches!(goal, Prop::Eq(_, _));
    let to_shown = crate::show::show_term(to);
    let build: StepBuild<'e> = Box::new(move |t| {
        let eq = assume(env, &h)?;
        let eq = if flip { sym(env, &eq)? } else { eq };
        // Backwards: the proof is of the goal after the substitution and the step
        // hands back the goal before it.
        if exact {
            return subst_eq(env, &eq, &t, Side::Both, true);
        }
        if !goal_is_eq {
            return Err(Error::Refused(format!(
                "subst: `{to_shown}` already occurs in the goal, and only an equation goal can \
                 be put back one occurrence at a time"
            )));
        }
        let back = sym(env, &eq)?;
        let mut t = t;
        for path in &paths_l {
            t = subst_eq_at(env, &back, &t, Side::Left, path)?;
        }
        for path in &paths_r {
            t = subst_eq_at(env, &back, &t, Side::Right, path)?;
        }
        Ok(t)
    });
    Ok((new_goal, build))
}

/// Whether the variable `name` occurs free in the proposition.
fn mentions_var(p: &Prop, name: &str) -> bool {
    crate::show::free_vars(p).iter().any(|v| v == name)
}

/// Whether substituting `to` would be captured by a binder in `p`: a binder whose
/// name occurs in the term written under it would take a free variable for its own,
/// and the substitution refuses instead of renaming.
fn binder_captures(p: &Prop, to: &Term) -> bool {
    match p {
        Prop::Eq(_, _) | Prop::False => false,
        Prop::All(x, b) | Prop::Exists(x, b) | Prop::AllTy(x, _, b) => {
            mentions(to, x.as_str()) || binder_captures(b, to)
        }
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            binder_captures(a, to) || binder_captures(b, to)
        }
        Prop::Call(_, _) => false,
    }
}

/// `rewrite <a> = <b>` where the equation bites a sub-polynomial, not a subterm.
///
/// After `rewrite n = q*(k0 + 1) + r` the goal is `(q*(k0+1)+r)+1 = (q+1)*(k0+1)+0`,
/// and the second equation `r + 1 + 0 = k0 + 1` occurs nowhere in it as a term: the
/// `1` sits at the front of the normal form and the `r` at the end. The maths is
/// still substitution of equals, done inside the normal form the tree already has,
/// so the matcher is multiset inclusion over `poly_of`'s monomials.
///
/// The bridge is kernel work and nothing else: each side is shown equal to a
/// spelling by `identity`, the hypothesis is lifted to the matched part by `trans`,
/// and the goal comes back by `subst_eq`. No rule is added and nothing here decides
/// arithmetic.
/// Which side of the goal, which orientation of the hypothesis, the part that was
/// matched, what it becomes, and what is left of the side.
type RewriteMatch = (bool, bool, Poly, Poly, Option<Poly>, Option<Term>);

fn sub_polynomial_rewrite<'e>(
    env: &'e Env,
    from: &Term,
    to: &Term,
    goal: &Prop,
    number: usize,
    named_side: Option<bool>,
) -> Result<(Prop, StepBuild<'e>), String> {
    let (l, r) = match goal {
        Prop::Eq(l, r) => (l.clone(), r.clone()),
        _ => {
            return Err(format!(
                "step {number} (`rewrite`): the goal is not an equation"
            ))
        }
    };
    let normal = |t: &Term| -> Result<Term, String> {
        env.normal(t)
            .map(|(n, _)| n)
            .map_err(|e| format!("step {number} (`rewrite`): {e:?}"))
    };
    // Owned, because the bridge below moves them into the builder.
    let (from, to) = (from.clone(), to.clone());
    let (ln, rn) = (normal(&l)?, normal(&r)?);
    let (hn_from, hn_to) = (normal(&from)?, normal(&to)?);
    let poly = |t: &Term| -> Result<Poly, String> {
        poly_of("add", "mul", t).ok_or_else(|| {
            format!(
                "step {number} (`rewrite`): `{}` is not a polynomial in `add` and `mul`",
                crate::show::show_term(t)
            )
        })
    };
    let (p_ln, p_rn) = (poly(&ln)?, poly(&rn)?);
    let (p_from, p_to) = (poly(&hn_from)?, poly(&hn_to)?);
    // Which side of the goal, which orientation of the hypothesis, the part that was
    // matched, what it becomes, and what is left of the side.
    // The sides the step may look at: both, or the one it named.
    let sides: [(bool, &Poly); 2] = [(true, &p_ln), (false, &p_rn)];
    // The sixth field is the term the part was found in when it was found as an
    // exact subterm: the goal's own spelling, not its normal form.
    let mut chosen: Option<RewriteMatch> = None;
    // A product side matches exactly and only. Its normal form is a sum, so a
    // polynomial match there rewrites a summand the goal does not contain:
    // `S(p)*S(q)` became `S(S(k)) + (q + p*q)` because `1 + p` is a sub-polynomial
    // of `1 + p + q + p*q`. On a product the match is the hypothesis's own side, term
    // for term, and there is no polynomial fallback - so an equation whose side is
    // not a factor of the product refuses instead of rewriting a sum that is not
    // there. Every other side keeps the polynomial match the library was written
    // against.
    for (left, side) in sides.iter().copied() {
        if named_side.is_some_and(|want| want != left) {
            continue;
        }
        let side_written = if left { &l } else { &r };
        let is_product = matches!(
            side_written,
            Term::App(head, _) if matches!(&**head, Term::Name(n) if n == "mul")
        );
        if is_product {
            // The hypothesis's right side first, for the reason the fallback below
            // gives: a factor rewrite usually moves a name INTO the goal, and trying
            // the forward direction first lets the next step of the same equation
            // substitute straight back and undo this one.
            for (forward, part, target) in [(false, &to, &from), (true, &from, &to)] {
                if term_path(side_written, part).is_some() {
                    chosen = Some((
                        left,
                        forward,
                        poly_of("add", "mul", part).unwrap_or_default(),
                        poly_of("add", "mul", target).unwrap_or_default(),
                        None,
                        Some(side_written.clone()),
                    ));
                    break;
                }
            }
            if chosen.is_some() {
                break;
            }
            continue;
        }
        for (forward, part, target) in [(true, &p_from, &p_to), (false, &p_to, &p_from)] {
            if let Some(rest) = sub_poly(side, part) {
                chosen = Some((left, forward, part.clone(), target.clone(), Some(rest), None));
                break;
            }
        }
        if chosen.is_some() {
            break;
        }
    }
    // A part that is not an additive component of the side can still be a term of it:
    // `D` inside `6*(D*D)` is a factor, not a summand, and a substitution that only
    // reads sums cannot reach it. The match is the same one - a subterm whose
    // polynomial is the part - and the substitution is the same one, at the path it
    // was found at, so nothing is respelled and no `rest` is needed.
    if chosen.is_none() {
        for (left, side) in [(true, &ln), (false, &rn)] {
            if named_side.is_some_and(|want| want != left) {
                continue;
            }
            // The right side of the hypothesis first, and the order matters: a term
            // that is a factor rather than a summand is usually the name the goal is
            // being moved into (`D` for `2*R1 + k1`), and once one occurrence is
            // substituted the *other* side of the hypothesis is a term of the goal -
            // so the forward orientation matches too, substitutes it straight back,
            // and two consecutive steps undo each other. Trying the right side first
            // keeps every step in the same direction until the part is gone.
            for (forward, part, target) in [(false, &p_to, &p_from), (true, &p_from, &p_to)] {
                if subterm_path_with_poly(side, part).is_some() {
                    chosen = Some((
                        left,
                        forward,
                        part.clone(),
                        target.clone(),
                        None,
                        Some(side.clone()),
                    ));
                    break;
                }
            }
            if chosen.is_some() {
                break;
            }
        }
    }
    let Some((left, forward, part, target, rest, found_in)) = chosen else {
        // A step that names a side and finds the hypothesis on the other one is the
        // commonest way to read this refusal as a defect in the matcher: "neither side
        // matched" is true of the side the step was told to look at and false of the
        // goal, and the reader is left to find the one word that differs. Say where
        // the term is instead.
        if let Some(named) = named_side {
            let named_word = if named { "left" } else { "right" };
            let other_word = if named { "right" } else { "left" };
            let other_side = if named { &rn } else { &ln };
            let other_poly = if named { &p_rn } else { &p_ln };
            let occurs = sub_poly(other_poly, &p_from).is_some()
                || sub_poly(other_poly, &p_to).is_some()
                || subterm_path_with_poly(other_side, &p_from).is_some()
                || subterm_path_with_poly(other_side, &p_to).is_some();
            let hypothesis = format!(
                "`{} = {}`",
                crate::show::show_term(&hn_from),
                crate::show::show_term(&hn_to)
            );
            let goal_text = format!(
                "`{} = {}`",
                crate::show::show_term(&ln),
                crate::show::show_term(&rn)
            );
            return Err(if occurs {
                format!(
                    "step {number} (`rewrite {named_word}`): the hypothesis {hypothesis} is not on \
                     the {named_word} side of the goal {goal_text}, and it is on the {other_word} \
                     side: write `rewrite {other_word}` for the same equation, or `rewrite` alone \
                     to let the step pick the side"
                )
            } else {
                format!(
                    "step {number} (`rewrite {named_word}`): the hypothesis {hypothesis} is on \
                     neither side of the goal {goal_text}, so the {named_word} side has nothing \
                     for it to rewrite"
                )
            });
        }
        return Err(format!(
            "step {number} (`rewrite`): neither side of the normalised hypothesis `{} = {}` is a \
             sub-polynomial of the normalised goal `{} = {}`",
            crate::show::show_term(&hn_from),
            crate::show::show_term(&hn_to),
            crate::show::show_term(&ln),
            crate::show::show_term(&rn)
        ));
    };
    let m_term = poly_to_term(&part);
    let target_term = poly_to_term(&target);
    let rest_term = rest.as_ref().map(poly_to_term);
    // The side as it stands, and the same side with the matched part replaced. When
    // the part occurs in the side as a term - the ordinary case for the second of two
    // rewrites - the substitution bites that occurrence and nothing is respelled:
    // rebuilding the side out of polynomials is what left the *next* rewrite looking
    // for a shape it could not name.
    let side_term = found_in.unwrap_or_else(|| if left { ln.clone() } else { rn.clone() });
    // The part in the goal's own spelling, and the hypothesis's own spelling of what
    // it becomes: the substitution bites terms, so both ends are terms the tree
    // carries rather than polynomial spellings of them.
    let found = subterm_path_with_poly(&side_term, &part);
    // The bridge below ends at the target as a polynomial, so the side carries the
    // same spelling: one occurrence changes and every other term on the side keeps
    // the spelling it had, which is what the next step's own match reads.
    let replaced = match &found {
        Some(path) => rewrite_at(&side_term, path, &target_term),
        None => side_term.clone(),
    };
    let direct = found.is_some() && replaced != side_term;
    let spelled = if direct {
        replaced
    } else {
        match &rest_term {
            Some(rest_term) => Term::add(target_term.clone(), rest_term.clone()),
            None => {
                return Err(format!(
                    "step {number} (`rewrite`): `{}` is already what the equation makes it, so \
                     the step would change nothing",
                    crate::show::show_term(&side_term)
                ))
            }
        }
    };
    let new_goal = if left {
        Prop::Eq(spelled, rn.clone())
    } else {
        Prop::Eq(ln.clone(), spelled)
    };
    // The bridge is built over normal forms only, because `identity(env, &Eq(a, b))`
    // concludes `Eq(a, normal(b))`: an equation whose right side is not normal is an
    // equation whose right side is not the term the next `subst_eq` will look for.
    let whole = rest_term
        .as_ref()
        .map(|rest| Term::add(m_term.clone(), rest.clone()));
    let build: StepBuild<'e> = Box::new(move |t: Thm| {
        let side = if left { Side::Left } else { Side::Right };
        // `identity` concludes the goal it was handed, so an equation between two
        // terms of one polynomial is exactly that equation, and `subst_eq` can look
        // for either side of it.
        let eq_terms = |a: Term, b: Term| -> Result<Thm, Error> {
            identity(env, &Prop::Eq(a, b))
        };
        let refuse = |what: &str, e: Error| {
            Error::Refused(format!(
                "rewrite: the equation `{}` does not occur on the {what} side of `{}`: {e:?}",
                crate::show::show_term(&m_term),
                crate::show::show_term(&side_term)
            ))
        };
        let assumed = assume(env, &Prop::Eq(from.clone(), to.clone()))?;
        // `m = target`: the matched part equals what it becomes. The part is the
        // hypothesis's own side, and the hypothesis supplies the rest.
        let (m_is, other) = if forward {
            (from.clone(), to.clone())
        } else {
            (to.clone(), from.clone())
        };
        // Backwards: the proof is of the goal after the substitution and this step
        // hands back the goal before it.
        let to_part = eq_terms(m_term.clone(), m_is)?;
        let from_hypothesis = if forward {
            assumed
        } else {
            sym(env, &assumed)?
        };
        let to_target = eq_terms(other, target_term.clone())?;
        let lifted = trans(env, &to_part, &trans(env, &from_hypothesis, &to_target)?)?;
        let after = if direct {
            // The part was replaced where it stood, so the two sides differ in one
            // spot and are equal polynomials: `identity` states the step as one
            // equation, and it is joined to the proof of the goal after it. Nothing
            // here searches the side for a term, which is what a substitution would
            // have to do and what it gets wrong when the replacement also occurs
            // somewhere else on the side.
            let path = found.clone().unwrap_or_default();
            let refl_side = refl(env, &side_term)?;
            let e = subst_eq_at(env, &lifted, &refl_side, Side::Left, &path)?;
            // `subst_eq_at` runs the equation forward - the part becomes what it
            // becomes - so the step as a whole needs the other direction: from the
            // side with the part to the side without it.
            let back_to_side = sym(env, &e)?;
            if left {
                trans(env, &back_to_side, &t)?
            } else {
                trans(env, &t, &sym(env, &back_to_side)?)?
            }
        } else {
            let at_part = subst_eq(env, &lifted, &t, side, true)
                .map_err(|e| refuse("matched", e))?;
            // The side was respelled as `matched + rest`, so that spelling has to be
            // shown equal to the side the goal states.
            let whole = whole.clone().ok_or_else(|| {
                Error::Refused("rewrite: the respelled side has no `rest` to join".to_string())
            })?;
            let id_whole = eq_terms(whole, side_term.clone())?;
            subst_eq(env, &id_whole, &at_part, side, false)
                .map_err(|e| refuse("spelled", e))?
        };
        let goal_side = if left { l.clone() } else { r.clone() };
        let restored = subst_eq(env, &eq_terms(goal_side, side_term.clone())?, &after, side, true)
            .map_err(|e| refuse("goal", e))?;
        // The side that was not rewritten is the goal's own in the new goal, and the
        // last identity puts it back as written.
        let (other_side, other_pair) = if left {
            (Side::Right, (r.clone(), rn.clone()))
        } else {
            (Side::Left, (l.clone(), ln.clone()))
        };
        subst_eq(env, &eq_terms(other_pair.0, other_pair.1)?, &restored, other_side, true)
    });
    Ok((new_goal, build))
}


/// The term that makes `body` the `goal`, when `body` is a pattern with `x` as its
/// only hole and `goal` is an instance of it.
///
/// This is a match and not a search: every constructor is read in lockstep, `x` is
/// bound to the goal's subterm at its first occurrence and must agree at the rest,
/// and a binder that would capture `x` refuses the whole match. A `None` here is the
/// refusal that keeps `imp_elim` from concluding anything but an instance of what the
/// arrow says.
fn instance_of(body: &Prop, x: &str, goal: &Prop) -> Option<Term> {
    /// The match's own state: the hole's name, the term it was bound to, and the
    /// binder names on each side, innermost last.
    struct Match<'a> {
        x: &'a str,
        found: Option<Term>,
        left: Vec<String>,
        right: Vec<String>,
    }

    /// The depth of the nearest binder that binds `name`, counted from the innermost.
    fn bound(name: &str, binders: &[String]) -> Option<usize> {
        binders.iter().rev().position(|binder| binder == name)
    }
    fn term(pattern: &Term, actual: &Term, m: &mut Match<'_>) -> bool {
        if let Term::Var(name) = pattern {
            if name == m.x && bound(name.as_str(), &m.left).is_none() {
                if m.found.is_none() {
                    m.found = Some(actual.clone());
                    return true;
                }
                return m.found.as_ref() == Some(actual);
            }
        }
        match (pattern, actual) {
            (Term::Var(a), Term::Var(b)) => match (bound(a.as_str(), &m.left), bound(b.as_str(), &m.right)) {
                (Some(i), Some(j)) => i == j,
                (None, None) => a == b,
                _ => false,
            },
            (Term::Lit(a), Term::Lit(b)) => a == b,
            (Term::Name(a), Term::Name(b)) => a == b,
            (Term::Succ(a), Term::Succ(b)) => term(a, b, m),
            (Term::App(fa, aa), Term::App(fb, ab)) => {
                fa == fb
                    && aa.len() == ab.len()
                    && aa.iter().zip(ab.iter()).all(|(p, a)| term(p, a, m))
            }
            _ => false,
        }
    }
    fn under(y: Sym, z: Sym, p: &Prop, a: &Prop, m: &mut Match<'_>) -> bool {
        m.left.push(y.as_str().to_string());
        m.right.push(z.as_str().to_string());
        let same = prop(p, a, m);
        m.left.pop();
        m.right.pop();
        same
    }
    fn prop(pattern: &Prop, actual: &Prop, m: &mut Match<'_>) -> bool {
        match (pattern, actual) {
            (Prop::Eq(a, b), Prop::Eq(c, d)) => term(a, c, m) && term(b, d, m),
            // A binder is matched by what it binds and not by its name: `forall m. p`
            // and `forall q. p` are one statement, and the body's own variables are
            // compared at the depth of the binder that binds them.
            (Prop::All(y, p), Prop::All(z, a)) => under(*y, *z, p, a, m),
            (Prop::Exists(y, p), Prop::Exists(z, a)) => under(*y, *z, p, a, m),
            (Prop::Imp(p, q), Prop::Imp(a, b)) => prop(p, a, m) && prop(q, b, m),
            (Prop::And(p, q), Prop::And(a, b)) => prop(p, a, m) && prop(q, b, m),
            (Prop::Or(p, q), Prop::Or(a, b)) => prop(p, a, m) && prop(q, b, m),
            (Prop::False, Prop::False) => true,
            (Prop::Call(f, fa), Prop::Call(g, ga)) => {
                f == g
                    && fa.len() == ga.len()
                    && fa.iter().zip(ga.iter()).all(|(p, a)| term(p, a, m))
            }
            _ => false,
        }
    }
    let mut m = Match { x, found: None, left: Vec::new(), right: Vec::new() };
    if prop(body, goal, &mut m) {
        // A body that does not mention the bound variable at all is still an
        // instance of the universal - at every term - so the instantiation is
        // whatever `all_elim` will take, and zero is always a term of this sort.
        Some(m.found.unwrap_or_else(|| Term::lit(0)))
    } else {
        None
    }
}

/// Peel a hypothesis down to the goal, one layer at a time.
///
/// A `forall` is instantiated - at the next term the step wrote, or, when the step
/// wrote none, at the term the goal fixes - and an arrow is spent from the frame
/// when a hypothesis states its premise. The walk stops when it reaches the goal and
/// refuses anywhere else, so the theorem it hands back concludes the goal or the
/// step fails: there is no partial peel and no guess.
///
/// This is the operation `all_elim` and `imp_elim` are the two halves of. A
/// hypothesis `forall x. A x -> B x` needs one of each, and neither word does the
/// pair: `all_elim` leaves the instance in the frame and `imp_elim` spends an arrow
/// whose consequent is already the goal, so a proof writes them one after the other
/// and the frame carries the instance between them. `exact_law` walks the same four
/// steps over a library entry, but it reads every binder off the goal; here the
/// terms are the ones the step wrote, which is what a law whose premise names a
/// binder the goal never mentions needs.
fn peel_to_goal(
    env: &Env,
    hypothesis: &Prop,
    goal: &Prop,
    hyps: &[Prop],
    written: &[Term],
) -> Result<Thm, String> {
    let mut out = assume(env, hypothesis).map_err(|e| format!("{e:?}"))?;
    let mut body = hypothesis.clone();
    let mut at = 0usize;
    loop {
        // The goal is the statement, not the spelling: a body that is the goal under
        // another binder name has reached it, and the theorem handed back says what
        // the goal says.
        if alpha_eq(&body, goal) {
            return Ok(spelled_as(out, goal));
        }
        match body.clone() {
            Prop::All(x, inner) => {
                let term = match written.get(at) {
                    Some(term) => term.clone(),
                    None => match instance_of(&inner, x.as_str(), goal) {
                        Some(term) => term,
                        None => {
                            return Err(format!(
                                "the binder `{x}` has no term: the goal does not fix it and the \
                                 step wrote none"
                            ))
                        }
                    },
                };
                at += 1;
                out = all_elim(env, &out, &term).map_err(|e| format!("{e:?}"))?;
                body = subst_var_alpha(&inner, x.as_str(), &term).map_err(|e| format!("{e:?}"))?;
            }
            Prop::Imp(premise, conclusion) => {
                // The premise is a statement too, and it is found the way every other
                // premise in this file is found: `find_statement` tries the exact spelling
                // first and then the polynomial comparison, so a hypothesis that is the
                // premise written another way - `(x + a) + c = (b + a) + c` against
                // `x + (a + c) = b + (a + c)` - is the premise and not a missing one. This
                // was `alpha_eq` alone, the last place in the tree that matched a premise
                // by its spelling, and it refused a peel whose hypothesis came from a rule
                // result carrying the kernel's spelling against a premise the script typed.
                // EVERY HYPOTHESIS THAT STATES THE PREMISE, tried newest first, because a
                // frame can hold several statements that are the premise up to the
                // polynomial normal form and only one of them has to be the one the script
                // meant. The exact spelling is tried before any rearrangement, so a step
                // that matched before keeps its meaning and its cost.
                let mut candidates: Vec<Prop> = Vec::new();
                // The exact spelling in the order this walk has always taken it - oldest
                // first - so a step that matched before picks the same hypothesis it did.
                for h in hyps.iter() {
                    if alpha_eq(h, premise.as_ref()) {
                        candidates.push(h.clone());
                    }
                }
                for h in hyps.iter().rev() {
                    if same_statement(env, h, premise.as_ref()) && !candidates.contains(h) {
                        candidates.push(h.clone());
                    }
                }
                let mut spent: Option<Thm> = None;
                for stated in &candidates {
                    let assumed = spelled_as(
                        assume(env, stated).map_err(|e| format!("{e:?}"))?,
                        &premise,
                    );
                    if let Ok(step) = imp_elim(env, &out, &assumed) {
                        spent = Some(step);
                        break;
                    }
                }
                let Some(step) = spent else {
                    return Err(format!(
                        "no hypothesis states the arrow's premise `{}`",
                        crate::show::show(&premise)
                    ));
                };
                out = step;
                body = *conclusion;
            }
            _ => {
                // An existential is the one shape a script reaches for here and `elim`
                // cannot open: `obtain <fresh>` is the word that does. A message that says
                // only what `elim` will not take leaves the reader searching for a word
                // that already exists - measured: `elim` on `exists k. p + k = f(p)` said
                // "neither an arrow nor a universal", and the conclusion drawn from it was
                // that the language had no existential elimination at all.
                if matches!(&body, Prop::Exists(..)) {
                    return Err(format!(
                        "the hypothesis is an existential at `{}`, and `elim` opens arrows and \
                         universals; for an existential hypothesis use `obtain <fresh>`",
                        crate::show::show(&body)
                    ));
                }
                return Err(format!(
                    "the hypothesis is neither an arrow nor a universal at `{}`, and it is not \
                     the goal",
                    crate::show::show(&body)
                ))
            }
        }
    }
}

struct Handle {
    /// The statement with the environment's definitions spent on it.
    expanded: Prop,
    /// The statement as the script wrote it.
    written: Prop,
}

impl Handle {
    /// Read the statement a step wrote, or `None` when it wrote none.
    ///
    /// `word` is the step's own name and `number` its place in the script, because
    /// the refusal is the one this step has always given and it names the step.
    fn read(
        env: &Env,
        statement: Option<&Prop>,
        word: &str,
        number: usize,
        in_frame: &[String],
    ) -> Result<Option<Handle>, String> {
        let Some(written) = statement else {
            return Ok(None);
        };
        // A NAME THAT IS NOT DECLARED IS A VARIABLE, and the two spellings have to
        // compare equal or a step cannot name the hypothesis it can see. The reader
        // builds `f(j)` as a call by the name `f` when it does not know that a binder
        // bound `f`, while the goal - elaborated under the binders - holds `Var("f")`.
        // Measured, that made `all_elim (forall j. f(j) = f(j)) 0` refuse with the
        // statement in plain sight in the frame. The same step on `a + j = a + j`,
        // where no name is undeclared, closes in seven steps - so the difference is
        // the spelling and not the step.
        let expanded = env
            .expand(written)
            .map_err(|e| format!("step {number} (`{word}`): {e:?}"))?;
        Ok(Some(Handle {
            expanded: lower_to_frame_variables(env, &expanded, in_frame),
            written: lower_to_frame_variables(env, written, in_frame),
        }))
    }

    /// Whether `h` is the statement this handle names, in either spelling.
    fn is(&self, h: &Prop) -> bool {
        h == &self.expanded || h == &self.written
    }

    /// Whether the frame holds the statement at all.
    ///
    /// A named step that found nothing has two failures worth telling apart: the
    /// statement is not in the frame, or it is there in a shape the step cannot
    /// use. The first is a script that named the wrong hypothesis, the second is a
    /// script that named the right one for the wrong step, and the two repairs are
    /// different scripts.
    fn present(&self, hyps: &[Prop]) -> bool {
        hyps.iter().any(|h| self.is(h))
    }
}

/// The step a script has just finished, as the caller watches it: the step's number,
/// the goal it proved, the frame it proved it in, and whether that frame closed.
type AfterStep<'a> = dyn FnMut(usize, &Prop, &[Prop], bool) + 'a;

pub fn run_script_traced<'e>(
    env: &'e Env,
    text: &str,
    on_goal: &mut dyn FnMut(usize, &Prop, &[Prop]),
    on_after: &mut AfterStep<'_>,
) -> Result<Thm, String> {
    run_script_traced_typed(env, text, on_goal, on_after).map_err(|end| end.message().to_string())
}

/// `run_script_traced`, with the reason it stopped as a value rather than a sentence.
pub fn run_script_traced_typed<'e>(
    env: &'e Env,
    text: &str,
    on_goal: &mut dyn FnMut(usize, &Prop, &[Prop]),
    on_after: &mut AfterStep<'_>,
) -> Result<Thm, ScriptEnd> {
    let parsed = crate::script::parse_text(text).map_err(|e| format!("{e:?}"))?;
    let quoted = quoted_names(text);
    run_steps(env, &parsed.goal, &parsed.steps, &[], &quoted, on_goal, on_after)
}

/// Every identifier a script writes, by name.
///
/// The interpreter builds one binder of its own - the smaller variable of an
/// induction - and a fresh name for it has to avoid the names the script already
/// spells. A script that quotes an induction hypothesis quotes its spelling and not
/// its meaning: `all_elim (forall m. ((exists k. ...` matches a statement written
/// with those names, so a name that moves under it is the name that breaks it.
fn quoted_names(text: &str) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    let mut word = String::new();
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '\'' {
            word.push(ch);
        } else if !word.is_empty() {
            out.insert(std::mem::take(&mut word));
        }
    }
    if !word.is_empty() {
        out.insert(word);
    }
    out
}

/// A name for the binder the interpreter writes itself, when the one it would write
/// is captured.
///
/// Absent from the proposition being substituted into, from the frame, and from every
/// name the script quotes - the three places a collision can come from. Numbered the
/// way `fresh_name` numbers the definitions' binders, so a reader meets one convention
/// and not two.
fn fresh_step_name(
    base: &str,
    body: &Prop,
    hyps: &[Prop],
    quoted: &std::collections::BTreeSet<String>,
) -> String {
    let mut n = 1usize;
    loop {
        let candidate = format!("{base}_{n}");
        if !quoted.contains(&candidate)
            && !mentions_prop(body, &candidate)
            && !hyps.iter().any(|h| mentions_prop(h, &candidate))
        {
            return candidate;
        }
        n += 1;
    }
}

/// Run a list of steps against a goal and hand back the theorem they built.
///
/// This is the walk `run_script_traced` has always done, lifted out of it so a
/// step can hand a *nested* list of steps its own goal: `have` proves its statement
/// with a script written inside the script, and the nested run has to be the same
/// interpreter, with the same refusals at the end - the theorem is the goal and
/// nothing is left assumed - or the two would drift.
/// Every variable the goal and the hypotheses carry, by name.
fn frame_variables(goal: &Prop, hyps: &[Prop]) -> Vec<String> {
    fn term(t: &Term, out: &mut Vec<String>) {
        match t {
            Term::Var(n) => {
                if !out.iter().any(|x| x.as_str() == n.as_str()) {
                    out.push(n.as_str().to_string());
                }
            }
            Term::Lit(_) | Term::Name(_) => {}
            Term::Succ(a) | Term::Neg(a) => term(a, out),
            Term::Sub(a, b) => {
                term(a, out);
                term(b, out);
            }
            Term::Lam(_, a) => term(a, out),
            Term::App(f, args) => {
                term(f, out);
                for a in args {
                    term(a, out);
                }
            }
        }
    }
    fn prop(p: &Prop, out: &mut Vec<String>) {
        match p {
            Prop::Eq(a, b) => {
                term(a, out);
                term(b, out);
            }
            Prop::All(_, b) | Prop::Exists(_, b) | Prop::AllTy(_, _, b) => prop(b, out),
            Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
                prop(a, out);
                prop(b, out);
            }
            Prop::False => {}
            Prop::Call(_, args) => {
                for a in args {
                    term(a, out);
                }
            }
        }
    }
    let mut out = Vec::new();
    prop(goal, &mut out);
    for h in hyps {
        prop(h, &mut out);
    }
    out
}

/// The statement with every undeclared name the frame carries as a variable read as that
/// variable. A name that no binder in the frame carries is left as the call it was, so a
/// `have` about a name nothing bound is still refused.
/// The one place a name becomes the frame's variable: `Name(n)` reads as a call by
/// a name, and a name the frame holds is a variable there.
///
/// This is the whole of the lowering. A statement and a term written on a step go
/// through it, so a step that names a hypothesis and a step that names a term in
/// that hypothesis cannot disagree about what the name means.
fn lower_term_to_frame_variables(env: &Env, t: &Term, in_frame: &[String]) -> Term {
    match t {
        Term::Name(n) if env.arity(n.as_str()).is_none() && in_frame.iter().any(|x| x.as_str() == n.as_str()) => {
            Term::Var(*n)
        }
        Term::Name(_) | Term::Var(_) | Term::Lit(_) => t.clone(),
        Term::Succ(a) => Term::Succ(Box::new(lower_term_to_frame_variables(env, a, in_frame))),
        Term::Neg(a) => Term::Neg(Box::new(lower_term_to_frame_variables(env, a, in_frame))),
        Term::Sub(a, b) => Term::Sub(
            Box::new(lower_term_to_frame_variables(env, a, in_frame)),
            Box::new(lower_term_to_frame_variables(env, b, in_frame)),
        ),
        Term::Lam(x, a) => Term::Lam(
            *x,
            Box::new(lower_term_to_frame_variables(env, a, in_frame)),
        ),
        Term::App(f, args) => Term::App(
            Box::new(lower_term_to_frame_variables(env, f, in_frame)),
            args.iter()
                .map(|a| lower_term_to_frame_variables(env, a, in_frame))
                .collect(),
        ),
    }
}

/// Elaborate a term a step wrote, in the frame it wrote it in.
///
/// A step names a term in the surface grammar: `subst prodf(f,S(n)) = mul(...)`
/// written under `forall f n.` writes `f` and `n`, and both are bound by the goal
/// above the step. Without the frame the elaborator builds `f` as a call by a name
/// the environment has never declared, and the step cannot find the hypothesis
/// that states exactly the equation the frame prints. One lowering, applied here
/// and to a step's statement, is what keeps the two readings the same reading.
fn elaborate_in_frame(
    t: &crate::source::Term,
    in_frame: &[String],
) -> Result<Term, String> {
    let scope: Vec<&str> = in_frame.iter().map(|name| name.as_str()).collect();
    crate::elaborate::expr_in_scope(t, &crate::data::Env::new(), &scope)
}

fn lower_to_frame_variables(env: &Env, p: &Prop, in_frame: &[String]) -> Prop {
    let term = |t: &Term| lower_term_to_frame_variables(env, t, in_frame);
    match p {
        Prop::Eq(a, b) => Prop::Eq(term(a), term(b)),
        Prop::All(x, b) => Prop::All(*x, Box::new(lower_to_frame_variables(env, b, in_frame))),
        Prop::AllTy(x, t, b) => Prop::AllTy(
            *x,
            *t,
            Box::new(lower_to_frame_variables(env, b, in_frame)),
        ),
        Prop::Exists(x, b) => {
            Prop::Exists(*x, Box::new(lower_to_frame_variables(env, b, in_frame)))
        }
        Prop::Imp(a, b) => Prop::Imp(
            Box::new(lower_to_frame_variables(env, a, in_frame)),
            Box::new(lower_to_frame_variables(env, b, in_frame)),
        ),
        Prop::And(a, b) => Prop::And(
            Box::new(lower_to_frame_variables(env, a, in_frame)),
            Box::new(lower_to_frame_variables(env, b, in_frame)),
        ),
        Prop::Or(a, b) => Prop::Or(
            Box::new(lower_to_frame_variables(env, a, in_frame)),
            Box::new(lower_to_frame_variables(env, b, in_frame)),
        ),
        Prop::False => Prop::False,
        Prop::Call(n, args) => Prop::Call(
            *n,
            args.iter().map(term).collect(),
        ),
    }
}

fn run_steps<'e>(
    env: &'e Env,
    goal: &Prop,
    steps: &[crate::source::Tactic],
    assumed: &[Prop],
    quoted: &std::collections::BTreeSet<String>,
    on_goal: &mut dyn FnMut(usize, &Prop, &[Prop]),
    on_after: &mut AfterStep<'_>,
) -> Result<Thm, ScriptEnd> {
    let mut stack: Vec<Frame<'e>> = vec![Frame {
        goal: goal.clone(),
        // A top-level script starts with nothing assumed. A `have` hands its nested
        // run the hypotheses the enclosing frame is carrying, which is the cut rule:
        // proving `B` from a context and adding `B` to that context. The statement
        // that goes into the frame is therefore conditional on those hypotheses, and
        // the discharge carries them - the composed theorem assumes them exactly as
        // the steps around it do.
        hyps: assumed.to_vec(),
        builds: Vec::new(),
        closed: None,
        splits: Vec::new(),
    }];
/// Why a step that comes after a closed frame is refused.
///
/// The sentence used to be `step N comes after the goal was closed`, which describes the
/// state and not the cause: the step a reader wrote last is the one that looks wrong, and
/// the step that actually closed the goal is the one before it - `imp_elim` that produced
/// the goal itself, or `assumption`, or `identity`. Naming that step and the word it was
/// written with turns a refusal that reads like a defect in the proof into the line to
/// remove.
/// The word a step is written with, for a refusal that has to name it.
///
/// `source::encode_tactic` writes a whole step and is `#[cfg(test)]` on purpose: nothing
/// in the library calls it, and a refusal is not a reason to make it reachable. What the
/// message needs is the word, and the steps that close a goal are the ones worth naming.
fn step_word(step: &crate::source::Tactic) -> &'static str {
    use crate::source::Tactic as T;
    match step {
        T::Assumption => "assumption",
        T::Identity => "identity",
        T::Rfl => "rfl",
        T::ImpElim(_) => "imp_elim",
        T::Elim(_, _) => "elim",
        T::LeIntro(..) => "le_intro",
        T::LeElim(_) => "le_elim",
        T::FalseElim => "false_elim",
        T::AndIntro => "and_intro",
        T::Trans => "trans",
        T::Exists(_) => "exists",
        T::Mitm(_) => "mitm",
        T::Left => "left",
        T::Right => "right",
        _ => "a step",
    }
}

fn after_the_close(
    number: usize,
    step: &crate::source::Tactic,
    closed_by: &Option<(usize, String)>,
) -> String {
    let this = step_word(step);
    match closed_by {
        Some((by, word)) => format!(
            "step {number} (`{this}`) comes after the goal was closed by step {by} (`{word}`): \
             that step produced the goal itself, so there is nothing left here to close - the \
             branch is not `False`, and the step to remove is the one that closed it"
        ),
        None => format!("step {number} (`{this}`) comes after the goal was closed"),
    }
}

    let mut answer: Option<Thm> = None;
    // The step that closed the frame, and the word it was written with. A step after
    // that one is a defect in the script, and the refusal below used to say only that
    // the goal was closed: a reader hunting the defect in their own proof needs the
    // line that closed it, because the step they wrote last is the one that looks wrong.
    let mut closed_by: Option<(usize, String)> = None;
    for (index, step) in steps.iter().enumerate() {
        let number = index + 1;
        // The current frame comes off the stack and goes back on, so a step works
        // on the frame it is about and a step that splits can leave a second one
        // behind without knowing anything about this one.
        // An empty stack means the script's theorem was already handed out: a step
        // after that is a defect in the script, not a state the walker may assume
        // away, and it used to be a panic.
        let Some(frame) = stack.pop() else {
            return Err(after_the_close(number, step, &closed_by).into());
        };
        let Frame { mut goal, mut hyps, mut builds, mut closed, mut splits } = frame;
        if closed.is_some() {
            return Err(after_the_close(number, step, &closed_by).into());
        }
        on_goal(number, &goal, &hyps);
        use crate::source::Tactic as T;
        match step {
            T::Intros | T::Intro(_) => {
                let mut applied = 0usize;
                loop {
                    // The goal comes out of the frame and goes back when it is not a
                    // binder: `match goal` would move it and `match goal.clone()` copied
                    // the whole proposition on every pass of `intros`.
                    match std::mem::replace(&mut goal, Prop::False) {
                        Prop::All(x, body) => {
                            builds.push(Box::new(move |t| all_intro(env, x.as_str(), &t)));
                            goal = *body;
                        }
                        Prop::Imp(p, q) => {
                            // The premise is the frame's hypothesis AND the builder's
                            // argument, and the builder outlives the frame: one copy at
                            // the boundary, and the closure takes the value.
                            hyps.push((*p).clone());
                            builds.push(Box::new(move |t| imp_intro(env, &p, &t)));
                            goal = *q;
                        }
                        other => {
                            goal = other;
                            break;
                        }
                    }
                    applied += 1;
                    if matches!(step, T::Intro(_)) {
                        break;
                    }
                }
                if applied == 0 {
                    return Err(format!(
                        "step {number} (`intros`): the goal has no binder: {goal:?}"
                    ).into());
                }
            }
            T::Rfl => {
                let (a, b) = match &goal {
                    Prop::Eq(a, b) => (a.clone(), b.clone()),
                    _ => return Err(format!("step {number} (`rfl`): the goal is not an equation").into()),
                };
                if a != b {
                    return Err(format!(
                        "step {number} (`rfl`): the two sides are not the same term"
                    ).into());
                }
                closed = Some(refl(env, &a).map_err(|e| format!("step {number}: {e:?}"))?);
            }
            T::Mitm(domain) => {
                // The goal is an `exists` chain over an equation: the search's binders are
                // the chain's own, and the proof of the instance is `identity`. Nothing is
                // added - `exists_intro` and `identity` are the rules, and the step is the
                // search that decides which witness to hand them.
                let mut names: Vec<crate::sym::Sym> = Vec::new();
                let mut cursor = &goal;
                while let Prop::Exists(name, inner) = cursor {
                    names.push(*name);
                    cursor = inner.as_ref();
                }
                if names.is_empty() {
                    return Err(format!(
                        "step {number} (`mitm`): the goal is not an `exists`, and a witness does not prove it: {goal:?}"
                    ).into());
                }
                let body = cursor.clone();
                let mut quantified = body.clone();
                for name in names.iter().rev() {
                    quantified = Prop::All(*name, Box::new(quantified));
                }
                let space = crate::mitm::Domain::Nat {
                    bound: i128::try_from(*domain).unwrap_or(i128::MAX),
                };
                let search = crate::mitm::solve(&quantified, space)
                    .map_err(|why| format!("step {number} (`mitm`): {}", why.reason()))?;
                let Some(point) = search.solution else {
                    return Err(format!(
                        "step {number} (`mitm`): no witness in the space it searched ({} forward, {} backward points). \
                         That is not a proof that none exists, so the step cannot close",
                        search.stats.forward, search.stats.backward
                    ).into());
                };
                let instance = crate::mitm::instantiate(&quantified, &point);
                let proof = match identity(env, &instance) {
                    Ok(t) => t,
                    Err(e) => {
                        return Err(format!(
                            "step {number} (`mitm`): the witness {point:?} leaves an equation `identity` refuses: {e:?}"
                        ).into())
                    }
                };
                // The chain is built from the inside out and the OUTER binders are the
                // ones substituted first: `exists_intro` at level `i` wants a proof of
                // its body at that witness, and the body still has the outer binders
                // written as `exists`. A proof of the fully instantiated equation is
                // exactly what the innermost `exists` wants, so the values go in from the
                // outside and the theorem comes out in the goal's own order.
                let mut proof = proof;
                for (at, name) in names.iter().enumerate().rev() {
                    let witness = match u128::try_from(point[at].1) {
                        Ok(value) => Term::Lit(value),
                        Err(_) => {
                            return Err(format!(
                                "step {number} (`mitm`): the witness {} for `{name}` is not a natural",
                                point[at].1
                            ).into())
                        }
                    };
                    let mut inner = crate::mitm::instantiate(&body, &point[..at]);
                    for binder in names[at + 1..].iter().rev() {
                        inner = Prop::Exists(*binder, Box::new(inner));
                    }
                    proof = match exists_intro(env, &inner, name.as_str(), &witness, &proof) {
                        Ok(t) => t,
                        Err(e) => {
                            return Err(format!(
                                "step {number} (`mitm`): `exists_intro` at `{name}` refused: {e:?}"
                            ).into())
                        }
                    };
                }
                closed = Some(proof);
            }
            T::Identity => {
                // The goal first, and the frame when the goal alone is not one
                // polynomial: an equation the frame already carries is what makes
                // a rearranged statement true, and refusing it cost a `have` and a
                // `rewrite_in` per rearrangement.
                closed = Some(match identity(env, &goal) {
                    Ok(t) => t,
                    Err(e) => match close_by_frame(env, &hyps, &goal) {
                        Some(t) => t,
                        // The library last, and only after the two cheap answers
                        // refused: a citation runs an entry's whole script, so it
                        // is paid for by the goals that need it and not by every
                        // goal that `identity` closes.
                        None => match cite_from_library(env, &goal, &hyps) {
                            Some(t) => t,
                            None => return Err(format!("step {number}: {e:?}").into()),
                        },
                    },
                });
            }
            T::QuotLiftCompute => {
                let target = env.expand(&goal).map_err(|e| format!("step {number}: {e:?}"))?;
                closed = Some(
                    quot_lift_compute(env, &target)
                        .map_err(|e| format!("step {number}: {e:?}"))?,
                );
            }
            T::QuotSound(rel) => {
                // The layer's first rule, and the step refuses by name when the
                // environment did not switch the layer on.
                let Some(h) = hyps.last() else {
                    return Err(format!(
                        "step {number} (`quot_sound`): there is no hypothesis to sound"
                    ).into());
                };
                let hyp = assume(env, h).map_err(|e| format!("step {number}: {e:?}"))?;
                let target = env.expand(&goal).map_err(|e| format!("step {number}: {e:?}"))?;
                closed = Some(
                    quot_sound(env, rel, &hyp, &target)
                        .map_err(|e| format!("step {number}: {e:?}"))?,
                );
            }
            T::QuotLift(rel) => {
                let Some(h) = hyps.last() else {
                    return Err(format!(
                        "step {number} (`quot_lift`): there is no respect statement in the frame"
                    ).into());
                };
                let hyp = assume(env, h).map_err(|e| format!("step {number}: {e:?}"))?;
                let target = env.expand(&goal).map_err(|e| format!("step {number}: {e:?}"))?;
                closed = Some(
                    quot_lift(env, rel, &hyp, &target)
                        .map_err(|e| format!("step {number}: {e:?}"))?,
                );
            }
            T::SuccCongr => {
                // The successor of the last equation: `a = b` gives `S a = S b`.
                // `identity` cannot take this goal, because it is not a polynomial
                // identity, and no other step puts the successor on both sides.
                let Some(h) = hyps.last() else {
                    return Err(format!(
                        "step {number} (`succ_congr`): there is no hypothesis to take the successor of"
                    ).into());
                };
                let hyp = assume(env, h).map_err(|e| format!("step {number}: {e:?}"))?;
                let thm = succ_congr(env, &hyp).map_err(|e| format!("step {number}: {e:?}"))?;
                let target = env
                    .expand(&goal)
                    .map_err(|e| format!("step {number}: {e:?}"))?;
                if thm.concl() != &target {
                    return Err(format!(
                        "step {number} (`succ_congr`): the goal is not the successor of the last hypothesis: goal {target:?}, successor of {h:?} is {:?}",
                        thm.concl()
                    ).into());
                }
                closed = Some(thm);
            }
            T::Rewrite => {
                let Some(h) = hyps.last() else {
                    return Err(format!(
                        "step {number} (`rewrite`): there is no hypothesis to rewrite with"
                    ).into());
                };
                let (new_goal, build) = rewrite_goal(env, h, &goal, "rewrite", number)?;
                goal = new_goal;
                builds.push(build);
            }
            T::RewriteOn(a, b) | T::RewriteOnSide(_, a, b) => {
                // Which side the step names, if it names one: `rewrite left` and
                // `rewrite right` are the same step with the search restricted, so
                // they share this body and differ only in the argument below.
                let named_side: Option<bool> = match step {
                    T::RewriteOnSide(left, _, _) => Some(*left),
                    _ => {
                        sigha_base::law!(catchall);
                        None
                    }
                };
                // The equation as the script wrote it, lowered the way the goal's
                // terms were, and then the hypothesis that states it. Naming the
                // equation rather than a position is what keeps the step the same
                // when a hypothesis is added in front of it.
                let in_frame = frame_variables(&goal, &hyps);
                let left = elaborate_in_frame(a, &in_frame)
                    .map_err(|e| format!("step {number} (`rewrite`): {e}"))?;
                let right = elaborate_in_frame(b, &in_frame)
                    .map_err(|e| format!("step {number} (`rewrite`): {e}"))?;
                let want = Prop::Eq(left, right);
                let shown = match &want {
                    Prop::Eq(a, b) => format!(
                        "{} = {}",
                        crate::show::show_term(a),
                        crate::show::show_term(b)
                    ),
                    _ => String::new(),
                };
                let Some(stated) = find_equation(env, &hyps, &want) else {
                    let frame: Vec<String> = hyps
                        .iter()
                        .filter_map(|h| match h {
                            Prop::Eq(a, b) => Some(format!(
                                "{} = {}",
                                crate::show::show_term(a),
                                crate::show::show_term(b)
                            )),
                            _ => {
                                sigha_base::law!(catchall);
                                None
                            }
                        })
                        .collect();
                    return Err(format!(
                        "step {number} (`rewrite {}`): no hypothesis states that equation; the \
                         equations in the frame are: {}",
                        shown,
                        if frame.is_empty() {
                            std::borrow::Cow::Borrowed("none")
                        } else {
                            std::borrow::Cow::Owned(frame.join("; "))
                        }
                    ).into());
                };
                // The equation the frame states, which is the written one when the
                // spelling matches and the rearranged one when it does not: the goal
                // carries the frame's form, so that is the side the search can find.
                let (left, right) = match stated {
                    Prop::Eq(l, r) => (l, r),
                    _ => match want {
                        Prop::Eq(l, r) => (l, r),
                        _ => unreachable!("`want` is the equation that was looked for"),
                    },
                };
                let (new_goal, build) =
                    sub_polynomial_rewrite(env, &left, &right, &goal, number, named_side)?;
                goal = new_goal;
                builds.push(build);
            }
            T::Subst | T::SubstOn(_, _) => {
                // The equation, and then every occurrence of its left side replaced
                // by its right side in one step. `subst <a> = <b>` names the equation
                // the way `rewrite <a> = <b>` does; a bare `subst` reads the last
                // hypothesis, and neither ever tries the reverse orientation.
                let (from, to, flip) = match step {
                    T::SubstOn(a, b) => {
                        let in_frame = frame_variables(&goal, &hyps);
                        let left = elaborate_in_frame(a, &in_frame)
                            .map_err(|e| format!("step {number} (`subst`): {e}"))?;
                        let right = elaborate_in_frame(b, &in_frame)
                            .map_err(|e| format!("step {number} (`subst`): {e}"))?;
                        // The equation as the frame states it, either way round: a
                        // predicate over the frame's own propositions answers both
                        // questions without building the equation twice.
                        let flip = if hyps
                            .iter()
                            .any(|h| matches!(h, Prop::Eq(a, b) if a == &left && b == &right))
                        {
                            false
                        } else if hyps
                            .iter()
                            .any(|h| matches!(h, Prop::Eq(a, b) if a == &right && b == &left))
                        {
                            true
                        } else {
                            let frame: Vec<String> = hyps
                                .iter()
                                .filter_map(|h| match h {
                                    Prop::Eq(a, b) => Some(format!(
                                        "{} = {}",
                                        crate::show::show_term(a),
                                        crate::show::show_term(b)
                                    )),
                                    _ => {
                                        sigha_base::law!(catchall);
                                        None
                                    }
                                })
                                .collect();
                            return Err(format!(
                                "step {number} (`subst {} = {}`): no hypothesis states that \
                                 equation; the equations in the frame are: {}",
                                crate::show::show_term(&left),
                                crate::show::show_term(&right),
                                if frame.is_empty() {
                                    std::borrow::Cow::Borrowed("none")
                                } else {
                                    std::borrow::Cow::Owned(frame.join("; "))
                                }
                            ).into());
                        };
                        (left, right, flip)
                    }
                    _ => {
                        let Some(h) = hyps.last().cloned() else {
                            return Err(format!(
                                "step {number} (`subst`): there is no hypothesis to substitute \
                                 with"
                            ).into());
                        };
                        let Prop::Eq(a, b) = h else {
                            return Err(format!(
                                "step {number} (`subst`): the last hypothesis is not an equation"
                            ).into());
                        };
                        (a, b, false)
                    }
                };
                let (new_goal, build) = subst_goal(env, &from, &to, &goal, number, flip)?;
                goal = new_goal;
                builds.push(build);
            }
            T::SubstIn(a, b) => {
                // The same equation, spent on the frame as well as on the goal: every
                // hypothesis that carries the left side is rewritten, and the goal goes
                // through `subst_goal`, which already replaces every occurrence in one
                // step. The orientation is the frame's: an equation written the other
                // way round in the hypothesis is used backwards, which is a fact about
                // how the hypothesis was stated and not a search.
                let in_frame = frame_variables(&goal, &hyps);
                let left = elaborate_in_frame(a, &in_frame)
                    .map_err(|e| format!("step {number} (`subst_in`): {e}"))?;
                let right = elaborate_in_frame(b, &in_frame)
                    .map_err(|e| format!("step {number} (`subst_in`): {e}"))?;
                let (from, to, flip) = if hyps.contains(&Prop::Eq(left.clone(), right.clone())) {
                    (left, right, false)
                } else if hyps.contains(&Prop::Eq(right.clone(), left.clone())) {
                    (right, left, true)
                } else {
                    return Err(format!(
                        "step {number} (`subst_in {} = {}`): no hypothesis states that \
                         equation; the frame states {} equation(s)",
                        crate::show::show_term(&left),
                        crate::show::show_term(&right),
                        hyps.iter()
                            .filter(|h| matches!(h, Prop::Eq(..)))
                            .count()
                    ).into());
                };
                let before = hyps.len();
                subst_in_frame(env, &from, &to, &mut hyps, &mut builds, number)?;
                // The goal is rewritten only when it carries the left side: a leaf
                // whose goal is `False` has nothing in it for the equation to reach,
                // and `subst_goal` refuses an equation that does not occur rather
                // than passing it through.
                let goal_moves = rewrite_prop(&goal, &from, &to) != goal;
                if goal_moves {
                    let (new_goal, build) = subst_goal(env, &from, &to, &goal, number, flip)?;
                    goal = new_goal;
                    builds.push(build);
                }
                if hyps.len() == before && !goal_moves {
                    return Err(format!(
                        "step {number} (`subst_in {} = {}`): the equation occurs in no hypothesis \
                         and not in the goal",
                        crate::show::show_term(&from),
                        crate::show::show_term(&to)
                    ).into());
                }
            }
            T::Trans => {
                // Two hypotheses joined at a middle term: `c = d` from `2 ^ b = c`
                // and `2 ^ b = d`, which is `c = 2 ^ b` reversed and then
                // transitivity. The middle term is one the goal does not mention,
                // which is why a rewrite cannot do this and a chain can.
                let (a, b) = match &goal {
                    Prop::Eq(a, b) => (a.clone(), b.clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`trans`): the goal is not an equation: {goal:?}"
                        ).into())
                    }
                };
                let mut equations: Vec<(Term, Term, &Prop)> = Vec::new();
                for h in hyps.iter() {
                    if let Prop::Eq(l, r) = h {
                        equations.push((l.clone(), r.clone(), h));
                    }
                }
                let mut closed_by = None;
                'outer: for (first, h1) in equations.iter().map(|(l, r, h)| ((l, r), h)) {
                    for (second, h2) in equations.iter().map(|(l, r, h)| ((l, r), h)) {
                        // Four joins: each hypothesis may be spent forwards or
                        // backwards, and the chain has to start at the goal's left
                        // side and end at its right.
                        let left = [
                            (first.0, first.1, false),
                            (first.1, first.0, true),
                        ];
                        let right = [
                            (second.0, second.1, false),
                            (second.1, second.0, true),
                        ];
                        for (l1, r1, back1) in left {
                            for (l2, r2, back2) in right {
                                if l1 != &a || r1 != l2 || r2 != &b {
                                    continue;
                                }
                                let start = assume(env, h1).map_err(|e| {
                                    format!("step {number} (`trans`): {e:?}")
                                })?;
                                let start = if back1 {
                                    sym(env, &start).map_err(|e| {
                                        format!("step {number} (`trans`): {e:?}")
                                    })?
                                } else {
                                    start
                                };
                                let end = assume(env, h2).map_err(|e| {
                                    format!("step {number} (`trans`): {e:?}")
                                })?;
                                let end = if back2 {
                                    sym(env, &end).map_err(|e| {
                                        format!("step {number} (`trans`): {e:?}")
                                    })?
                                } else {
                                    end
                                };
                                closed_by = Some(trans(env, &start, &end).map_err(|e| {
                                    format!("step {number} (`trans`): {e:?}")
                                })?);
                                break 'outer;
                            }
                        }
                    }
                }
                let Some(theorem) = closed_by else {
                    return Err(format!(
                        "step {number} (`trans`): no two hypotheses chain from the goal's left side to its right: {goal:?}"
                    ).into());
                };
                closed = Some(theorem);
            }
            T::DivMod(a, k) => {
                // The rule, at the two terms the step wrote. It computes the quotient,
                // the remainder and the gap, and the step closes a goal that is the
                // statement it returns: any other goal is refused with both statements
                // named, so a wrong witness is reported as a wrong witness and a step
                // that cannot close does not pass in silence.
                //
                // A goal that is not a `DivMod` at all is a different mistake and gets a
                // different sentence: there is no witness to be wrong about, and the two
                // statements the refusal below prints would be one statement and one
                // unrelated goal.
                //
                // The goal arrives already expanded, so what is left to read is the shape
                // the expansion has: `DivMod(a, k, q, r, w)` is two equations, and a goal
                // that is not a pair of equations is not one, whatever it was written as.
                match &goal {
                    Prop::And(left, right)
                        if matches!(**left, Prop::Eq(..)) && matches!(**right, Prop::Eq(..)) => {}
                    _ => {
                        return Err(format!(
                            "step {number} (`divmod`): the goal is not a DivMod, and this step \
                             concludes one"
                        ).into())
                    }
                }
                let a = elaborate_in_frame(a, &frame_variables(&goal, &hyps))
                    .map_err(|e| format!("step {number} (`divmod`): {e}"))?;
                let k = elaborate_in_frame(k, &frame_variables(&goal, &hyps))
                    .map_err(|e| format!("step {number} (`divmod`): {e}"))?;
                let made = divmod(env, &a, &k).map_err(|e| format!("step {number} (`divmod`): {e:?}"))?;
                let target = env
                    .expand(&goal)
                    .map_err(|e| format!("step {number} (`divmod`): {e:?}"))?;
                if made.concl() != &target {
                    return Err(format!(
                        "step {number} (`divmod`): the goal's witnesses are not the ones this \
                         division gives. The rule states `{}` and the goal is `{}`",
                        crate::artifact::show_prop(made.concl()),
                        crate::artifact::show_prop(&target)
                    ).into());
                }
                closed = Some(made);
            }
            T::NoConfusion(statement) => {
                // The equation the step reads, if the script named one. Without a
                // statement every equation is tried newest first, which is what the
                // step always did; with one, only that equation is read, so a branch
                // that left a hypothesis in front of it can still reach the clash it
                // is about.
                let only = Handle::read(env, statement.as_ref(), "no_confusion", number, &frame_variables(&goal, &hyps))?;
                // The step that makes a `False`. Every hypothesis that is an
                // equation is tried, newest first, and the two sides are reduced
                // before the constructor heads are read: `2 ^ 0 = 2` becomes
                // `1 = 2`, which the rule can read, while the equation as written
                // is a defined function against a numeral, which it refuses.
                let mut made: Option<Thm> = None;
                for h in hyps.iter().rev() {
                    if let Some(only) = &only {
                        // This step has always read the expanded spelling and not the
                        // written one, and that stays: a frame holds statements with
                        // the definitions spent, and comparing the written spelling
                        // too would widen which equations it reads. That would be a
                        // change to what the step does, not to how it names one.
                        if h != &only.expanded {
                            continue;
                        }
                    }
                    let Prop::Eq(a, b) = h else { continue };
                    let Ok(assumed) = assume(env, h) else { continue };
                    // The rule concludes `False` when the two heads are different
                    // constructors and the componentwise equalities when they are
                    // the same one, so only a `False` is a step that closes this
                    // goal: `S(S(i)) = 2` gives `S(i) = 1`, which is a hypothesis
                    // this step has no right to turn into a falsehood.
                    if let Some(no) = false_by_peeling(env, &assumed) {
                        made = Some(no);
                        break;
                    }
                    let (Ok((na, _)), Ok((nb, _))) = (env.normal(a), env.normal(b)) else {
                        continue;
                    };
                    let (Ok(left), Ok(right)) = (
                        identity(env, &Prop::Eq(a.clone(), na)),
                        identity(env, &Prop::Eq(b.clone(), nb)),
                    ) else {
                        continue;
                    };
                    let Ok(one) = subst_eq(env, &left, &assumed, Side::Left, false) else {
                        continue;
                    };
                    let Ok(two) = subst_eq(env, &right, &one, Side::Right, false) else {
                        continue;
                    };
                    if let Some(no) = false_by_peeling(env, &two) {
                        made = Some(no);
                        break;
                    }
                }
                // The other half of the same rule: when the two sides are the SAME
                // constructor the rule concludes the argument equations, so
                // `S(a) = S(b)` gives `a = b`. That half was in the kernel and not in
                // the vocabulary for a day - the rule could do it and no step could
                // ask for it - which is the third time this surface had the logic and
                // not the word. If the derived equation is the goal the step closes
                // it; if it is not, the equation joins the frame under no name, which
                // is the same naming gap `obtain` has, and the goal still has to be
                // closed by something.
                let mut injected = false;
                let mut derived_but_unusable: Option<Prop> = None;
                if made.is_none() {
                    for h in hyps.iter().rev() {
                        if let Some(only) = &only {
                            if h != &only.expanded {
                                continue;
                            }
                        }
                        let Prop::Eq(a, b) = h else { continue };
                        let Ok(assumed) = assume(env, h) else { continue };
                        let (Ok((na, _)), Ok((nb, _))) = (env.normal(a), env.normal(b)) else {
                            continue;
                        };
                        let (Ok(left), Ok(right)) = (
                            identity(env, &Prop::Eq(a.clone(), na)),
                            identity(env, &Prop::Eq(b.clone(), nb)),
                        ) else {
                            continue;
                        };
                        let Ok(one) = subst_eq(env, &left, &assumed, Side::Left, false) else {
                            continue;
                        };
                        let Ok(two) = subst_eq(env, &right, &one, Side::Right, false) else {
                            continue;
                        };
                        let Ok(derived) = nat_no_confusion(env, &two) else {
                            continue;
                        };
                        if derived.concl() == &Prop::False {
                            continue;
                        }
                        let concl = derived.concl().clone();
                        if concl == goal {
                            injected = true;
                            closed = Some(derived);
                            break;
                        }
                        // The equation the rule derives is not the goal, and this
                        // surface has no way to name it: hypotheses carry no names, so
                        // a derived equation cannot be put in the frame for a later
                        // step to spend. The step refuses below and says what it
                        // derived, which is the honest report of the gap rather than a
                        // step that acts and is never seen.
                        derived_but_unusable = Some(concl);
                        continue;
                    }
                }
                if injected {
                    // The injectivity branch above either closed the goal or put the
                    // derived equation in the frame; either way this step is done.
                } else if let Some(no) = made {
                    closed = Some(match &goal {
                        Prop::False => no,
                        _ => false_elim(env, &no, &goal)
                            .map_err(|e| format!("step {number} (`no_confusion`): {e:?}"))?,
                    });
                } else {
                    let extra = match &derived_but_unusable {
                        Some(d) => format!(
                            " (the same-constructor reading gives `{d:?}`, which is not the goal \
                             and cannot be named in this surface)"
                        ),
                        None => String::new(),
                    };
                    // A statement written on the step says which equation to read, so
                    // a refusal that does not name it would be reporting on the wrong
                    // question: the equation may not be in the frame at all.
                    let named = match &only {
                        Some(only) => format!(
                            " (the step named `{}`, and {})",
                            crate::show::show(&only.expanded),
                            if hyps.iter().any(|h| h == &only.expanded) {
                                "it is in the frame and is not a clash"
                            } else {
                                "no hypothesis is that equation"
                            }
                        ),
                        None => String::new(),
                    };
                    return Err(format!(
                        "step {number} (`no_confusion`): no hypothesis is an equation between \
                         two different constructors: {goal:?}{extra}{named}"
                    ).into());
                }
            }
            T::Peel(statement) => {
                // The other half of `no_confusion`, with the derived equation kept.
                // The step above computes the same equation and then refuses, because
                // a hypothesis cannot be named in this surface; this word is the name.
                let only = Handle::read(
                    env,
                    statement.as_ref(),
                    "peel",
                    number,
                    &frame_variables(&goal, &hyps),
                )?;
                let mut chosen: Option<Prop> = None;
                for h in hyps.iter().rev() {
                    if let Some(only) = &only {
                        if h != &only.expanded {
                            continue;
                        }
                    }
                    if matches!(h, Prop::Eq(..)) {
                        chosen = Some(h.clone());
                        break;
                    }
                }
                let Some(h) = chosen else {
                    return Err(format!(
                        "step {number} (`peel`): there is no equation to peel: the frame holds \
                         {hyps:?}"
                    ).into());
                };
                let assumed = assume(env, &h)
                    .map_err(|e| format!("step {number} (`peel`): {e:?}"))?;
                let mut current = nat_no_confusion(env, &assumed).map_err(|e| {
                    format!(
                        "step {number} (`peel`): the two sides are not both constructor terms, \
                         so this is not an injection: {e:?}"
                    )
                })?;
                loop {
                    if current.concl() == &Prop::False {
                        return Err(format!(
                            "step {number} (`peel`): the equation is a contradiction and not an \
                             injection - the rule reads it as `False`, so `no_confusion` is the \
                             word for it"
                        ).into());
                    }
                    if !matches!(current.concl(), Prop::Eq(..)) {
                        return Err(format!(
                            "step {number} (`peel`): the rule concluded something that is neither \
                             an equation nor `False`"
                        ).into());
                    }
                    match nat_no_confusion(env, &current) {
                        Ok(next) => current = next,
                        // A side the rule will not read as a constructor: this is as
                        // deep as the equation goes, and it is what the frame gets.
                        Err(_) => break,
                    }
                }
                let derived = current.concl().clone();
                hyps.push(derived.clone());
                builds.push(Box::new(move |t| {
                    let arrow = imp_intro(env, &derived, &t)?;
                    imp_elim(env, &arrow, &current)
                }));
            }
            T::Exists(witness) => {
                let (x, body) = match &goal {
                    Prop::Exists(x, body) => (*x, (**body).clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`exists`): the goal is not an existential: {goal:?}"
                        ).into())
                    }
                };
                // Expanded here for the reason `exists_intro` expands: the rule
                // compares the premise against the body at the witness after the
                // definitions are spent, so the goal the rest of the script works
                // on is the expanded one and the two cannot disagree.
                let body = env
                    .expand(&body)
                    .map_err(|e| format!("step {number} (`exists`): {e:?}"))?;
                // The witness is written in the surface grammar, so it is
                // lowered the way the goal's terms are: the step carries a term
                // of this kernel, not the text it was read from.
                let witness = elaborate_in_frame(witness, &frame_variables(&goal, &hyps))
                    .map_err(|e| format!("step {number} (`exists`): {e}"))?;
                let at = subst_var(&body, x.as_str(), &witness)
                    .map_err(|e| format!("step {number} (`exists`): {e:?}"))?;
                goal = at;
                builds.push(Box::new(move |t| exists_intro(env, &body, x.as_str(), &witness, &t)));
            }
            T::Cite(name) => {
                let Some(text) = crate::library::script(name) else {
                    return Err(format!(
                        "step {number} (`exact_law {name}`): the library has no entry `{name}`"
                    ).into());
                };
                let cited = run_script(env, &text)
                    .map_err(|e| format!("step {number} (`exact_law {name}`): {e}"))?;
                closed = Some(
                    cite(env, &cited, &goal, &hyps, name)
                        .map_err(|e| format!("step {number} (`exact_law {name}`): {e}"))?,
                );
            }
            T::CiteInto(name) => {
                // The entry is a law: it is run through this same interpreter, which
                // refuses a script that leaves a hypothesis open, so what goes into
                // the frame is a statement the kernel proved and nothing assumed.
                let Some(text) = crate::library::script(name) else {
                    return Err(format!(
                        "step {number} (`cite {name}`): the library has no entry `{name}`"
                    ).into());
                };
                let cited = run_script(env, &text)
                    .map_err(|e| format!("step {number} (`cite {name}`): {e}"))?;
                if !cited.hyps().is_empty() {
                    return Err(format!(
                        "step {number} (`cite {name}`): the entry is proved from {} \
                         hypothesis(es), so it is not a law that can go into the frame",
                        cited.hyps().len()
                    ).into());
                }
                let statement = cited.concl().clone();
                // One rule and no binder, the count `exact_law` costs: the entry keeps
                // its own number where it lives, and the steps after this one see the
                // statement as a hypothesis the frame holds.
                let supplied = conclude_citation(env, "cite", statement.clone(), Vec::new())
                    .map_err(|e| format!("step {number} (`cite {name}`): {e:?}"))?;
                hyps.push(statement.clone());
                builds.push(Box::new(move |t| {
                    // The steps below may assume the statement and the frame supplies
                    // it from the citation: discharge it, then spend the citation on
                    // it, which is the same composition `all_elim` uses.
                    let arrow = imp_intro(env, &statement, &t)?;
                    imp_elim(env, &arrow, &supplied)
                }));
            }
            T::AndLeft(statement) | T::AndRight(statement) => {
                // The newest hypothesis that is a conjunction, opened by the rule the
                // kernel already has. The conjunct goes into the frame beside the
                // conjunction: a step reads the frame, it does not replace what the
                // steps before it built.
                let want_left = matches!(step, T::AndLeft(_));
                let word = if want_left { "and_left" } else { "and_right" };
                // A statement written on the step says WHICH conjunction, and the
                // hypothesis it names is the newest one that is that statement: the
                // frame is positional and has no names, so a statement is the handle
                // this surface uses. Definitions are spent on the written statement
                // first, because a hypothesis in the frame is expanded and the
                // statement written here may name a definition.
                let wanted = Handle::read(env, statement.as_ref(), word, number, &frame_variables(&goal, &hyps))?;
                let mut found: Option<(Prop, Thm)> = None;
                for h in hyps.iter().rev() {
                    if let Prop::And(a, b) = h {
                        if let Some(wanted) = &wanted {
                            // The frame holds the statement with its definitions
                            // spent, so the expanded form is the one that matches;
                            // the written form is accepted too, so a statement that
                            // names nothing cannot refuse for the wrong reason.
                            if !wanted.is(h) {
                                continue;
                            }
                        }
                        let assumed = assume(env, h)
                            .map_err(|e| format!("step {number} (`{word}`): {e:?}"))?;
                        let made = if want_left {
                            and_elim_left(env, &assumed)
                        } else {
                            and_elim_right(env, &assumed)
                        }
                        .map_err(|e| format!("step {number} (`{word}`): {e:?}"))?;
                        let conjunct = if want_left { (**a).clone() } else { (**b).clone() };
                        found = Some((conjunct, made));
                        break;
                    }
                }
                let Some((conjunct, supplied)) = found else {
                    if let Some(wanted) = &wanted {
                        let conjunctions: Vec<String> = hyps
                            .iter()
                            .filter(|h| matches!(h, Prop::And(_, _)))
                            .map(crate::show::show)
                            .collect();
                        return Err(if conjunctions.is_empty() {
                            format!(
                                "step {number} (`{word}`): the frame has no conjunction, and \
                                 none is {}",
                                crate::show::show(&wanted.expanded)
                            )
                        } else {
                            format!(
                                "step {number} (`{word}`): no hypothesis is the conjunction {}; \
                                 the frame's conjunctions are {}",
                                crate::show::show(&wanted.expanded),
                                conjunctions.join(", ")
                            )
                        }.into());
                    }
                    let shown = hyps
                        .last()
                        .map(crate::show::show)
                        .unwrap_or_else(|| "none".to_string());
                    return Err(format!(
                        "step {number} (`{word}`): no hypothesis is a conjunction; the frame's \
                         newest is {shown}"
                    ).into());
                };
                hyps.push(conjunct.clone());
                builds.push(Box::new(move |t| {
                    let arrow = imp_intro(env, &conjunct, &t)?;
                    imp_elim(env, &arrow, &supplied)
                }));
            }
            T::RewriteIn(a, b) => {
                // `subst_eq` applied to a hypothesis: the equation is assumed, the
                // hypothesis that carries one of its sides as an exact subterm is
                // assumed, and the rewritten hypothesis goes into the frame beside
                // the original - the frame is what the steps before this one built,
                // and this step reads it rather than replacing it.
                let in_frame = frame_variables(&goal, &hyps);
                let left = elaborate_in_frame(a, &in_frame)
                    .map_err(|e| format!("step {number} (`rewrite_in`): {e}"))?;
                let right = elaborate_in_frame(b, &in_frame)
                    .map_err(|e| format!("step {number} (`rewrite_in`): {e}"))?;
                let Some(eq_h) = hyps
                    .iter()
                    .rev()
                    .find(|h| matches!(h, Prop::Eq(a, b) if a == &left && b == &right))
                    .cloned()
                else {
                    return Err(format!(
                        "step {number} (`rewrite_in`): no hypothesis states `{} = {}`",
                        crate::show::show_term(&left),
                        crate::show::show_term(&right)
                    ).into());
                };
                let eq_thm = assume(env, &eq_h)
                    .map_err(|e| format!("step {number} (`rewrite_in`): {e:?}"))?;
                let mut made: Option<Thm> = None;
                'search: for h in hyps.iter().rev() {
                    let Prop::Eq(l, r) = h else { continue };
                    if h == &eq_h {
                        continue;
                    }
                    for (side, term) in [(Side::Left, l), (Side::Right, r)] {
                        let Some(path) = term_path(term, &left) else { continue };
                        let assumed = assume(env, h)
                            .map_err(|e| format!("step {number} (`rewrite_in`): {e:?}"))?;
                        let rewritten = subst_eq_at(env, &eq_thm, &assumed, side, &path)
                            .map_err(|e| format!("step {number} (`rewrite_in`): {e:?}"))?;
                        made = Some(rewritten);
                        break 'search;
                    }
                }
                let Some(supplied) = made else {
                    return Err(format!(
                        "step {number} (`rewrite_in`): no hypothesis carries `{}` as a subterm, so \
                         there is nothing for the equation to rewrite",
                        crate::show::show_term(&left)
                    ).into());
                };
                let new_h = supplied.concl().clone();
                hyps.push(new_h.clone());
                builds.push(Box::new(move |t| {
                    let arrow = imp_intro(env, &new_h, &t)?;
                    imp_elim(env, &arrow, &supplied)
                }));
            }
            T::Norm => {
                // Every equation used here is a definitional one and `identity`
                // proves it; the step only chooses where to apply it. No rule is
                // added, so the trusted count does not move, and a rewrite that
                // would need a hypothesis is not attempted.
                // The length is taken once, before the loop: the body pushes a
                // reduced copy per equation it changes, and a loop that ran to
                // `hyps.len()` would then normalise those copies too and build a
                // `subst_eq` against a side an earlier pass had already replaced.
                let stop = hyps.len();
                let mut i = 0;
                while i < stop {
                    let h = hyps[i].clone();
                    if let Prop::Eq(l, r) = &h {
                        let (l2, _) = env
                            .normal(l)
                            .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                        let (r2, _) = env
                            .normal(r)
                            .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                        if &l2 != l || &r2 != r {
                            let new_h = Prop::Eq(l2.clone(), r2.clone());
                            if !hyps.contains(&new_h) {
                                let mut derived = assume(env, &h)
                                    .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                                if &l2 != l {
                                    let eq = identity(env, &Prop::Eq(l.clone(), l2))
                                        .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                                    derived = subst_eq(env, &eq, &derived, Side::Left, false)
                                        .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                                }
                                if &r2 != r {
                                    let eq = identity(env, &Prop::Eq(r.clone(), r2))
                                        .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                                    derived = subst_eq(env, &eq, &derived, Side::Right, false)
                                        .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                                }
                                hyps.push(new_h.clone());
                                builds.push(Box::new(move |t| {
                                    let arrow = imp_intro(env, &new_h, &t)?;
                                    imp_elim(env, &arrow, &derived)
                                }));
                            }
                        }
                    }
                    i += 1;
                }
                if let Prop::Eq(l, r) = goal.clone() {
                    let (l2, _) = env
                        .normal(&l)
                        .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                    let (r2, _) = env
                        .normal(&r)
                        .map_err(|e| format!("step {number} (`norm`): {e:?}"))?;
                    if l2 != l || r2 != r {
                        let new_goal = Prop::Eq(l2.clone(), r2.clone());
                        builds.push(Box::new(move |t| {
                            let mut t = t;
                            if r2 != r {
                                let eq = identity(env, &Prop::Eq(r.clone(), r2.clone()))?;
                                t = subst_eq(env, &eq, &t, Side::Right, true)?;
                            }
                            if l2 != l {
                                let eq = identity(env, &Prop::Eq(l.clone(), l2.clone()))?;
                                t = subst_eq(env, &eq, &t, Side::Left, true)?;
                            }
                            Ok(t)
                        }));
                        goal = new_goal;
                    }
                }
            }
            T::Symmetry(statement) => {
                // Each equation hypothesis gets its reverse beside it. `sym` is the
                // kernel's own rule for this and it is already counted, so the step
                // adds no rule: it chooses which equations to reverse and nothing
                // else. The discharge below spends the reversed statement on the
                // hypothesis it came from, so the frame after the step carries both
                // directions and `rewrite` can fire whichever way the goal needs.
                //
                // Written with a statement, the step reverses that one equation and
                // nothing else: reversing every equation is a frame the steps below
                // read past, and a branch that assumed several equations has no other
                // way to say which one the proof is about. Same handle `carry`,
                // `no_confusion` and `imp_elim` take.
                let only = Handle::read(env, statement.as_ref(), "symmetry", number, &frame_variables(&goal, &hyps))?;
                let mut i = 0;
                while i < hyps.len() {
                    let h = hyps[i].clone();
                    if let Some(only) = &only {
                        // The equation the proof is about may be in the frame the other
                        // way round - a `have` that states the goal's direction is
                        // proved from the hypothesis' direction - and both are the same
                        // step, so both are matched.
                        let asked = only.is(&h);
                        let flipped = match (&h, &only.expanded) {
                            (Prop::Eq(l, r), Prop::Eq(x, y)) => r == x && l == y,
                            _ => false,
                        };
                        if !asked && !flipped {
                            i += 1;
                            continue;
                        }
                    }
                    if let Prop::Eq(l, r) = &h {
                        let rev = Prop::Eq(r.clone(), l.clone());
                        if !hyps.contains(&rev) {
                            let assumed = assume(env, &h)
                                .map_err(|e| format!("step {number} (`symmetry`): {e:?}"))?;
                            let derived = sym(env, &assumed)
                                .map_err(|e| format!("step {number} (`symmetry`): {e:?}"))?;
                            hyps.push(rev.clone());
                            builds.push(Box::new(move |t| {
                                let arrow = imp_intro(env, &rev, &t)?;
                                imp_elim(env, &arrow, &derived)
                            }));
                        }
                    }
                    i += 1;
                }
                // A named step that reversed nothing has two failures worth telling
                // apart: the statement is not in the frame, or it is and it is not an
                // equation. A statement whose reverse is already there is neither - the
                // frame carries both directions and the step has nothing to add.
                if let (Some(written), Some(only)) = (&statement, &only) {
                    let found = hyps.iter().find(|h| only.is(h)).cloned();
                    if found.is_none() {
                        let shown: Vec<String> = hyps.iter().map(crate::show::show).collect();
                        return Err(format!(
                            "step {number} (`symmetry` ({})): no hypothesis is {}; the frame holds \
                             {}",
                            crate::show::show(written),
                            crate::show::show(written),
                            if shown.is_empty() {
                                "nothing".to_string()
                            } else {
                                shown.join(", ")
                            }
                        ).into());
                    }
                    if !matches!(found, Some(Prop::Eq(..))) {
                        return Err(format!(
                            "step {number} (`symmetry` ({})): that hypothesis is in the frame and \
                             is not an equation, so it has no reverse",
                            crate::show::show(written)
                        ).into());
                    }
                }
            }
            T::LtDec(a, b) => {
                // The rule decides the order and the step puts its conclusion in the
                // frame, exactly the way `cite` puts a library entry there: the
                // statement is a hypothesis for the steps below, and the discharge
                // below spends the rule on it. One rule and no binder.
                let in_frame = frame_variables(&goal, &hyps);
                let a = elaborate_in_frame(a, &in_frame)
                    .map_err(|e| format!("step {number} (`lt_dec`): {e}"))?;
                let b = elaborate_in_frame(b, &in_frame)
                    .map_err(|e| format!("step {number} (`lt_dec`): {e}"))?;
                let supplied = nat_lt_dec(env, &a, &b)
                    .map_err(|e| format!("step {number} (`lt_dec`): {e:?}"))?;
                let statement = supplied.concl().clone();
                hyps.push(statement.clone());
                builds.push(Box::new(move |t| {
                    let arrow = imp_intro(env, &statement, &t)?;
                    imp_elim(env, &arrow, &supplied)
                }));
            }
            T::Have { name, statement, steps } => {
                // THE STATEMENT OF A `have` IS READ WITHOUT THE BINDERS IN SCOPE, and the
                // reader cannot know them: it parses the line before any step has run.
                // So `f(j)` in a `have` comes back as a call by the name `f` while the
                // frame - which `intros` built from the goal - holds `Var("f")`, and the
                // nested script then refuses a hypothesis that is in plain sight.
                // Measured: `have h : (f(n) = f(n))` under `forall f n` refuses with
                // `no hypothesis states the goal: Eq(App(Name("f"), ...))`, and the same
                // shape at a declared name closes in seven steps.
                //
                // The repair is here and not in the comparison: a name that is not
                // declared and that the frame already carries AS A VARIABLE is that
                // variable, so the statement is read that way. A name nothing bound is
                // left alone and still refused, which is what keeps the scope from
                // leaking. `alpha_eq` is untouched: kernel equality must not be widened.
                let in_frame = frame_variables(&goal, &hyps);
                let statement = &lower_to_frame_variables(env, statement, &in_frame);
                // The nested script runs against the statement as its goal, in a
                // frame seeded with the hypotheses this script is carrying: the cut
                // rule, and the only version that can use what was cited earlier in
                // the same script. What goes into the frame is therefore conditional
                // on those hypotheses, and the discharge below carries them, so the
                // theorem the enclosing script builds assumes them exactly as the
                // steps around the `have` do. `run_steps` is where that is enforced:
                // it refuses anything assumed that it was not handed.
                let proved = run_steps(env, statement, steps, &hyps, quoted, &mut |_, _, _| {}, &mut |_, _, _, _| {})
                    .map_err(|e| format!("step {number} (`have {name}`): {e}"))?;
                // The conclusion the nested script actually reached, which is the
                // statement after the definitions are spent; the frame carries what
                // was proved, so the two cannot disagree.
                let statement = proved.concl().clone();
                // The nested proof's steps are this script's steps: they were
                // written here and the census charges them here, which is the one
                // way `have` differs from `cite` - an entry keeps its number where
                // it lives and a nested script has no other home.
                hyps.push(statement.clone());
                builds.push(Box::new(move |t| {
                    // The steps below may assume the statement and the frame supplies
                    // it from the nested proof: discharge it, then spend the proof on
                    // it, the composition `cite` uses.
                    let arrow = imp_intro(env, &statement, &t)?;
                    imp_elim(env, &arrow, &proved)
                }));
            }
            T::ObtainFirst(fresh) => {
                if hyps.is_empty() {
                    return Err(format!(
                        "step {number} (`obtain`): there is no hypothesis to open"
                    ).into());
                }
                let h = hyps.remove(0);
                let (x, body) = match &h {
                    Prop::Exists(x, body) => (*x, (**body).clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`obtain {fresh} first`): the first hypothesis is not an existential: {h:?}"
                        ).into())
                    }
                };
                let assumed = subst_var(&body, x.as_str(), &Term::Var(intern(fresh)))
                    .map_err(|e| format!("step {number} (`obtain`): {e:?}"))?;
                let fresh = fresh.clone();
                hyps.push(assumed);
                builds.push(Box::new(move |t| {
                    exists_elim(env, &assume(env, &h)?, &fresh, &t)
                }));
            }
            T::Obtain(fresh) => {
                let Some(h) = hyps.pop() else {
                    return Err(format!(
                        "step {number} (`obtain`): there is no hypothesis to open"
                    ).into());
                };
                let (x, body) = match &h {
                    Prop::Exists(x, body) => (*x, (**body).clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`obtain`): the last hypothesis is not an existential: {h:?}"
                        ).into())
                    }
                };
                // Not expanded, for the reason `exists_elim` reads the body off
                // the existential theorem: the hypothesis the branch assumes has
                // to be the same term the rule recomputes, and the rule recomputes
                // it from the conclusion `assume` hands back.
                let assumed = subst_var(&body, x.as_str(), &Term::Var(intern(fresh)))
                    .map_err(|e| format!("step {number} (`obtain`): {e:?}"))?;
                let fresh = fresh.clone();
                hyps.push(assumed);
                builds.push(Box::new(move |t| {
                    exists_elim(env, &assume(env, &h)?, &fresh, &t)
                }));
            }
            T::LeElim(fresh) => {
                // The same shape as `obtain` - one identifier, the last hypothesis
                // opened at a fresh variable - with the one check that makes it the
                // order's eliminator: the hypothesis has to BE an order. `Le` is
                // `exists k. a + k = b` in this tree, so an existential that is not of
                // that shape is refused here rather than eliminated under the order's
                // name, and the refusal says which of the two it is.
                let Some(h) = hyps.pop() else {
                    return Err(format!(
                        "step {number} (`le_elim`): there is no hypothesis to open"
                    ).into());
                };
                let (x, body) = match &h {
                    Prop::Exists(x, body) => (*x, (**body).clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`le_elim`): the last hypothesis is not an order, \
                             and `Le` is `exists k. a + k = b`: {h:?}"
                        ).into())
                    }
                };
                let is_order = matches!(&body, Prop::Eq(lhs, rhs)
                    if matches!(lhs, Term::App(f, args)
                        if f.head() == Some("add") && args.len() == 2 && args[1] == Term::var(x.as_str()))
                    && rhs != &Term::var(x.as_str()));
                if !is_order {
                    return Err(format!(
                        "step {number} (`le_elim`): the last hypothesis is an existential and \
                         not an order: its body is not `a + k = b` with the bound variable in \
                         the second argument of the addition: {h:?}"
                    ).into());
                }
                let assumed = subst_var(&body, x.as_str(), &Term::Var(intern(fresh)))
                    .map_err(|e| format!("step {number} (`le_elim`): {e:?}"))?;
                let fresh = fresh.clone();
                hyps.push(assumed);
                builds.push(Box::new(move |t| {
                    le_elim(env, &assume(env, &h)?, &fresh, &t)
                }));
            }
            T::Left => {
                let (p, q) = match &goal {
                    Prop::Or(p, q) => ((**p).clone(), (**q).clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`left`): the goal is not a disjunction: {goal:?}"
                        ).into())
                    }
                };
                goal = p;
                builds.push(Box::new(move |t| or_intro_left(env, &t, &q)));
            }
            T::Right => {
                let (p, q) = match &goal {
                    Prop::Or(p, q) => ((**p).clone(), (**q).clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`right`): the goal is not a disjunction: {goal:?}"
                        ).into())
                    }
                };
                goal = q;
                builds.push(Box::new(move |t| or_intro_right(env, &p, &t)));
            }
            T::FalseElim => {
                if !hyps.iter().any(|h| h == &Prop::False) {
                    return Err(format!(
                        "step {number} (`false_elim`): no hypothesis is `false`, and the rule \
                         closes a goal from one that is"
                    ).into());
                }
                let f = assume(env, &Prop::False).map_err(|e| format!("step {number}: {e:?}"))?;
                closed = Some(false_elim(env, &f, &goal).map_err(|e| format!("step {number}: {e:?}"))?);
            }
            T::ImpElim(statement) => {
                // Two refusals and not one, because the two failures are different
                // repairs: an arrow into the goal that is not there is a different
                // script from an arrow whose premise nobody states.
                //
                // Two shapes and not one, and the second is a composition of rules the
                // kernel already has. An arrow whose consequent is the goal is modus
                // ponens and nothing else. An arrow whose consequent is a UNIVERSAL
                // that has the goal as an instance is modus ponens followed by
                // `all_elim` at the term that makes it the goal - `imp_elim` hands
                // back the universal, `all_elim` instantiates it, and the instance is
                // checked against the goal by equality, not by any kind of match. No
                // rule is added, no conclusion is anything the arrow does not say, and
                // a goal that is not an instance is refused.
                //
                // The binder names are not part of the step. `forall e. e = e` and
                // `forall f. f = f` are one statement, and the comparison that decides
                // whether an arrow's consequent IS the goal is `alpha_eq`: a binder in
                // the goal and a binder in the lemma that bind the same variable at the
                // same depth are the same binder under two names. Without it a goal
                // whose consequent was written with one name and a lemma that wrote the
                // other were two statements. Hand-naming does not repair that: writing
                // the goal's binder with the lemma's name makes the two texts look
                // alike and leaves the step refusing, because the name an arrow carries
                // is the one that was born with it - `all_elim` renames a binder that
                // would capture, and a definition's expansion is written at its own
                // binder - and not the one a later line types.
                //
                // This is not a twenty-fifth rule: no rule is applied to rename
                // anything, and `spelled_as` re-spells the conclusion the rule already
                // produced so that the theorem handed back says what the goal says.
                // The twenty-four are unchanged.
                let mut at: Option<Term> = None;
                // Written with a statement, the arrow spent is the one that IS that
                // statement: two arrows into the same goal differ only by their
                // premises, and the frame is positional, so the newest is a guess
                // between them. Same handle `carry` takes, and the same two spellings.
                let wanted = Handle::read(env, statement.as_ref(), "imp_elim", number, &frame_variables(&goal, &hyps))?;
                let arrow = hyps.iter().rev().find_map(|h| {
                    let asked = match &wanted {
                        None => true,
                        Some(wanted) => wanted.is(h),
                    };
                    if !asked {
                        return None;
                    }
                    match h {
                        Prop::Imp(a, b) if alpha_eq(b, &goal) => Some(((**a).clone(), h.clone())),
                        Prop::Imp(a, b) => match &**b {
                            Prop::All(x, body) => {
                                let term = instance_of(body, x.as_str(), &goal)?;
                                at = Some(term);
                                Some(((**a).clone(), h.clone()))
                            }
                            _ => {
                                sigha_base::law!(catchall);
                                None
                            }
                        },
                        _ => {
                            sigha_base::law!(catchall);
                            None
                        }
                    }
                });
                let Some((premise, arrow)) = arrow else {
                    // A named step that found nothing has two failures worth telling
                    // apart: the statement is not in the frame at all, or it is and it
                    // is the wrong shape. The first is a script that named the wrong
                    // hypothesis; the second is a script that named the right one for
                    // the wrong step.
                    if let Some(written) = statement {
                        let shown = crate::show::show(written);
                        let present =
                            wanted.as_ref().map(|wanted| wanted.present(&hyps)).unwrap_or(false);
                        if present {
                            return Err(format!(
                                "step {number} (`imp_elim` ({shown})): that hypothesis is in the \
                                 frame, but it is not an arrow into the goal and not an arrow \
                                 whose consequent has the goal as an instance: {goal:?}"
                            ).into());
                        }
                        let frame: Vec<String> = hyps.iter().map(crate::show::show).collect();
                        return Err(format!(
                            "step {number} (`imp_elim` ({shown})): no hypothesis is {shown}; \
                             the frame holds {}",
                            if frame.is_empty() {
                                "nothing".to_string()
                            } else {
                                frame.join(", ")
                            }
                        ).into());
                    }
                    // The commonest way to read this refusal as a defect in the entry is
                    // a citation with more than one premise: the frame does hold an arrow
                    // whose consequent ends at the goal, but the consequent is itself an
                    // arrow, so it is not the goal and this step will not chain. The hint
                    // names the repair instead of leaving the reader to find it.
                    let chain = hyps.iter().rev().find_map(|h| match h {
                        Prop::Imp(_, b) if matches!(**b, Prop::Imp(_, _)) => Some(b),
                        _ => {
                            sigha_base::law!(catchall);
                            None
                        }
                    });
                    let hint = match chain {
                        Some(_) => " - a hypothesis is an arrow whose consequent is another \
                                   arrow, so this step will not chain it: `elim` spends the \
                                   pair in one step, and a `have` of the tail arrow spent \
                                   here is the longer way to the same place"
                            .to_string(),
                        None => String::new(),
                    };
                    // What the frame does hold, so the difference is read and not
                    // guessed: every arrow with its consequent, and the one word that
                    // makes a consequent that IS the goal read as one that is not.
                    let arrows: Vec<String> = hyps
                        .iter()
                        .rev()
                        .filter_map(|h| match h {
                            Prop::Imp(a, b) => Some(format!(
                                "`{}` gives `{}`",
                                crate::show::show(a),
                                crate::show::show(b)
                            )),
                            _ => {
                                sigha_base::law!(catchall);
                                None
                            }
                        })
                        .collect();
                    let listed = if arrows.is_empty() {
                        "the frame holds no arrow at all".to_string()
                    } else {
                        format!("the arrows in the frame are: {}", arrows.join("; "))
                    };
                    return Err(format!(
                        "step {number} (`imp_elim`): no hypothesis is an arrow into the goal: the \
                         goal is `{}`, and {listed}{hint}",
                        crate::show::show(&goal)
                    ).into());
                };
                // THE PREMISE IS FOUND THE WAY AN EQUATION IS FOUND, and not by
                // structural equality alone: the frame carries a hypothesis in the
                // spelling the kernel normalised it to, and the premise an `all_elim`
                // built carries the spelling the script typed, so `(x + a) + c = (b + a) + c`
                // and `x + (a + c) = b + (a + c)` are one equation in two
                // associations and used to be two. `find_equation` tries the exact
                // spelling first, so every step that already matched keeps its cost
                // and its meaning; the polynomial comparison is the fallback and only
                // runs when the exact one misses. No rule is added.
                let stated = find_statement(env, &hyps, &premise);
                let Some(premise) = stated else {
                    return Err(format!(
                        "step {number} (`imp_elim`): no hypothesis states the arrow's premise: \
                         {premise:?}"
                    ).into());
                };
                let a = assume(env, &arrow).map_err(|e| format!("step {number}: {e:?}"))?;
                let b = assume(env, &premise).map_err(|e| format!("step {number}: {e:?}"))?;
                let applied = imp_elim(env, &a, &b).map_err(|e| format!("step {number}: {e:?}"))?;
                match at {
                    None => closed = Some(spelled_as(applied, &goal)),
                    Some(term) => {
                        let instance = all_elim(env, &applied, &term)
                            .map_err(|e| format!("step {number}: {e:?}"))?;
                        // The composition is sound only because this is the goal: the
                        // step concludes the instantiated consequent and nothing else,
                        // and a binder `all_elim` renamed on the way is the same
                        // statement, not a different one.
                        if !alpha_eq(instance.concl(), &goal) {
                            return Err(format!(
                                "step {number} (`imp_elim`): the instantiated consequent is \
                                 not the goal: {instance:?} against {goal:?}"
                            ).into());
                        }
                        closed = Some(spelled_as(instance, &goal));
                    }
                }
            }
            T::AllElim(term, statement) => {
                // Without a statement the hypothesis this step spends is the newest
                // universal in the frame, because hypotheses carry no names here.
                // Written with one, it is the universal that IS that statement: the
                // frame is positional, and a branch that assumed two universals - the
                // one it needs and the one `induction` built - has no other way to
                // say which one it means. Same handle `carry` takes.
                //
                // The newest is the wrong one often enough to matter: an instantiation
                // the newest universal would capture is refused rather than renamed, so
                // a frame whose order puts the strong hypothesis last loses the step.
                let wanted = Handle::read(env, statement.as_ref(), "all_elim", number, &frame_variables(&goal, &hyps))?;
                let found = hyps.iter().rev().find_map(|h| match h {
                    Prop::All(x, body) => {
                        // A named step spends the hypothesis that IS the statement,
                        // in the spelling written or the spelling expanded: the same
                        // two the `carry` handle compares.
                        let asked = match &wanted {
                            None => true,
                            Some(wanted) => wanted.is(h),
                        };
                        if asked {
                            Some((*x, (**body).clone(), h.clone()))
                        } else {
                            None
                        }
                    }
                    _ => {
                        sigha_base::law!(catchall);
                        None
                    }
                });
                // The term is written in the surface grammar, so it is lowered the
                // way the goal's terms are: the step carries a term of this kernel,
                // not the text it was read from.
                let at = elaborate_in_frame(term, &frame_variables(&goal, &hyps))
                    .map_err(|e| format!("step {number} (`all_elim`): {e}"))?;
                let shown = crate::show::show_term(&at);
                let Some((x, body, universal)) = found else {
                    if let Some(written) = statement {
                        let frame: Vec<String> = hyps.iter().map(crate::show::show).collect();
                        return Err(format!(
                            "step {number} (`all_elim ({}) {shown}`): no hypothesis is the \
                             universal {}; the frame holds {}",
                            crate::show::show(written),
                            crate::show::show(written),
                            if frame.is_empty() {
                                "nothing".to_string()
                            } else {
                                frame.join(", ")
                            }
                        ).into());
                    }
                    return Err(format!(
                        "step {number} (`all_elim {shown}`): no hypothesis is a universal: {goal:?}"
                    ).into());
                };
                let instance = subst_var_alpha(&body, x.as_str(), &at)
                    .map_err(|e| format!("step {number} (`all_elim {shown}`): {e:?}"))?;
                // The instance is the newest hypothesis from here, which is what
                // `obtain` does with the body it opens: `rewrite` and `assumption`
                // read the last hypothesis, so the step that wants the instance
                // does not have to say which one it means.
                hyps.push(instance.clone());
                builds.push(Box::new(move |t| {
                    // The steps below may assume the instance and the frame assumes
                    // the universal, so the instance is discharged and the universal
                    // spent on it: the theorem handed back is the one the step was
                    // given, from the hypothesis the frame had and from nothing else.
                    let arrow = imp_intro(env, &instance, &t)?;
                    let derived = all_elim(env, &assume(env, &universal)?, &at)?;
                    imp_elim(env, &arrow, &derived)
                }));
            }
            T::Elim(terms, statement) => {
                // The goal decides which hypothesis, and the frame's order does not:
                // every hypothesis is tried newest first and the first that peels to
                // the goal is the one spent. A written statement narrows that to the
                // one hypothesis that IS it, the same handle `carry` and `imp_elim`
                // take.
                //
                // Each attempt builds a real theorem and a refusal throws it away, so
                // a hypothesis that does not reach the goal costs nothing but the
                // attempt: the step either closes with one theorem or refuses, and it
                // never leaves a half-spent frame behind.
                let in_frame = frame_variables(&goal, &hyps);
                let wanted = Handle::read(env, statement.as_ref(), "elim", number, &in_frame)?;
                let mut written: Vec<Term> = Vec::with_capacity(terms.len());
                for term in terms {
                    written.push(
                        elaborate_in_frame(term, &in_frame)
                            .map_err(|e| format!("step {number} (`elim`): {e}"))?,
                    );
                }
                let mut closed_by: Option<Thm> = None;
                let mut last: Option<String> = None;
                for h in hyps.iter().rev() {
                    if let Some(wanted) = &wanted {
                        if !wanted.is(h) {
                            continue;
                        }
                    }
                    match peel_to_goal(env, h, &goal, &hyps, &written) {
                        Ok(made) => {
                            closed_by = Some(made);
                            break;
                        }
                        Err(e) => last = Some(format!("`{}`: {e}", crate::show::show(h))),
                    }
                }
                let Some(made) = closed_by else {
                    let shown: Vec<String> = hyps.iter().map(crate::show::show).collect();
                    let why = match last {
                        Some(why) => format!("the newest hypothesis that was tried refused: {why}"),
                        None => "no hypothesis was tried".to_string(),
                    };
                    return Err(format!(
                        "step {number} (`elim`): no hypothesis reaches the goal: the goal is \
                         `{}`, the frame holds {}, and {why}",
                        crate::show::show(&goal),
                        if shown.is_empty() {
                            "nothing".to_string()
                        } else {
                            shown.join(", ")
                        }
                    ).into());
                };
                closed = Some(made);
            }
            T::LeIntro(a, b, k) => {
                // The rule at the two sides and the witness. The premise is not a
                // subgoal: it is the hypothesis `a + k = b`, which the rule checks the
                // witness against, so a witness that does not satisfy the equation is
                // refused here instead of becoming a goal nobody can close. That check
                // is the whole of what this word adds over `exists`, which takes a
                // witness and asks for the equation afterwards.
                let in_frame = frame_variables(&goal, &hyps);
                let a = elaborate_in_frame(a, &in_frame)
                    .map_err(|e| format!("step {number} (`le_intro`): {e}"))?;
                let b = elaborate_in_frame(b, &in_frame)
                    .map_err(|e| format!("step {number} (`le_intro`): {e}"))?;
                let k = elaborate_in_frame(k, &in_frame)
                    .map_err(|e| format!("step {number} (`le_intro`): {e}"))?;
                let want = Prop::Eq(Term::add(a.clone(), k.clone()), b.clone());
                let Some(premise) = hyps.iter().rev().find(|h| **h == want) else {
                    let shown: Vec<String> = hyps.iter().map(crate::show::show).collect();
                    return Err(format!(
                        "step {number} (`le_intro`): no hypothesis is `{}`, and that is the \
                         equation the witness has to satisfy: the frame holds {}",
                        crate::show::show(&want),
                        if shown.is_empty() { "nothing".to_string() } else { shown.join(", ") }
                    ).into());
                };
                let assumed = assume(env, premise)
                    .map_err(|e| format!("step {number} (`le_intro`): {e:?}"))?;
                let made = le_intro(env, &a, &b, &k, &assumed)
                    .map_err(|e| format!("step {number} (`le_intro`): {e:?}"))?;
                if made.concl() != &goal && !alpha_eq(made.concl(), &goal) {
                    return Err(format!(
                        "step {number} (`le_intro`): the order this witness gives is `{}` and \
                         the goal is `{}`",
                        crate::show::show(made.concl()),
                        crate::show::show(&goal)
                    ).into());
                }
                closed = Some(made);
            }
            T::AndIntro => {
                let (p, q) = match &goal {
                    Prop::And(p, q) => ((**p).clone(), (**q).clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`and_intro`): the goal is not a conjunction: {goal:?}"
                        ).into())
                    }
                };
                // The left conjunct is the goal from here, and the right one waits
                // with the hypotheses this frame already has: both branches of a
                // conjunction see the same context, which is why this word cannot
                // leak one branch's assumption into the other.
                splits.push(Split {
                    watermark: builds.len(),
                    todo: vec![(q, hyps.clone())],
                    done: Vec::new(),
                    combine: Box::new(|mut proofs| {
                        // In the order they were proved: the left conjunct first,
                        // which is the branch the goal became.
                        let left = proofs.remove(0);
                        let right = proofs.remove(0);
                        and_intro(env, &left, &right)
                    }),
                });
                goal = p;
            }
            T::OrElim(named) => {
                let at = match named {
                    None => None,
                    Some(named) => {
                        let at = hyps
                            .iter()
                            .rposition(|h| matches!(h, Prop::Or(..)) && mentions_prop(h, named));
                        if at.is_none() {
                            let shown: Vec<String> = hyps.iter().map(crate::show::show).collect();
                            return Err(format!(
                                "step {number} (`or_elim {named}`): no hypothesis is `{named}`; the frame holds {}",
                                if shown.is_empty() {
                                    "nothing".to_string()
                                } else {
                                    shown.join(", ")
                                }
                            ).into());
                        }
                        at
                    }
                };
                let Some((made, first, left_hyps)) =
                    disjunction_split_at(env, &goal, &hyps, builds.len(), at)
                else {
                    return Err(format!(
                        "step {number} (`or_elim`): no hypothesis is a disjunction: {goal:?}"
                    ).into());
                };
                splits.push(made);
                goal = first;
                hyps = left_hyps;
            }
            T::Carry(statement) => {
                // The idiom `and_intro` then `and_elim_right`, as one step: the
                // hypothesis ends up in the proof's hypotheses without being used,
                // which is what a branch that does not need it has to do before
                // `imp_intro` can discharge it.
                //
                // Written with a statement, the hypothesis kept is the one that IS
                // that statement: the frame is positional, and inside a branch that
                // assumed several things the first one is not the one the branch owes.
                // Same handle `and_left` takes, and the same reason - `exists_elim`
                // refuses a branch that does not assume the body at the fresh
                // variable, and a branch that does not need the body has no other way
                // to say so.
                let wanted = Handle::read(env, statement.as_ref(), "carry", number, &frame_variables(&goal, &hyps))?;
                let h = match &wanted {
                    None => hyps.first().cloned(),
                    Some(wanted) => hyps.iter().find(|h| wanted.is(h)).cloned(),
                };
                let Some(h) = h else {
                    if let Some(wanted) = &wanted {
                        let shown: Vec<String> = hyps.iter().map(crate::show::show).collect();
                        return Err(format!(
                            "step {number} (`carry`): no hypothesis is {}; the frame holds {}",
                            crate::show::show(&wanted.expanded),
                            if shown.is_empty() {
                                "nothing".to_string()
                            } else {
                                shown.join(", ")
                            }
                        ).into());
                    }
                    return Err(format!(
                        "step {number} (`carry`): there is no hypothesis to keep"
                    ).into());
                };
                builds.push(Box::new(move |t| {
                    let assumed = assume(env, &h)?;
                    let carried = and_intro(env, &assumed, &t)?;
                    and_elim_right(env, &carried)
                }));
            }
            T::Cases => {
                // Three shapes, and which one this step is comes from what it is
                // standing on. A universal goal is the constructor split `cases`
                // has always meant, unchanged down to the number of rules, so no
                // entry that already proved something measures differently. A goal
                // that is not universal is a hypothesis's step: a disjunction's two
                // sides, or a conjunction's two halves. The hypotheses carry no
                // names in this interpreter, so the word reads the last one - the
                // same way `obtain` and `rewrite` do.
                match &goal {
                    Prop::All(name, body) => {
                        // The two constructors of `Nat`, as two subgoals: `p 0` and
                        // `all n. p n -> p (S n)`. This is what `induction_on` reads,
                        // and what the strong rule cannot: it decides which
                        // constructor a variable stands for instead of assuming a
                        // uniform step.
                        let (name, body) = (*name, (**body).clone());
                        let (made, first, first_hyps) =
                            constructor_split(env, name.as_str(), &body, &hyps, builds.len(), false)
                                .map_err(|e| format!("step {number} (`cases`): {e:?}"))?;
                        splits.push(made);
                        goal = first;
                        hyps = first_hyps;
                    }
                    _ => {
                        if hyps.last().map(|h| matches!(h, Prop::Or(..))).unwrap_or(false) {
                            let (made, first, left_hyps) =
                                disjunction_split(env, &goal, &hyps, builds.len())
                                    .expect("the last hypothesis is a disjunction");
                            splits.push(made);
                            goal = first;
                            hyps = left_hyps;
                        } else if let Some(Prop::And(a, b)) = hyps.last().cloned() {
                            // A conjunction hypothesis becomes two hypotheses. The
                            // kernel has both eliminations and no word spent them,
                            // and `obtain` refuses a conjunction by name, so a
                            // script that got a conjunction could not reach either
                            // half. The conjunction itself is spent here: the
                            // branch carries it through `assume`, which is what the
                            // `imp_intro` from `intros` discharges.
                            let mut rest = hyps.clone();
                            rest.pop();
                            let conjunction = Prop::And(a.clone(), b.clone());
                            let (left, right) = ((*a).clone(), (*b).clone());
                            let mut branch_hyps = rest.clone();
                            branch_hyps.push(left.clone());
                            branch_hyps.push(right.clone());
                            builds.push(Box::new(move |t| {
                                // Either half may go unused, and an unused premise
                                // is discharged like a used one.
                                let arrow_b = imp_intro(env, &right, &t)?;
                                let arrow_a = imp_intro(env, &left, &arrow_b)?;
                                let assumed = assume(env, &conjunction)?;
                                let a_thm = and_elim_left(env, &assumed)?;
                                let b_thm = and_elim_right(env, &assumed)?;
                                let at_b = imp_elim(env, &arrow_a, &a_thm)?;
                                imp_elim(env, &at_b, &b_thm)
                            }));
                            hyps = branch_hyps;
                        } else {
                            return Err(format!(
                                "step {number} (`cases`): the goal is not a universal, and the last \
                                 hypothesis is neither a disjunction nor a conjunction: {goal:?}"
                            ).into());
                        }
                    }
                }
            }
            T::ReduceHyp(statement) => {
                // The last equation, in constructor form, in place. The frame
                // keeps the reduced statement and the builder converts it back:
                // `a = b` is `a' = b'` because `identity` decides `a = a'` and
                // `b = b'`, so the branch's proof of the goal under `a' = b'` is
                // the proof under `a = b` with one `trans` in front of it.
                //
                // Written with a statement, the equation reduced is that one: a
                // branch that left a hypothesis behind must not have to be the last
                // one for the step to reach it.
                let wanted = Handle::read(env, statement.as_ref(), "reduce", number, &frame_variables(&goal, &hyps))?;
                let chosen: Option<usize> = match &wanted {
                    None => hyps.len().checked_sub(1),
                    Some(wanted) => hyps.iter().rposition(|h| wanted.is(h)),
                };
                let Some(at) = chosen else {
                    if let Some(wanted) = &wanted {
                        let shown: Vec<String> = hyps.iter().map(crate::show::show).collect();
                        return Err(format!(
                            "step {number} (`reduce`): no hypothesis is {}; the frame holds {}",
                            crate::show::show(&wanted.expanded),
                            if shown.is_empty() { "nothing".to_string() } else { shown.join(", ") }
                        ).into());
                    }
                    return Err(format!(
                        "step {number} (`reduce`): there is no hypothesis to reduce"
                    ).into());
                };
                let Some(h) = hyps.get(at).cloned() else {
                    return Err(format!(
                        "step {number} (`reduce`): there is no hypothesis to reduce"
                    ).into());
                };
                let (a, b) = match &h {
                    Prop::Eq(a, b) => (a.clone(), b.clone()),
                    _ => {
                        return Err(format!(
                            "step {number} (`reduce`): the last hypothesis is not an equation: {h:?}"
                        ).into())
                    }
                };
                let reduce_term = |t: &Term| -> Result<Term, Error> {
                    match poly_of("add", "mul", t) {
                        Some(p) => Ok(poly_to_term(&p)),
                        None => Ok(t.clone()),
                    }
                };
                let (a2, b2) = (
                    reduce_term(&a).map_err(|e| format!("step {number}: {e:?}"))?,
                    reduce_term(&b).map_err(|e| format!("step {number}: {e:?}"))?,
                );
                let reduced = Prop::Eq(a2.clone(), b2.clone());
                if reduced == h {
                    return Err(format!(
                        "step {number} (`reduce`): the last hypothesis is already in constructor form: {h:?}"
                    ).into());
                }
                hyps.remove(at);
                hyps.push(reduced.clone());
                let original = h;
                builds.push(Box::new(move |t| {
                    let assumed = assume(env, &original)?;
                    let id_a = identity(env, &Prop::Eq(a.clone(), a2.clone()))?;
                    let id_b = identity(env, &Prop::Eq(b.clone(), b2.clone()))?;
                    let back_a = sym(env, &id_a)?;
                    let mid = trans(env, &back_a, &assumed)?;
                    let joined = trans(env, &mid, &id_b)?;
                    let arrow = imp_intro(env, &reduced, &t)?;
                    imp_elim(env, &arrow, &joined)
                }));
            }
            T::SplitOn(named) => {
                // The split that keeps the constructor in the goal. The two
                // branches are the goal at `0` and at `S v` with the frame's
                // hypotheses substituted the same way, and the theorem is built
                // through `induction_on` at the property `H -> goal`: the base is
                // the zero branch with the hypotheses folded into arrows, the step
                // is `all n. P n -> P (S n)` built from the successor branch
                // (which is `P (S v)` for a free `v`) by generalising `v` and
                // instantiating at `n`, and `all_elim` at the variable gives the
                // frame's goal back, whose hypotheses are then spent one at a time.
                let named = named.clone();
                let at_zero = subst_var(&goal, &named, &Term::Lit(0))
                    .map_err(|e| format!("step {number} (`split {named}`): {e:?}"))?;
                let at_succ = subst_var(&goal, &named, &Term::succ(Term::var(&named)))
                    .map_err(|e| format!("step {number} (`split {named}`): {e:?}"))?;
                let substitute = |with: &Term| -> Result<Vec<Prop>, Error> {
                    hyps.iter().map(|h| subst_var(h, &named, with)).collect()
                };
                let zero_hyps = substitute(&Term::Lit(0))
                    .map_err(|e| format!("step {number} (`split {named}`): {e:?}"))?;
                let succ_hyps = substitute(&Term::succ(Term::var(&named)))
                    .map_err(|e| format!("step {number} (`split {named}`): {e:?}"))?;
                let frame_hyps = hyps.clone();
                let variable = named.clone();
                let property = frame_hyps.iter().rev().fold(goal.clone(), |acc, h| {
                    Prop::Imp(Box::new(h.clone()), Box::new(acc))
                });
                let base_hyps = zero_hyps.clone();
                let step_hyps = succ_hyps.clone();
                let proved = property;
                let made = Split {
                    watermark: builds.len(),
                    todo: vec![(at_succ, step_hyps)],
                    done: Vec::new(),
                    combine: Box::new(move |mut proofs| {
                        let zero = proofs.remove(0);
                        let succ = proofs.remove(0);
                        let mut base = zero;
                        for h in base_hyps.iter().rev() {
                            base = imp_intro(env, h, &base)?;
                        }
                        let mut succ = succ;
                        for h in succ_hyps.iter().rev() {
                            succ = imp_intro(env, h, &succ)?;
                        }
                        // `succ` is `P (S v)` with `v` free; generalise it, then
                        // read the induction step off it at `n`.
                        let all_succ = all_intro(env, &variable, &succ)?;
                        let at_n = all_elim(env, &all_succ, &Term::var(&variable))?;
                        let step_body = imp_intro(env, &proved, &at_n)?;
                        let step = all_intro(env, &variable, &step_body)?;
                        let all = induction_on(env, &variable, &proved, &base, &step)?;
                        let at_variable = all_elim(env, &all, &Term::var(&variable))?;
                        let mut out = at_variable;
                        for h in frame_hyps.iter() {
                            out = imp_elim(env, &out, &assume(env, h)?)?;
                        }
                        Ok(out)
                    }),
                };
                splits.push(made);
                goal = at_zero;
                hyps = zero_hyps;
            }
            T::CasesOn(named) => {
                // The same step, with the variable written down. The shape that
                // was missing is the one a script has after `intros`: the binder is
                // spent, the variable is free in the goal, and `cases` refused
                // because the goal was no longer a universal. The constructors are
                // the same two, and the step reads the universal back at the
                // variable it was written for.
                let named = named.clone();
                let (body, read_back) = match &goal {
                    Prop::All(binder, body) => {
                        if binder.as_str() != named.as_str() {
                            return Err(format!(
                                "step {number} (`cases {named}`): the goal binds `{binder}`, not \
                                 `{named}`; write `cases {binder}` for the goal's own variable"
                            ).into());
                        }
                        ((**body).clone(), false)
                    }
                    _ => {
                        // A variable the goal does not mention can still be the one a
                        // hypothesis is about: the division step's `w` is in the
                        // hypotheses and not in the goal. The step is the same two
                        // constructors - `p 0` and `all w. p -> p[S w]` - and the
                        // hypotheses travel into both branches as they stand, so
                        // nothing is assumed about the variable that the branches do
                        // not already carry.
                        if !mentions_prop(&goal, &named)
                            && !hyps.iter().any(|h| mentions_prop(h, &named))
                        {
                            return Err(format!(
                                "step {number} (`cases {named}`): neither the goal nor a \
                                 hypothesis mentions `{named}`, so there is no variable to case \
                                 on: {goal:?}"
                            ).into());
                        }
                        (goal.clone(), true)
                    }
                };
                let (made, first, first_hyps) =
                    constructor_split(env, &named, &body, &hyps, builds.len(), read_back)
                        .map_err(|e| format!("step {number} (`cases {named}`): {e:?}"))?;
                splits.push(made);
                goal = first;
                hyps = first_hyps;
            }
            T::Induction | T::InductionOn(_) => {
                let (name, body) = match step {
                    // `induction on x`: the variable is in the frame and the body is the
                    // goal as it stands. The frame's binders carry no type, and the rule
                    // is the naturals' case principle, so none is needed.
                    T::InductionOn(x) => (x.clone(), goal.clone()),
                    _ => match &goal {
                        Prop::All(x, body) => (x.as_str().to_string(), (**body).clone()),
                        _ => {
                            return Err(format!(
                                "step {number} (`induction`): the goal is not a universal, so there is \
                                 no variable to induct on: {goal:?}"
                            ).into())
                        }
                    },
                };
                // The step the rule reads is `all n. (all m. m < n -> p[m]) -> p`, and
                // the grammar cannot write the inner `forall`: the word builds it.
                //
                // The variable it builds was written `m`, and a property that binds `m`
                // itself was refused: the substitution would capture that binder, and
                // `subst_var` refuses rather than renames. A name the word chose is not
                // the script's to keep, so it is the word's to rename - and only when it
                // has to be. `m` stays `m` wherever nothing captures it, because a name
                // that does not move is a name no quoted statement can lose.
                // `name != "m"` is load-bearing: with the induction variable itself named
                // `m`, the substitution succeeds trivially and the guard is built as
                // `m < m`, which is false and makes the hypothesis useless. Measured on
                // `forall m. Le(0, m)`: the frame came out as
                // `forall m. ((exists k. add(S(m), k) = m) -> ...)`, and `S m + k = m` has
                // no solution. The guard has to compare two different names.
                let (smaller_name, at_m) = match subst_var(&body, &name, &Term::var("m")) {
                    Ok(at_m) if name != "m" => ("m".to_string(), at_m),
                    Ok(_) => {
                        let fresh = fresh_step_name("m", &body, &hyps, quoted);
                        let at_m = subst_var(&body, &name, &Term::var(&fresh))
                            .map_err(|e| format!("step {number} (`induction`): {e:?}"))?;
                        (fresh, at_m)
                    }
                    Err(_) => {
                        let fresh = fresh_step_name("m", &body, &hyps, quoted);
                        let at_m = subst_var(&body, &name, &Term::var(&fresh))
                            .map_err(|e| format!("step {number} (`induction`): {e:?}"))?;
                        (fresh, at_m)
                    }
                };
                let smaller = Term::var(&smaller_name);
                // The witness of `m < n` was written `k`, and a goal that inducts on a
                // variable called `k` made the rule refuse: `nat_strong_ind` reads the
                // existential's binder and will not accept one named like either
                // variable it compares. The name is the word's, not the script's, so it
                // moves only when it has to - `k` stays `k` everywhere it does not
                // collide, because a name that does not move is a name no quoted
                // hypothesis can lose.
                let mut witness = "k".to_string();
                while witness == smaller_name || witness == name {
                    witness.push('\'');
                }
                let below = Prop::Exists(
                    intern(&witness),
                    Box::new(Prop::Eq(
                        Term::add(Term::succ(smaller), Term::var(&witness)),
                        Term::var(&name),
                    )),
                );
                let ih = Prop::All(
                    intern(&smaller_name),
                    Box::new(Prop::Imp(Box::new(below), Box::new(at_m))),
                );
                hyps.push(ih.clone());
                let step_hyp = ih;
                let variable = name;
                let proved = body.clone();
                // `nat_strong_ind` concludes `all n. p`. For `induction` that is the goal
                // itself: the binder it wraps is the goal's own, which the word took off.
                // `induction on x` has already spent that binder - `intro x` put the
                // variable in the frame and the goal is the body at it - so the rule's
                // `all x` is a binder nothing asked for. It was reaching the final
                // statement check and refusing finished proofs: `forall p. Le(0, p)`
                // with `intro p; induction on p` produced
                // `forall p. forall p. exists k. add(p, k) = f(p)` and was refused as
                // "the theorem is not the goal", on a script every step of which was
                // accepted. Read back at the variable, which is what `split` already does
                // with the same rule.
                let read_back = matches!(step, T::InductionOn(_));
                builds.push(Box::new(move |t| {
                    // The hypothesis is carried, not required to be used: a proof that
                    // never reads it still has to hand it back to `imp_intro`.
                    let carried = and_intro(env, &assume(env, &step_hyp)?, &t)?;
                    let body_proof = and_elim_right(env, &carried)?;
                    let arrow = imp_intro(env, &step_hyp, &body_proof)?;
                    let step = all_intro(env, &variable, &arrow)?;
                    let strong = nat_strong_ind(env, &variable, &proved, &step)?;
                    if read_back {
                        all_elim(env, &strong, &Term::var(&variable))
                    } else {
                        Ok(strong)
                    }
                }));
                goal = body;
            }
            T::Assumption => {
                // A hypothesis that states the goal is the step itself. When none
                // does, the goal may still be one of them up to the frame's own
                // equations - `2*q = r` states `q + q = r` - and closing it there
                // is what the reader's `have` + `rewrite` + `identity` does.
                //
                // "States the goal" is `alpha_eq` and not equality: a hypothesis that
                // binds the goal's variable under another name is the same statement,
                // and the theorem handed back says what the goal says.
                if let Some(h) = hyps.iter().find(|h| alpha_eq(h, &goal)) {
                    let assumed =
                        assume(env, h).map_err(|e| format!("step {number}: {e:?}"))?;
                    closed = Some(spelled_as(assumed, &goal));
                } else if let Some(t) = close_by_frame(env, &hyps, &goal) {
                    closed = Some(t);
                } else {
                    return Err(format!(
                        "step {number} (`assumption`): no hypothesis states the goal: {goal:?}"
                    ).into());
                }
            }
        }
        // What the step left behind: the goal it now faces and the hypotheses it
        // added. The reporting side prints this only when it differs from the goal
        // the step attacked, because a step that leaves both unchanged is the one a
        // reader has to be told about.
        if closed.is_some() {
            closed_by = Some((number, step_word(step).to_string()));
        }
        on_after(number, &goal, &hyps, closed.is_some());
        stack.push(Frame { goal, hyps, builds, closed, splits });
        // A frame that has its theorem collapses: its builders run, and the theorem
        // is a branch of the innermost split the frame still waits on, or the
        // script's answer.
        loop {
            if !stack.last().map(|f| f.closed.is_some()).unwrap_or(false) {
                break;
            }
            let mut frame = stack.pop().expect("a closed frame is on the stack");
            let closed = frame.closed.take().expect("a closed frame carries its theorem");
            // The innermost split is the one this theorem is a branch of. Its
            // builders wrap the theorem the split *builds*, not the branch that just
            // closed: draining them here would turn a branch into the frame's own
            // theorem before the combine saw it.
            if let Some(mut waiting) = frame.splits.pop() {
                // The builders above the watermark were pushed after this split,
                // inside the branch that just closed: they are that branch's own
                // steps, and the combine has to see their result rather than the
                // innermost goal they were working on.
                let mut branch = closed;
                while frame.builds.len() > waiting.watermark {
                    let build = frame.builds.pop().expect("a builder above the watermark");
                    branch = build(branch)
                        .map_err(|e| format!("the steps do not compose: {e:?}"))?;
                }
                waiting.done.push(branch);
                if waiting.todo.is_empty() {
                    let proofs = std::mem::take(&mut waiting.done);
                    frame.closed = Some(
                        (waiting.combine)(proofs)
                            .map_err(|e| format!("the steps do not compose: {e:?}"))?,
                    );
                    // The frame is closed again, at the level the split was on: the
                    // next round hands it to the split below this one, or to the
                    // script.
                    stack.push(frame);
                    continue;
                }
                let (next_goal, next_hyps) = waiting.todo.remove(0);
                frame.goal = next_goal;
                frame.hyps = next_hyps;
                frame.splits.push(waiting);
                stack.push(frame);
                break;
            }
            // No split left: the frame's own builders run and the theorem goes to
            // the frame below it.
            let mut theorem = closed;
            while let Some(build) = frame.builds.pop() {
                theorem = build(theorem).map_err(|e| format!("the steps do not compose: {e:?}"))?;
            }
            let Some(parent) = stack.last_mut() else {
                answer = Some(theorem);
                break;
            };
            let waiting = parent
                .splits
                .last_mut()
                .expect("a frame with a branch below it has split");
            waiting.done.push(theorem);
            if !waiting.todo.is_empty() {
                let (next_goal, next_hyps) = waiting.todo.remove(0);
                parent.goal = next_goal;
                parent.hyps = next_hyps;
                break;
            }
            let proofs = std::mem::take(&mut waiting.done);
            let combine = parent
                .splits
                .pop()
                .expect("the frame was waiting for these")
                .combine;
            parent.closed = Some(
                combine(proofs).map_err(|e| format!("the steps do not compose: {e:?}"))?,
            );
        }
    }
    let Some(theorem) = answer else {
        return Err(ScriptEnd::OutOfSteps.into());
    };
    // The theorem the steps built has to be the goal the script stated, with
    // nothing left assumed. Every step is a rule the kernel built, so this cannot
    // catch a wrong rule; it catches a walk that lost track of what it was proving,
    // which is the shape of the bug that made a split overwrite the split it was
    // inside of: the script said `forall n. p n` and the walk answered `p 0`.
    if theorem.concl() != goal {
        return Err(format!(
            "the script states `{}` and the steps prove `{}`: the theorem is not the goal",
            crate::show::show(goal),
            crate::show::show(theorem.concl())
        ).into());
    }
    // Nothing may be left assumed that the run was not handed. A script is handed
    // nothing and so must close; a nested `have` is handed the enclosing frame's
    // hypotheses and may use them, and the composition above carries them into the
    // theorem the enclosing script builds.
    for hyp in theorem.hyps() {
        if !assumed.contains(hyp) {
            return Err(format!(
                "the script states a closed goal and the steps leave {} hypothesis(es) open",
                theorem.hyps().len()
            ).into());
        }
    }
    Ok(theorem)
}


#[cfg(test)]
mod numeral_soundness_tests {
    use super::*;

    /// A numeral is the successor it is: `S(S(i)) = 2` is the same constructor on
    /// both sides and states a difference in the argument, not a falsehood. The
    /// rule read the numeral's decimal spelling as a constructor name and concluded
    /// `False` from a statement that is true at `i = 0`, which made the kernel
    /// inconsistent: `identity` proves `S(S(0)) = 2` and the eliminator refuted it.
    #[test]
    fn a_numeral_is_not_a_constructor_of_its_own() {
        let env = Env::nat();
        let two = Term::lit(2);
        let i = Term::var("i");
        let premise = assume(&env, &Prop::Eq(Term::succ(Term::succ(i.clone())), two.clone())).unwrap();
        let at = nat_no_confusion(&env, &premise).expect("the same constructor eliminates");
        assert_eq!(at.concl(), &Prop::Eq(Term::succ(i.clone()), Term::lit(1)));
        // And the two ways the rule has to keep: a mixed equation is a falsehood,
        // and a numeral against a different numeral is one too.
        let mixed = assume(&env, &Prop::Eq(Term::succ(i.clone()), Term::zero())).unwrap();
        assert_eq!(nat_no_confusion(&env, &mixed).unwrap().concl(), &Prop::False);
        let numerals = assume(&env, &Prop::Eq(Term::lit(2), Term::lit(3))).unwrap();
        assert_eq!(nat_no_confusion(&env, &numerals).unwrap().concl(), &Prop::False);
        // `S(a) = 2` gives `a = 1`, which is the useful direction of the same read.
        let at_two = assume(&env, &Prop::Eq(Term::succ(i.clone()), Term::lit(2))).unwrap();
        assert_eq!(
            nat_no_confusion(&env, &at_two).unwrap().concl(),
            &Prop::Eq(i, Term::lit(1))
        );
    }

    /// `identity` still proves `S(S(0)) = 2`: the repair is in the eliminator's head
    /// reading and not in the arithmetic, and a kernel that stopped proving this
    /// would be a different loss.
    #[test]
    fn the_arithmetic_still_proves_a_numeral_is_its_successors() {
        let env = Env::nat();
        let eq = Prop::Eq(Term::succ(Term::succ(Term::zero())), Term::lit(2));
        let t = identity(&env, &eq).expect("one polynomial");
        assert_eq!(t.concl(), &eq);
    }

    /// The script that proved `False` before the repair is refused now, and it is
    /// refused at the step that did it rather than at the end.
    #[test]
    fn the_script_that_refuted_a_true_equation_is_refused() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall i. (S(S(i)) = 2) -> False\nsteps:\n  intros\n  no_confusion\n";
        let err = run_script(&env, text).expect_err("a true equation is not a falsehood");
        assert!(err.contains("no_confusion"), "{err}");
        assert!(err.contains("no hypothesis is an equation between two different constructors"), "{err}");
        // The same hypothesis at the value it does force is still a step: a
        // falsehood is still a falsehood.
        let refutable = "script 1\ngoal: forall i. (S(i) = 0) -> False\nsteps:\n  intros\n  no_confusion\n";
        assert!(run_script(&env, refutable).is_ok(), "S(i) = 0 is still a falsehood");
    }
}

#[cfg(test)]
mod subst_capture_tests {
    use super::*;

    /// The check is by reach: a substitution that never goes under the binder is
    /// allowed, and the same-name case below is still refused.
    #[test]
    fn a_substitution_that_never_reaches_the_binder_is_allowed() {
        let p = Prop::And(
            Box::new(Prop::Eq(Term::var("a"), Term::var("b"))),
            Box::new(Prop::Exists(intern("j"),
                Box::new(Prop::Eq(Term::var("j"), Term::var("j"))),
            )),
        );
        let out = subst_var(&p, "a", &Term::var("j")).expect("the substitution never reaches it");
        assert_ne!(out, p);
    }

    /// And the case that must still refuse still refuses.
    #[test]
    fn a_substitution_that_reaches_the_binder_is_still_refused() {
        let p = Prop::All(intern("j"),
            Box::new(Prop::Eq(Term::var("a"), Term::var("j"))),
        );
        let err = subst_var(&p, "a", &Term::var("j")).expect_err("the term would be captured");
        assert!(format!("{err:?}").contains("captured"), "{err:?}");
    }
}

#[cfg(test)]
mod all_elim_tests {
    use super::*;

    /// The word puts the instance in the frame as the newest hypothesis, and the
    /// steps under it see that instance: the universal the frame holds is assumed,
    /// spent at the term the script wrote, and the instance is what the steps after
    /// it read. The instance is discharged and not assumed, so the theorem the
    /// script builds carries the universal alone.
    #[test]
    fn the_word_instantiates_the_newest_universal_and_the_steps_see_the_instance() {
        let env = Env::nat();
        // `induction` is the only place a universal hypothesis arrives: it builds
        // `all m. m < n -> m + 0 = m` and puts it in the frame. Both steps are the
        // same word, and the second finds the universal again past the arrow the
        // first one left in front of it.
        let text = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  induction\n  all_elim 0\n  all_elim 1\n  identity\n";
        let thm = run_script(&env, text).expect("the steps prove the goal");
        assert!(thm.hyps().is_empty(), "the instance is discharged, not assumed");
        assert_eq!(crate::show::show(thm.concl()), "forall n. add(n, 0) = n");
        // Each instantiation costs four rules and no binder: `assume` the universal,
        // `all_elim` it, `imp_intro` the instance away and `imp_elim` it back. The
        // number is read from the same script without the two steps rather than
        // typed, so a rule that moved moves it.
        let plain = run_script(
            &env,
            "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  induction\n  identity\n",
        )
        .expect("the goal closes without the word");
        assert_eq!(thm.steps(), plain.steps() + 8, "four rules per instantiation");
        assert_eq!(
            thm.rule_uses().iter().find(|(rule, _)| *rule == "all_elim").map(|(_, n)| *n),
            Some(2),
            "{:?}",
            thm.rule_uses()
        );
    }

    /// A frame with no universal has nothing to instantiate, and the refusal names
    /// the term the script wrote.
    #[test]
    fn a_frame_with_no_universal_is_refused() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall n. n = n\nsteps:\n  intros\n  all_elim 0\n";
        let err = run_script(&env, text).expect_err("no universal is a refusal");
        assert!(err.contains("no hypothesis is a universal"), "{err}");
        assert!(err.contains("`all_elim 0`"), "{err}");
    }

    /// The word buys the instantiation and nothing else. The hypothesis `induction`
    /// builds is `all m. m < n -> p m`, so its instance is an arrow whose premise is
    /// `n < n` - and a premise no hypothesis states is still refused by `imp_elim`.
    /// The arrow reaches the goal, which is what the word is for; the premise is the
    /// step the surface does not have.
    #[test]
    fn the_instance_reaches_the_goal_and_the_premise_is_not_invented() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall n. n + 0 = n\nsteps:\n  induction\n  all_elim n\n  imp_elim\n";
        let err = run_script(&env, text).expect_err("the premise is not in the frame");
        assert!(err.contains("no hypothesis states the arrow's premise"), "{err}");
    }

    /// Two universals in the frame, and the step can name the one it spends. Without a
    /// statement it spends the newest, which is the only one it used to be able to
    /// reach: the frame is positional and this is the handle `carry` takes.
    #[test]
    fn all_elim_can_name_the_universal_it_spends() {
        let env = Env::nat();
        // The newest universal is `0 + b = b` and the goal is `5 + 0 = 5`, so the
        // instance the unnamed step puts in the frame is the wrong one.
        let named = "script 1\n\
goal: (forall a. a + 0 = a) -> (forall b. 0 + b = b) -> (5 + 0 = 5)\n\
steps:\n\
  intros\n\
  all_elim (forall a. a + 0 = a) 5\n\
  assumption\n";
        let proved = run_script(&env, named).expect("the named universal is the one that closes it");
        assert_eq!(proved.steps(), 7, "two intros, the instantiation and the assumption");

        // The newest universal is the wrong one, and the step still closes: the
        // frame carries `5 + 0 = 5` once the named instance is in it, and the
        // assumption reads the frame. The count is the measurement of that, and
        // it is three more than the named route because the instantiation the
        // unnamed step spends is the wrong one and the rewrite pays for it.
        let unnamed = "script 1\n\
goal: (forall a. a + 0 = a) -> (forall b. 0 + b = b) -> (5 + 0 = 5)\n\
steps:\n\
  intros\n\
  all_elim 5\n\
  assumption\n";
        let unnamed = run_script(&env, unnamed).expect("the frame still states the goal");
        assert_eq!(unnamed.steps(), 15, "two intros, the wrong instance and the frame's rewrite");
    }

    /// The frame `[H, IH]` whose newest universal would capture the term: naming the
    /// other one is the step, and it is the step the descent was missing. The unnamed
    /// form is the refusal the executor measured.
    #[test]
    fn a_named_all_elim_reaches_past_a_capture() {
        let env = Env::nat();
        let named = "script 1\n\
goal: (forall a. a + 0 = a) -> (forall m. forall n. m = m) -> (S(n) + 0 = S(n))\n\
steps:\n\
  intros\n\
  all_elim (forall a. a + 0 = a) S(n)\n\
  assumption\n";
        let proved = run_script(&env, named).expect("the named universal does not capture");
        assert_eq!(proved.steps(), 7, "two intros, the instantiation and the assumption");

        let unnamed = "script 1\n\
goal: (forall a. a + 0 = a) -> (forall m. forall n. m = m) -> (S(n) + 0 = S(n))\n\
steps:\n\
  intros\n\
  all_elim S(n)\n";
        // The binder is renamed rather than refused, so the unnamed step no longer
        // fails on the name: it instantiates the newest universal at `S(n)` and the
        // goal that follows is a different one. The failure moved from the capture to
        // the statement, which is where it belongs.
        let err = run_script(&env, unnamed).expect_err("the newest universal is not the goal's");
        assert!(!err.contains("captured"), "the binder is renamed, not refused: {err}");
    }
}

#[cfg(test)]
mod all_elim_alpha_tests {
    use super::*;

    /// A universal whose inner binder is the name the term mentions: the binders are
    /// equivalent up to their names, so the step renames the binder and applies. Before
    /// this it refused, and a user had no way to know which names a cited lemma binds -
    /// the library records the trap in prose and the trap still caught the author.
    #[test]
    fn all_elim_renames_a_binder_the_term_would_be_captured_by() {
        let env = Env::nat();
        let text = "script 1\n\
goal: (forall m. forall n. m = m) -> (S(n) = S(n))\n\
steps:\n\
  intros\n\
  all_elim S(n)\n\
  all_elim n\n\
  assumption\n";
        let proved = run_script(&env, text).expect("the binder is renamed, not refused");
        assert_eq!(proved.steps(), 10, "the intro, two instantiations and the assumption");
    }
}

#[cfg(test)]
mod symmetry_named_tests {
    use super::*;

    /// Reversing an equation is five rules, and the bare step reverses every equation
    /// in the frame: a branch that assumed two pays for the one the proof is not about.
    /// The named step reverses the one it names.
    #[test]
    fn symmetry_can_name_the_equation_it_reverses() {
        let env = Env::nat();
        let named = "script 1\n\
goal: (a = b) -> (c = d) -> (b = a)\n\
steps:\n\
  intros\n\
  symmetry (a = b)\n\
  assumption\n";
        let proved = run_script(&env, named).expect("the named equation reverses");
        assert_eq!(proved.steps(), 8, "two intros, one reversal and the assumption");

        let unnamed = "script 1\n\
goal: (a = b) -> (c = d) -> (b = a)\n\
steps:\n\
  intros\n\
  symmetry\n\
  assumption\n";
        let proved = run_script(&env, unnamed).expect("both equations reverse");
        assert_eq!(proved.steps(), 13, "the second reversal is five more rules");
    }

    /// A statement that is not in the frame and a statement that has no reverse are
    /// different refusals, and the two repairs are different scripts.
    #[test]
    fn a_named_symmetry_says_which_of_the_two_failures_it_hit() {
        let env = Env::nat();
        let absent = "script 1\ngoal: (a = b) -> (b = a)\nsteps:\n  intros\n  symmetry (2 = 3)\n";
        let err = run_script(&env, absent).expect_err("the statement is not in the frame");
        assert!(err.contains("no hypothesis is 2 = 3"), "{err}");
        assert!(err.contains("the frame holds a = b"), "{err}");

        let not_equation = "script 1\ngoal: (a = b) -> ((a = b) -> (b = a)) -> (b = a)\nsteps:\n  intros\n  symmetry (a = b -> b = a)\n";
        let err = run_script(&env, not_equation).expect_err("an arrow has no reverse");
        assert!(err.contains("is not an equation, so it has no reverse"), "{err}");
    }
}

#[cfg(test)]
mod imp_elim_named_tests {
    use super::*;

    /// Two arrows into the same goal and one premise in the frame: the unnamed step
    /// spends the newest arrow, whose premise nobody states, and the named step spends
    /// the one the branch has a premise for. This is the whole of the defect - the
    /// frame is positional and the two arrows differ only by their premises.
    #[test]
    fn imp_elim_can_name_the_arrow_it_spends() {
        let env = Env::nat();
        let named = "script 1\n\
goal: (1 = 1 -> 5 = 5) -> (2 = 2 -> 5 = 5) -> (1 = 1) -> (5 = 5)\n\
steps:\n\
  intros\n\
  imp_elim (1 = 1 -> 5 = 5)\n";
        let proved = run_script(&env, named).expect("the named arrow is the one with a premise");
        assert_eq!(proved.steps(), 6, "three intros, the arrow and the premise");

        let unnamed = "script 1\n\
goal: (1 = 1 -> 5 = 5) -> (2 = 2 -> 5 = 5) -> (1 = 1) -> (5 = 5)\n\
steps:\n\
  intros\n\
  imp_elim\n";
        let err = run_script(&env, unnamed)
            .expect_err("the newest arrow's premise is not in the frame");
        assert!(err.contains("no hypothesis states the arrow's premise"), "{err}");
    }

    /// THE PREMISE IS THE ARROW'S PREMISE UP TO THE POLYNOMIAL NORMAL FORM.
    ///
    /// The frame carries `(x + a) + c = (b + a) + c` and the arrow's premise is
    /// `x + (a + c) = b + (a + c)`: one equation in two associations. The step used to
    /// refuse it with "no hypothesis states the arrow's premise", which reads as a
    /// missing hypothesis and is a missing rearrangement - measured as the first of the
    /// six tactic defects of 2026-12-20. The exact spelling still takes the direct path,
    /// so a script that already matched keeps its cost.
    #[test]
    fn imp_elim_reads_a_premise_that_is_the_same_polynomial_rearranged() {
        let env = Env::nat();
        let rearranged = "script 1\n\
goal: forall x. forall a. forall b. forall c. ((x + a) + c = (b + a) + c) -> \
((x + (a + c) = b + (a + c)) -> (x = b)) -> (x = b)\n\
steps:\n\
  intros\n\
  imp_elim ((x + (a + c) = b + (a + c)) -> (x = b))\n";
        let proved = run_script(&env, rearranged).expect("the rearranged premise is the same equation");
        assert_eq!(proved.steps(), 9, "three intros, the arrow and the premise");

        // And the same script with the premise in the frame's own association, which is
        // the path that was already there and must not move.
        let exact = "script 1\n\
goal: forall x. forall a. forall b. forall c. (x + (a + c) = b + (a + c)) -> \
((x + (a + c) = b + (a + c)) -> (x = b)) -> (x = b)\n\
steps:\n\
  intros\n\
  imp_elim ((x + (a + c) = b + (a + c)) -> (x = b))\n";
        let proved = run_script(&env, exact).expect("the exact premise still closes");
        assert_eq!(proved.steps(), 9, "the exact spelling costs what it cost");
    }

    /// A statement in the frame that is the wrong shape is a different refusal from a
    /// statement that is not in the frame at all, and the two repairs are different
    /// scripts.
    #[test]
    fn a_named_imp_elim_says_which_of_the_two_failures_it_hit() {
        let env = Env::nat();
        let wrong_shape = "script 1\ngoal: (1 = 1) -> (5 = 5)\nsteps:\n  intros\n  imp_elim (1 = 1)\n";
        let err = run_script(&env, wrong_shape).expect_err("an equation is not an arrow");
        assert!(err.contains("that hypothesis is in the frame"), "{err}");

        let absent = "script 1\ngoal: (1 = 1) -> (5 = 5)\nsteps:\n  intros\n  imp_elim (2 = 2)\n";
        let err = run_script(&env, absent).expect_err("the statement is not in the frame");
        assert!(err.contains("no hypothesis is 2 = 2"), "{err}");
        assert!(err.contains("the frame holds 1 = 1"), "{err}");
    }
}

#[cfg(test)]
mod no_confusion_injectivity_tests {
    use super::*;

    /// The half of `nat_no_confusion` the vocabulary did not have: two sides of the
    /// same constructor give the argument equations, so `S(a) = S(b)` gives `a = b`.
    /// The rule could do it for a day before any step could ask for it.
    #[test]
    fn the_argument_equation_closes_a_goal_that_states_it() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall a. forall b. (S(a) = S(b)) -> (a = b)\nsteps:\n  intros\n  no_confusion\n";
        let thm = run_script(&env, text).expect("the argument equation is the goal");
        assert_eq!(thm.steps(), 9, "{:?}", thm.measure_line());
    }

    /// The step closes the goal it states and nothing else. When the goal is a
    /// different equation the step refuses and names what it derived: hypotheses
    /// carry no names here, so a derived equation cannot be put in the frame for a
    /// later step, and acting without saying so is the failure this refuses.
    #[test]
    fn a_goal_that_is_not_the_argument_equation_is_refused_and_says_what_it_derived() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall a. forall b. (S(a) = S(b)) -> (b = a)\nsteps:\n  intros\n  no_confusion\n";
        let err = run_script(&env, text).expect_err("the goal is not the equation derived");
        assert!(err.contains("cannot be named in this surface"), "{err}");
        assert!(err.contains("which is not the goal"), "{err}");
    }

    /// An equation that is not between two constructors is not this rule's business,
    /// and the refusal says so.
    #[test]
    fn an_equation_that_is_not_between_constructors_is_refused() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall a. forall b. (a + 0 = b) -> (a = b)\nsteps:\n  intros\n  no_confusion\n";
        let err = run_script(&env, text).expect_err("no constructor heads to read");
        assert!(err.contains("no hypothesis is an equation between two different constructors"), "{err}");
    }
}

#[cfg(test)]
mod elim_tests {
    use super::*;

    /// The step the two words are halves of: `cite` a law, instantiate it at the
    /// terms the proof wrote, spend its premise from the frame, and close. The same
    /// proof written with the two words it replaces is beside it.
    ///
    /// The one-word spelling costs nine rules less over three binders, because the
    /// instance never goes into the frame and never comes back out of it: `all_elim`
    /// pays `imp_intro` and `imp_elim` around every instantiation, and the peel pays
    /// nothing.
    #[test]
    fn elim_closes_what_all_elim_then_imp_elim_closes_and_costs_less() {
        let env = Env::nat();
        let goal = "forall a. forall x. forall b. (a + x = a + b) -> (x = b)";
        let one = format!(
            "script 1\ngoal: {goal}\nsteps:\n  intros\n  cite 171_cancel_common_summand\n  elim a x b\n"
        );
        let two = format!(
            "script 1\ngoal: {goal}\nsteps:\n  intros\n  cite 171_cancel_common_summand\n  all_elim a\n  all_elim x\n  all_elim b\n  imp_elim\n"
        );
        let one = run_script(&env, &one).expect("the one-word spelling closes");
        let two = run_script(&env, &two).expect("the two-word spelling closes");
        assert_eq!(one.concl(), two.concl(), "both prove the same statement");
        assert_eq!(one.steps(), 13, "four intros, the citation, three binders and the arrow");
        assert_eq!(two.steps(), 22, "the same proof with the instance in the frame");
    }

    /// The frame is positional and carries no names, so a step that means a
    /// particular hypothesis writes it - the handle `carry` and `imp_elim` take.
    /// Here the newest hypothesis is the commutative law, which does not reach this
    /// goal, and the named step peels the one that does.
    #[test]
    fn elim_can_name_the_hypothesis_it_peels() {
        let env = Env::nat();
        let goal = "forall a. forall x. forall b. (a + x = a + b) -> (x = b)";
        let text = format!(
            "script 1\ngoal: {goal}\nsteps:\n  intros\n  cite 171_cancel_common_summand\n  cite 01_comm_add\n  elim ({goal}) a x b\n"
        );
        let proved = run_script(&env, &text).expect("the named hypothesis is the one peeled");
        assert_eq!(
            proved.concl(),
            &crate::script::parse_goal(goal).expect("the goal parses"),
            "the named step proves the goal"
        );
        assert_eq!(proved.steps(), 16, "four intros, two citations and the peel");
    }

    /// The premise has to be in the frame. A law whose premise nothing states is
    /// refused, and the refusal carries the reason the peel gave rather than only
    /// saying that no hypothesis reached the goal.
    #[test]
    fn elim_refuses_when_the_premise_is_not_in_the_frame() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall x. forall b. x = b\nsteps:\n  intros\n  cite 171_cancel_common_summand\n  elim a x b\n";
        let err = run_script(&env, text).expect_err("the premise is not in the frame");
        assert!(err.contains("no hypothesis states the arrow's premise"), "{err}");
    }

    /// A binder the goal never names needs its term written, and the step refuses
    /// rather than guessing one. The same goal closes when the terms are there.
    #[test]
    fn elim_refuses_a_binder_the_goal_does_not_fix_and_the_terms_do() {
        let env = Env::nat();
        let bare = "script 1\ngoal: forall a. forall b. b + a = a + b\nsteps:\n  intros\n  cite 01_comm_add\n  elim\n";
        let err = run_script(&env, bare).expect_err("the binder has no term");
        assert!(err.contains("the binder `p` has no term"), "{err}");

        let written = "script 1\ngoal: forall a. forall b. b + a = a + b\nsteps:\n  intros\n  cite 01_comm_add\n  elim b a\n";
        let proved = run_script(&env, written).expect("the terms are written");
        assert_eq!(proved.steps(), 8, "two intros, the citation, two binders and the arrow");
    }
}

#[cfg(test)]
mod imp_elim_instance_tests {
    use super::*;

    /// A step after the one that closed the goal is refused with the line that closed it.
    ///
    /// `assumption` here produces the goal itself, so the branch is proved and the
    /// `false_elim` after it has nothing to close. The refusal used to say only that the
    /// goal was closed, which points a reader at the last line they wrote - and the line
    /// that finished the branch is the one before it.
    #[test]
    fn a_step_after_the_close_names_the_step_that_closed_it() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall a. forall b. (a = a) -> ((a = a) \\/ (b = b))\n\
steps:\n\
  intros\n\
  left\n\
  assumption\n\
  false_elim\n";
        let err = run_script(&env, text).expect_err("a step after the close is refused");
        assert!(err.contains("step 4 (`false_elim`)"), "{err}");
        assert!(err.contains("closed by step 3 (`assumption`)"), "{err}");
    }

    /// The refusal names the word that spends a curried arrow.
    ///
    /// `A -> (B -> C)` with `C` the goal is the shape a citation with two premises
    /// leaves, and `imp_elim` cannot chain it: its consequent is another arrow, so it is
    /// not the goal and this step refuses. The refusal used to name only the longer
    /// repair - a `have` of the tail arrow - and `elim` is the word that spends the pair
    /// in one step, which is what a reader of the message needs first.
    #[test]
    fn the_refusal_names_elim_for_a_curried_arrow() {
        let env = Env::nat();
        let eq = Prop::Eq(Term::lit(0), Term::lit(0));
        let goal = Prop::Eq(Term::add(Term::lit(0), Term::lit(0)), Term::lit(0));
        let arrow = Prop::Imp(
            Box::new(eq.clone()),
            Box::new(Prop::Imp(Box::new(eq.clone()), Box::new(goal.clone()))),
        );
        let steps = vec![crate::source::Tactic::ImpElim(None)];
        let err = run_steps(
            &env,
            &goal,
            &steps,
            &[eq, arrow],
            &std::collections::BTreeSet::new(),
            &mut |_, _, _| {},
            &mut |_, _, _, _| {},
        )
        .expect_err("a curried arrow is not an arrow into the goal");
        assert!(err.message().contains("consequent is another arrow"), "{err}");
        assert!(err.message().contains("`elim` spends the pair"), "{err}");
    }

    /// The composition `imp_elim` gained: an arrow whose consequent is a universal,
    /// the goal one of its instances. Modus ponens hands back the universal and
    /// `all_elim` instantiates it at the term the goal fixes, so the step concludes an
    /// instance of what the arrow says and nothing else.
    fn frame() -> (Prop, Prop) {
        let premise = Prop::Eq(Term::add(Term::lit(0), Term::lit(0)), Term::lit(0));
        let consequent = Prop::All(intern("k"),
            Box::new(Prop::Eq(
                Term::add(Term::var("k"), Term::lit(0)),
                Term::var("k"),
            )),
        );
        let arrow = Prop::Imp(Box::new(premise.clone()), Box::new(consequent));
        (premise, arrow)
    }

    #[test]
    fn a_goal_that_is_an_instance_of_the_consequent_closes() {
        let env = Env::nat();
        let (premise, arrow) = frame();
        // `forall k. k + 0 = k` at k = 0 is `0 + 0 = 0`.
        let goal = Prop::Eq(Term::add(Term::lit(0), Term::lit(0)), Term::lit(0));
        let steps = vec![crate::source::Tactic::ImpElim(None)];
        let proved = run_steps(
            &env,
            &goal,
            &steps,
            &[premise, arrow],
            &std::collections::BTreeSet::new(),
            &mut |_, _, _| {},
            &mut |_, _, _, _| {},
        )
        .expect("the instance is the goal");
        assert_eq!(proved.concl(), &goal);
    }

    /// The binder collision: the arrow's consequent binds `k`, and its premise has
    /// an `exists k.` of its own. The occurrences of `k` inside that inner binder are
    /// the inner one's, so the outer hole cannot occur there - the match must read
    /// them literally rather than refuse the whole arrow. This is the frame the
    /// division proof builds: `(exists k. S(a) + k = S(a)) -> (all k. exists q. ...)`.
    #[test]
    fn a_binder_of_the_same_name_does_not_stop_the_match() {
        let env = Env::nat();
        let premise = Prop::Exists(intern("k"),
            Box::new(Prop::Eq(Term::var("k"), Term::var("k"))),
        );
        let consequent = Prop::All(intern("k"),
            Box::new(Prop::Exists(intern("q"),
                Box::new(Prop::Eq(Term::var("q"), Term::var("q"))),
            )),
        );
        let arrow = Prop::Imp(Box::new(premise.clone()), Box::new(consequent));
        let goal = Prop::Exists(intern("q"),
            Box::new(Prop::Eq(Term::var("q"), Term::var("q"))),
        );
        let steps = vec![crate::source::Tactic::ImpElim(None)];
        let proved = run_steps(
            &env,
            &goal,
            &steps,
            &[premise, arrow],
            &std::collections::BTreeSet::new(),
            &mut |_, _, _| {},
            &mut |_, _, _, _| {},
        )
        .expect("the consequent at k is the goal");
        assert_eq!(proved.concl(), &goal);
    }

    #[test]
    fn a_goal_that_is_not_an_instance_is_refused() {
        let env = Env::nat();
        let (premise, arrow) = frame();
        // `1 + 0 = 0` is not `k + 0 = k` at any k.
        let goal = Prop::Eq(Term::add(Term::lit(1), Term::lit(0)), Term::lit(0));
        let steps = vec![crate::source::Tactic::ImpElim(None)];
        let err = run_steps(
            &env,
            &goal,
            &steps,
            &[premise, arrow],
            &std::collections::BTreeSet::new(),
            &mut |_, _, _| {},
            &mut |_, _, _, _| {},
        )
        .expect_err("no instantiation makes this the goal");
        assert!(err.message().contains("no hypothesis is an arrow into the goal"), "{err}");
    }

    /// A consequent that is the goal under another binder name IS the goal: the step
    /// spends the arrow, and the theorem it hands back says what the script stated.
    ///
    /// The pair is the one the library met: the goal writes the inner existential at
    /// `q` and the hypothesis writes it at `r`, one letter apart, and the step used to
    /// refuse it as "no hypothesis is an arrow into the goal". The same script at `q`
    /// is the same proof at the same cost, which is what says the name is not part of
    /// the statement.
    #[test]
    fn imp_elim_matches_a_consequent_under_another_binder_name() {
        let env = Env::nat();
        let text = "script 1\n\
goal: (exists q. q = 2) -> ((exists q. q = 2) -> ((exists r. r = 2) -> False)) -> \
((exists q. q = 2) -> False)\n\
steps:\n\
  intro\n\
  intro\n\
  imp_elim\n";
        let parsed = crate::script::parse_text(text).expect("the pair parses");
        let proved = run_script(&env, text).expect("the consequent is the goal at `r`");
        assert_eq!(proved.concl(), &parsed.goal, "the theorem says what the script stated");
        let same = text.replace("exists r. r = 2", "exists q. q = 2");
        let proved_at_q = run_script(&env, &same).expect("the same script at `q` closes");
        assert_eq!(proved_at_q.steps(), proved.steps(), "the name costs no step");
        // A consequent that is not the goal under any names is still refused, and the
        // refusal still lists the arrows the frame does hold.
        let wrong = "script 1\n\
goal: forall a. ((a = a) -> (a = S(a))) -> (a = a)\n\
steps:\n\
  intro\n\
  intro\n\
  imp_elim\n";
        let err = run_script(&env, wrong).expect_err("the consequent is not the goal");
        assert!(err.contains("no hypothesis is an arrow into the goal"), "{err}");
        assert!(err.contains("the arrows in the frame are"), "{err}");
        assert!(err.contains("gives"), "{err}");
    }
}

#[cfg(test)]
mod trace_tests {
    use super::*;

    /// The traced run reports the goal a step attacks and the goal it leaves, so a
    /// reader can tell a step that moved from a step that did not. The label used to
    /// be one line printed before the step, and a lane read `induction` as a silent
    /// no-op off it: the goal it printed was the one the step was about to attack.
    #[test]
    fn the_trace_reports_what_a_step_attacks_and_what_it_leaves() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall a. forall k. exists q. exists r. (a = q*S(k) + r)\nsteps:\n  induction\n  intros\n  carry\n";
        let mut before: Vec<String> = Vec::new();
        let mut after: Vec<(String, bool)> = Vec::new();
        let mut on_goal = |_: usize, goal: &Prop, _: &[Prop]| before.push(crate::show::show(goal));
        let mut on_after = |_: usize, goal: &Prop, _: &[Prop], closed: bool| {
            after.push((crate::show::show(goal), closed));
        };
        let _ = run_script_traced(&env, text, &mut on_goal, &mut on_after);
        assert_eq!(before.len(), 3, "one attack per step: {before:?}");
        assert_eq!(after.len(), 3, "one report per step: {after:?}");
        // `induction` moves: it strips the binder it inducts on.
        assert_ne!(before[0], after[0].0, "induction left the goal unchanged");
        assert!(after[0].0.starts_with("forall k."), "{}", after[0].0);
        // `carry` does not: the goal and the hypotheses are the same object after it.
        assert_eq!(before[2], after[2].0, "carry changed the goal");
        assert!(!after[2].1, "carry does not close the goal");
    }
}

#[cfg(test)]
mod cite_into_frame_tests {
    use super::*;

    /// `cite` puts a library entry's statement in the frame, and the steps after it
    /// treat it as any other hypothesis: `all_elim` instantiates it at a term and
    /// `assumption` spends the instance. The statement is discharged, not assumed,
    /// so the theorem the script builds carries nothing open.
    #[test]
    fn a_citation_goes_into_the_frame_and_the_steps_after_it_spend_it() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall a. forall b. (exists k. a + k = b) \\/ (exists k. b + k = a)\nsteps:\n  cite le_total\n  all_elim a\n  all_elim b\n  assumption\n";
        let thm = run_script(&env, text).expect("the citation supplies the goal");
        assert!(thm.hyps().is_empty(), "the citation is discharged, not assumed");
        assert_eq!(thm.aux_vars(), 0, "a citation introduces no binder");
        // One rule for the citation itself: the entry keeps its own 86 steps where it
        // lives, which is what makes citing cheaper than re-deriving.
        assert_eq!(
            thm.rule_uses().iter().find(|(rule, _)| *rule == "cite").map(|(_, n)| *n),
            Some(1),
            "{:?}",
            thm.rule_uses()
        );
        let entry = run_script(&env, &crate::library::script("le_total").unwrap()).unwrap();
        assert!(entry.steps() > 80, "the entry's own number is untouched: {}", entry.steps());
    }

    /// A citation that spends a frame premise carries that premise in its `hyps`.
    ///
    /// `exact_law` spends each premise the cited statement needs with `imp_elim`, which
    /// keeps the premise, and the theorem that came out of it used to be thrown away in
    /// favour of one built with `Vec::new()`. The final theorem of a script still came
    /// out right, because the enclosing `imp_intro` discharges what it introduced, so
    /// nothing failed loudly - but the step's own theorem claimed its conclusion held
    /// from nothing. `closes` cannot see a hypothesis a citation dropped, and neither
    /// can `all_intro`'s escape check.
    #[test]
    fn a_citation_that_spends_a_premise_carries_it() {
        let env = Env::nat();
        let a = Prop::Eq(Term::lit(8), Term::lit(9));
        let cited = imp_intro(&env, &a, &assume(&env, &a).expect("the premise is assumed"))
            .expect("the arrow is introduced");
        assert!(cited.hyps().is_empty(), "the cited law itself is closed");
        let thm = cite(&env, &cited, &a, std::slice::from_ref(&a), "a_law")
            .expect("the citation spends the hypothesis");
        assert_eq!(thm.concl(), &a, "the citation concludes the goal");
        assert_eq!(thm.hyps(), std::slice::from_ref(&a), "the premise it spent is still its hypothesis");
        assert_eq!(thm.steps(), 1, "and it still costs the citation's one step");
    }

    /// A name the library does not have is refused, and the refusal names the word
    /// and the name the script wrote.
    #[test]
    fn a_citation_of_nothing_is_refused() {
        let env = Env::nat();
        let text = "script 1\ngoal: forall a. a = a\nsteps:\n  cite no_such_law\n";
        let err = run_script(&env, text).expect_err("a name that does not resolve is a refusal");
        assert!(err.contains("`cite no_such_law`"), "{err}");
        assert!(err.contains("no entry"), "{err}");
    }
}

#[cfg(test)]
mod citation_tests {
    use super::*;

    /// A citation closes the goal at the substitution the goal fixes, and the two ways
    /// it can go wrong say which statement they saw.
    #[test]
    fn a_citation_closes_a_goal_and_refuses_when_it_would_prove_another() {
        let env = Env::nat();
        let cited = "script 1\ngoal: forall p. forall q. forall r. forall s. p = q -> r = s -> p + r = q + s\nsteps:\n  intros\n  exact_law add_congruence\n";
        let thm = run_script(&env, cited).expect("the citation closes the goal");
        assert_eq!(
            crate::show::show(thm.concl()),
            "forall p. forall q. forall r. forall s. (p = q -> (r = s -> add(p, r) = add(q, s)))"
        );

        // The name is the thing that has to resolve, and the error has to carry it.
        let missing = "script 1\ngoal: forall a. forall b. a + b = b + a\nsteps:\n  intros\n  exact_law no_such_entry\n";
        let err = run_script(&env, missing).expect_err("a name that does not resolve is a refusal");
        assert!(err.contains("no entry `no_such_entry`"), "{err}");

        // A statement that is not the goal at any substitution is refused, and the
        // error carries both statements.
        let off = "script 1\ngoal: forall a. forall b. b + a = a + b + 1\nsteps:\n  intros\n  exact_law 01_comm_add\n";
        let err = run_script(&env, off).expect_err("a statement that is not the goal is a refusal");
        assert!(err.contains("states") && err.contains("not that statement"), "{err}");
    }

    /// A citation costs one step and no binder, and the entry it cites keeps its own
    /// number on its own entry.
    ///
    /// The `eq_add` pair is the fixture: 35 steps and 4 aux vars as an entry, and the
    /// same statement by citation is the intros plus one step. Without this the next
    /// person will read the cited proof's steps into the citing one - which is what this
    /// did first - and the library goes back to costing more than it saves. The fixture
    /// was `add_congruence` until that entry became a citation of `eq_add`; a fixture
    /// that cites another entry cannot say what a hand-written entry costs.
    #[test]
    fn a_citation_costs_one_step_and_no_binder() {
        let env = Env::nat();
        let entry_text =
            crate::library::script("eq_add").expect("the entry is in the library");
        let entry = run_script(&env, &entry_text).expect("the entry proves");
        assert_eq!((entry.steps(), entry.aux_vars()), (35, 4), "the entry's own number");

        let cited = run_script(
            &env,
            "script 1\ngoal: forall p. forall q. forall r. forall s. p = q -> r = s -> p + r = q + s\nsteps:\n  intros\n  exact_law eq_add\n",
        )
        .expect("the citation proves");
        let rederived = run_script(
            &env,
            "script 1\ngoal: forall p. forall q. forall r. forall s. p = q -> r = s -> p + r = q + s\nsteps:\n  intros\n  rewrite p = q\n  rewrite r = s\n  identity\n",
        )
        .expect("the re-derivation proves");

        assert_eq!(cited.concl(), rederived.concl(), "the same statement both ways");
        assert_eq!(cited.aux_vars(), rederived.aux_vars(), "a citation introduces no binder");
        assert_eq!(cited.steps(), 7, "six intros and the citation, and nothing of the entry's");
        assert_eq!(cited.steps() + 28, rederived.steps(), "the library saves the difference");

        // A citation on its own, with no binder to open first: one step, no aux var.
        let bare = run_script(
            &env,
            "script 1\ngoal: b + a = a + b\nsteps:\n  exact_law 01_comm_add\n",
        )
        .expect("the bare citation proves");
        assert_eq!((bare.steps(), bare.aux_vars()), (1, 0), "a citation is one step");

        let again = run_script(&env, &entry_text).expect("the entry still proves");
        assert_eq!((again.steps(), again.aux_vars()), (35, 4), "the entry's number did not move");
    }

    /// `subst` replaces every occurrence in one step, which is the thing `rewrite`
    /// cannot do: `rewrite` reaches one occurrence per side per step and its
    /// polynomial fallback tries the reverse orientation, so substituting `a := b + j`
    /// across a goal that mentions `a` three times does not converge.
    ///
    /// The parallelogram bound is the measured case. Five `rewrite` steps and
    /// `identity` refuse, with the two sides one term apart; `subst` closes the same
    /// statement in ten kernel steps.
    #[test]
    fn subst_replaces_every_occurrence_in_one_step() {
        let env = Env::nat();
        let bound = "script 1\ngoal: forall a. forall b. forall j. (b + j = a) -> (3*(a*a + b*b) <= 3*(a*a) + 3*(a*b) (witness k))\nsteps:\n  intros\n  subst a = b + j\n  exists (3*(b*j))\n  identity\n";
        let proved = run_script(&env, bound).expect("the bound proves");
        assert_eq!(proved.steps(), 10, "four intros, the substitution, the witness and the decision");

        // The one-occurrence route closes too, and at 112 steps: five rewrites
        // each spend a side, and the identity that ends it now reads the frame.
        // It is kept as a measurement of what the route costs, not as a second
        // way to write the proof.
        let rewritten = "script 1\ngoal: forall a. forall b. forall j. (b + j = a) -> (3*(a*a + b*b) <= 3*(a*a) + 3*(a*b) (witness k))\nsteps:\n  intros\n  exists (3*(b*j))\n  rewrite left b + j = a\n  rewrite left b + j = a\n  rewrite left b + j = a\n  rewrite right b + j = a\n  rewrite right b + j = a\n  identity\n";
        let rewritten = run_script(&env, rewritten).expect("the one-occurrence route closes");
        assert_eq!(rewritten.steps(), 112, "five rewrites and a decision that reads the frame");

        // The equation is read from the frame in its own orientation too, and the
        // substitution still runs one way: `a` becomes `b + j` and never back.
        let flipped = "script 1\ngoal: forall a. forall b. forall j. (b + j = a) -> (a + a = (b + j) + (b + j))\nsteps:\n  intros\n  subst a = b + j\n  rfl\n";
        assert!(run_script(&env, flipped).is_ok(), "the frame's orientation is found");
    }

    /// A substitution the step cannot make refuses instead of reporting a step that
    /// changed nothing: one captured by a binder, and one whose equation is not in the
    /// goal.
    #[test]
    fn subst_refuses_what_it_cannot_do() {
        let env = Env::nat();
        let capture = "script 1\ngoal: forall a. forall b. forall j. (a = b + j) -> (exists j. a = b + j)\nsteps:\n  intros\n  subst a = b + j\n  exists j\n  identity\n";
        let err = run_script(&env, capture).expect_err("a captured substitution refuses");
        assert!(err.contains("captured"), "{err}");

        let missing = "script 1\ngoal: forall a. forall b. forall c. (a = b) -> (c = c)\nsteps:\n  intros\n  subst a = b\n  rfl\n";
        let err = run_script(&env, missing).expect_err("an equation that does not occur refuses");
        assert!(err.contains("does not occur"), "{err}");
    }
}

#[cfg(test)]
mod nat_lt_dec_tests {
    use super::*;

    /// The rule says `a < b \/ not (a < b)`, and the statement is the one thing
    /// that can be written down wrongly: a decision on `le` written as a decision
    /// on `lt` would conclude `a <= b \/ not (a <= b)`, which is a different
    /// theorem, and a rule that concluded it would be this rule with the wrong
    /// order in it. So the conclusion is compared, not the success.
    #[test]
    fn the_rule_concludes_the_disjunction_it_names() {
        let env = Env::nat();
        let lt = Prop::Exists(intern("k"),
            Box::new(Prop::Eq(
                Term::add(Term::lit(3), Term::succ(Term::var("k"))),
                Term::lit(5),
            )),
        );
        let proved = nat_lt_dec(&env, &Term::lit(3), &Term::lit(5)).expect("the rule applies");
        assert_eq!(
            proved.concl(),
            &Prop::Or(Box::new(lt.clone()), Box::new(Prop::Imp(Box::new(lt), Box::new(Prop::False))))
        );
        assert_eq!(proved.steps(), 1);
        assert!(proved.hyps().is_empty());
    }

    /// A script that spends the decision: `lt_dec` puts the disjunction in the
    /// frame and `assumption` reads it back, which is the whole use of the step.
    /// Four rules: the citation, the arrow that discharges it, the arrow's
    /// application, and the assumption the frame supplied.
    #[test]
    fn a_script_that_decides_the_order_closes() {
        let env = Env::nat();
        let text = "script 1\n\
goal: (exists k. 3 + S(k) = 5) \\/ ((exists k. 3 + S(k) = 5) -> False)\n\
steps:\n\
  lt_dec 3 5\n\
  assumption\n";
        let proved = run_script(&env, text).expect("the decision closes the disjunction");
        assert_eq!(proved.steps(), 4);
        assert_eq!(proved.hyps().len(), 0);
        let uses = proved.rule_uses();
        assert!(
            uses.iter().any(|(rule, n)| *rule == "nat_lt_dec" && *n == 1),
            "the decision is one rule of the four: {uses:?}"
        );
    }
}

#[cfg(test)]
mod norm_tests {
    use super::*;

    /// The case two lanes could not close: a hypothesis of the form `X + 0 = Y`
    /// against the goal `X = Y`. The step adds the reduced equation to the frame
    /// and `assumption` spends it; the original hypothesis stays, which is why the
    /// count carries the `assume` and the two arrows the discharge costs.
    #[test]
    fn a_hypothesis_reduced_by_a_definition_reaches_the_goal() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall a. S(a) + 0 = 1 -> S(a) = 1\n\
steps:\n\
  intros\n\
  norm\n\
  assumption\n";
        let proved = run_script(&env, text).expect("the reduced hypothesis is the goal");
        assert_eq!(proved.steps(), 8);
        assert!(proved.hyps().is_empty());
    }

    /// A false goal is not made true by reducing it: `S(a) + 0 = S(a) + 1` becomes
    /// `S(a) = S(a) + 1`, and `identity` refuses that. This is the test that keeps
    /// `norm` from being a step that closes what it likes.
    #[test]
    fn a_false_goal_survives_the_reduction_and_is_refused() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall a. S(a) + 0 = S(a) + 1\n\
steps:\n\
  intros\n\
  norm\n\
  identity\n";
        let err = run_script(&env, text).expect_err("the two sides are not one polynomial");
        assert!(err.contains("not one polynomial"), "{err}");
    }

    /// A goal that reduces to a reflexive equation: `a + 0 = a` becomes `a = a`,
    /// and the proof of that is carried back along the two definitional equations.
    #[test]
    fn a_goal_reduced_to_a_reflexive_equation_closes() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall a. a + 0 = a\n\
steps:\n\
  intros\n\
  norm\n\
  identity\n";
        let proved = run_script(&env, text).expect("the reduced goal is reflexive");
        assert_eq!(proved.steps(), 4);
        assert!(proved.hyps().is_empty());
    }
}

#[cfg(test)]
mod cases_branch_tests {
    use super::*;

    fn trace_branches(steps: &str) -> Vec<(Prop, Vec<Prop>)> {
        let text = format!("script 1\ngoal: forall m. (m = m) -> exists k. k = 1\nsteps:\n{steps}");
        let env = Env::nat();
        let mut trace = Vec::new();
        let proved = run_script_traced(
            &env,
            &text,
            &mut |_, goal, hyps| trace.push((goal.clone(), hyps.to_vec())),
            &mut |_, _, _, _| {},
        ).expect("the script closes both Nat branches");
        assert!(proved.hyps().is_empty());
        trace
    }

    fn eq_self(term: Term) -> Prop {
        Prop::Eq(term.clone(), term)
    }

    fn existential_goal() -> Prop {
        Prop::Exists(intern("k"), Box::new(Prop::Eq(Term::var("k"), Term::Lit(1))))
    }

    #[test]
    fn cases_successor_exposes_the_induction_hypothesis() {
        let trace = trace_branches("  intro m\n  intro h\n  cases m\n  exists 1\n  identity\n  intros\n  exists 1\n  identity\n");
        let body = existential_goal();
        let ih = Prop::Imp(Box::new(eq_self(Term::var("m"))), Box::new(body.clone()));
        let succ_hyp = eq_self(Term::succ(Term::var("m")));
        let succ = Prop::Imp(Box::new(succ_hyp.clone()), Box::new(body.clone()));
        assert_eq!(trace[3], (body.clone(), vec![eq_self(Term::Lit(0))]));
        assert_eq!(trace[5], (Prop::All(intern("m"), Box::new(Prop::Imp(Box::new(ih.clone()), Box::new(succ)))), Vec::new()));
        assert_eq!(trace[6], (body, vec![ih, succ_hyp]));
    }

    #[test]
    fn split_has_matching_branch_goals_without_an_induction_hypothesis() {
        let trace = trace_branches("  intro m\n  intro h\n  split m\n  exists 1\n  identity\n  exists 1\n  identity\n");
        let body = existential_goal();
        assert_eq!(trace[3], (body.clone(), vec![eq_self(Term::Lit(0))]));
        assert_eq!(trace[5], (body, vec![eq_self(Term::succ(Term::var("m")))]));
    }

    /// A script whose every branch closes, and which was rejected before this fix:
    /// the successor branch's frame carried `S(a) + S(k) = 1`, an assumption
    /// mentioning the variable being split on, so neither `induction_on` nor the
    /// `all_intro` above it would take the step. The assumption is a premise of the
    /// branch's own goal, so it belongs in the frame only through `intros`.
    ///
    /// The count is pinned because the fix made five library proofs cheaper: the
    /// frame no longer carries a hypothesis the goal already asks for.
    #[test]
    fn a_split_whose_branches_all_close_is_not_refused() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall a. forall k. S(a) + k = 1 -> S(a) = 1\n\
steps:\n\
  intros\n\
  cases k\n\
  norm\n\
  assumption\n\
  intros\n\
  norm\n\
  no_confusion\n";
        let proved = run_script(&env, text).expect("both branches close");
        assert_eq!(proved.steps(), 26);
        assert!(proved.hyps().is_empty());
    }
}

#[cfg(test)]
mod opaque_atom_tests {
    use super::*;

    /// An uninterpreted predicate is an atom: it may be a hypothesis, it may be a
    /// goal, and no rule closes it from nothing. The first half is what makes a
    /// surface theory writable; the second is what stops the atom being a rule.
    #[test]
    fn an_opaque_predicate_closes_only_when_it_is_a_hypothesis() {
        let env = Env::nat();
        let proved = run_script(
            &env,
            "script 1\ngoal: forall x. R(x) -> R(x)\nsteps:\n  intros\n  assumption\n",
        )
        .expect("an opaque predicate may be a hypothesis and a goal");
        assert!(proved.hyps().is_empty());
        assert_eq!(proved.steps(), 3);

        let err = run_script(&env, "script 1\ngoal: R(0)\nsteps:\n  identity\n")
            .expect_err("nothing produces an opaque predicate");
        assert!(err.contains("the goal is not an equation"), "{err}");

        // And the kernel's own door, not the tactic's: `assume` may carry the atom,
        // and a rule may not conclude one the theorem does not already assume. This
        // is the assertion that fails if the name check goes back to accepting an
        // opaque conclusion, which it did for as long as the condition was written
        // in the comment and not in the walk.
        let atom = Prop::Call(intern("R"), vec![Term::lit(0)]);
        assert!(assume(&env, &atom).is_ok(), "assume carries the atom");
        match conclude(&env, "identity", &[], &[], atom.clone()) {
            Err(Error::Refused(message)) => assert!(
                message.contains("uninterpreted predicate cannot be the conclusion"),
                "{message}"
            ),
            other => panic!("a rule must not conclude an opaque predicate: {other:?}"),
        }
    }

    /// An uninterpreted function is an atom to the term walk: it has the arity the
    /// table states and it reduces to nothing.
    #[test]
    fn an_opaque_function_is_a_term_and_does_not_reduce() {
        let env = Env::nat();
        let proved = run_script(
            &env,
            "script 1\ngoal: forall x. neg(x) = neg(x)\nsteps:\n  intros\n  identity\n",
        )
        .expect("`neg` is a term");
        assert_eq!(proved.steps(), 2);
        let one = Term::App(Box::new(Term::Name(intern("neg"))), vec![Term::Lit(0)]);
        assert!(env.check_term(&one).is_ok());
        let none = Term::App(Box::new(Term::Name(intern("neg"))), vec![]);
        assert!(env.check_term(&none).is_err());
    }
}

#[cfg(test)]
mod induction_rename_tests {
    use super::*;

    /// The binder collision the word renames for. `induction` builds the step's inner
    /// universal itself and used to write its variable as `m`; a property that binds
    /// `m` of its own - `forall n. forall m. n + m = m + n`, inducted on `n` - made
    /// that substitution capture, and the step was refused rather than renamed.
    ///
    /// The name that moves is `m`, and it moves to `m_1`: the first name absent from
    /// the property and from every identifier the script writes. The property's own
    /// binder does not move, and that is the other half of the claim - a rename that
    /// reached it would break the scripts that quote it, which is what the seven
    /// entries quoting an induction hypothesis are exposed to.
    ///
    /// The count is not pinned here: the tree this was written in has no compiler, and
    /// a number nobody measured is the thing this file refuses. The run that closes it
    /// should pin it.
    #[test]
    fn an_induction_whose_property_binds_the_smaller_name_closes() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall n. forall m. n + m = m + n\n\
steps:\n\
  induction\n\
  intros\n\
  identity\n";
        let mut after: Vec<(usize, String, Vec<String>)> = Vec::new();
        let proved = run_script_traced(
            &env,
            text,
            &mut |_, _, _| {},
            &mut |number, goal, hyps, _| {
                after.push((
                    number,
                    crate::show::show(goal),
                    hyps.iter().map(crate::show::show).collect(),
                ))
            },
        )
        .expect("the property binds `m`, and the word renames its own variable");
        let (_, goal, hyps) = after.first().expect("the first step is reported");
        assert!(
            hyps.iter().any(|h| h.starts_with("forall m_1.")),
            "the step's hypothesis names its variable `m_1`: {hyps:?}"
        );
        assert!(
            goal.starts_with("forall m. "),
            "the property's own binder must not move: {goal}"
        );
        assert!(proved.hyps().is_empty());
    }

    /// The other hardcoded name. `induction` also writes the witness of `m < n` as
    /// `k`, and `nat_strong_ind` refuses an existential whose binder is named like
    /// either variable it compares - so inducting on a variable called `k` refused on a
    /// statement that is well formed:
    ///
    ///     forall k. k + 0 = k
    ///     induction
    ///     identity
    ///
    ///     nat_strong_ind: the witness of `m < n` is named like the variable it compares
    ///
    /// The witness name now moves when it collides and stays `k` when it does not, which
    /// is what keeps the entries whose scripts quote `exists k.` in an induction
    /// hypothesis reading the same as before.
    #[test]
    fn an_induction_on_a_variable_named_like_the_witness_closes() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall k. k + 0 = k\n\
steps:\n\
  induction\n\
  identity\n";
        let proved = run_script(&env, text)
            .expect("the witness name moves, and the induction on `k` closes");
        assert!(proved.hyps().is_empty());
        assert_eq!(proved.steps(), 7);
    }

    /// `induction on <name>` inducts on a variable the frame already has, so it must not
    /// put that variable's binder back: after `intro p` the goal is the body at a free
    /// `p`, and the rule's conclusion is `all p. body`, so the script came out with two
    /// binders and was refused at the last line as "the theorem is not the goal" - on a
    /// script every step of which was accepted. Measured on `forall p. Le(0, p)` with
    /// `intro p; induction on p`: the steps proved `forall p. forall p. exists k. ...`.
    #[test]
    fn an_induction_on_a_variable_the_frame_has_does_not_bind_it_again() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. p = p\n\
steps:\n\
  intro p\n\
  induction on p\n\
  identity\n";
        let proved = run_script(&env, text)
            .expect("the binder `intro p` spent is not put back by `induction on p`");
        assert!(proved.hyps().is_empty());
    }

    /// The word still refuses where it has to, and the rename must not change that: a
    /// goal that is not a universal has no variable to induct on. This is the guard on
    /// the other side of the one above - that test pins that the rename happens, this
    /// one pins that `induction` did not become permissive.
    #[test]
    fn an_induction_on_a_goal_with_no_universal_is_refused() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall n. n = n\n\
steps:\n\
  intros\n\
  induction\n";
        let err = run_script(&env, text).expect_err("there is no variable to induct on");
        assert!(err.contains("there is no variable to induct on"), "{err}");
    }

    /// The frame the induction step leaves, read from the interpreter's own report.
    /// These scripts stop after the step on purpose: the claim is the hypothesis it
    /// built, and a run that is left open still reports the frame the step left.
    fn frame_after_the_induction(text: &str) -> Vec<Prop> {
        let env = Env::nat();
        let mut after: Vec<Vec<Prop>> = Vec::new();
        let _ = run_script_traced(
            &env,
            text,
            &mut |_, _, _| {},
            &mut |_, _, hyps, _| after.push(hyps.to_vec()),
        );
        after.pop().expect("the induction step is reported")
    }

    fn exists_sum_to(lhs: Term, rhs: Term) -> Prop {
        Prop::Exists(
            intern("k"),
            Box::new(Prop::Eq(Term::add(lhs, Term::var("k")), rhs)),
        )
    }

    /// The hypothesis `induction` builds: `all smaller. smaller < variable ->
    /// all variable. property`.
    fn induction_hypothesis(smaller: &str, variable: &str, property: Prop) -> Prop {
        Prop::All(
            intern(smaller),
            Box::new(Prop::Imp(
                Box::new(exists_sum_to(
                    Term::succ(Term::var(smaller)),
                    Term::var(variable),
                )),
                Box::new(Prop::All(intern(variable), Box::new(property))),
            )),
        )
    }

    /// The guard compares two names, and the first was written `m` whatever the
    /// induction variable was called. A variable that IS `m` made the substitution
    /// succeed trivially and built `m < m`, which is false, so the hypothesis was in
    /// the frame and could not be spent. Measured on `forall m. exists k. m + k = m`
    /// before the fix: the frame after `induction on m` was
    /// `all m. ((exists k. S(m) + k = m) -> ...)`.
    #[test]
    fn an_induction_on_a_variable_named_m_compares_two_different_names() {
        let text = "script 1\n\
goal: forall m. exists k. m + k = m\n\
steps:\n\
  induction on m\n";
        assert_eq!(
            frame_after_the_induction(text),
            vec![induction_hypothesis(
                "m_1",
                "m",
                exists_sum_to(Term::var("m"), Term::var("m")),
            )]
        );
    }

    /// The name it moves to is the first one the script does not spell. A script that
    /// already writes `m_1` gets `m_2`, and the guard still compares two names.
    #[test]
    fn the_fresh_name_skips_one_the_script_already_uses() {
        let text = "script 1\n\
goal: forall m_1. forall m. exists k. m + m_1 + k = m\n\
steps:\n\
  intro m_1\n\
  induction on m\n";
        assert_eq!(
            frame_after_the_induction(text),
            vec![induction_hypothesis(
                "m_2",
                "m",
                exists_sum_to(
                    Term::add(Term::var("m"), Term::var("m_1")),
                    Term::var("m"),
                ),
            )]
        );
    }

    /// A variable called `m_1` does not collide: `m` is free, so the guard stays `m`
    /// and every script that quotes an induction hypothesis written with `m` keeps
    /// reading the same statement.
    #[test]
    fn an_induction_on_a_variable_named_m_1_keeps_the_name_m() {
        let text = "script 1\n\
goal: forall m_1. exists k. m_1 + k = m_1\n\
steps:\n\
  induction on m_1\n";
        assert_eq!(
            frame_after_the_induction(text),
            vec![induction_hypothesis(
                "m",
                "m_1",
                exists_sum_to(Term::var("m_1"), Term::var("m_1")),
            )]
        );
    }
}

#[cfg(test)]
mod factor_rewrite_tests {
    use super::*;

    /// A factor of a product, rewritten by an equation about that factor. Before
    /// this the polynomial match read the product's normal form - a sum - and
    /// matched the factor as a SUM of the expansion, so `S(p)*S(q)` became
    /// `S(S(k)) + (q + p*q)`.
    #[test]
    fn a_factor_of_a_product_is_rewritten() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. forall q. forall k. S(p) = S(S(k)) -> S(p)*S(q) = S(S(k))*S(q)\n\
steps:\n\
  intros\n\
  rewrite S(p) = S(S(k))\n\
  identity\n";
        let proved = run_script(&env, text).expect("the factor is the hypothesis's own side");
        assert_eq!(proved.steps(), 19);
        assert!(proved.hyps().is_empty());
    }

    /// An equation about a SUM used on a product refuses at the step. Neither side
    /// of the hypothesis is a factor of the product, and there is no polynomial
    /// fallback on a product side, so there is nothing to rewrite - which is the
    /// answer, not a goal that fails later at composition.
    #[test]
    fn an_equation_about_a_sum_does_not_rewrite_a_factor() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. forall q. forall k. S(p) + S(q) = S(S(k)) -> S(p)*S(q) = S(p)*S(q)\n\
steps:\n\
  intros\n\
  rewrite S(p) + S(q) = S(S(k))\n";
        let err = run_script(&env, text).expect_err("neither side is a factor of the product");
        assert!(err.contains("neither side of the normalised hypothesis"), "{err}");
    }

    /// A `rewrite` that names a side and finds the term on the other one says where the
    /// term is. The refusal used to say that neither side matched, which is true of the
    /// side the step was told to look at and false of the goal, and the one word that
    /// differs was left for the reader to find.
    #[test]
    fn a_rewrite_that_names_the_wrong_side_says_which_side_has_the_term() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. forall q. forall r. S(q) = S(r) -> S(p) = S(q)\n\
steps:\n\
  intros\n\
  rewrite left S(q) = S(r)\n";
        let err = run_script(&env, text).expect_err("the term is on the right");
        assert!(err.contains("`rewrite left`"), "{err}");
        assert!(err.contains("is on the right side"), "{err}");
        assert!(err.contains("write `rewrite right"), "{err}");
    }

    /// The other half of the same refusal: the term is on neither side, and the message
    /// says that instead of naming a side that does not carry it.
    #[test]
    fn a_rewrite_whose_term_is_on_neither_side_says_so() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. forall q. forall a. forall b. S(a) = S(b) -> S(p) = S(q)\n\
steps:\n\
  intros\n\
  rewrite left S(a) = S(b)\n";
        let err = run_script(&env, text).expect_err("neither side carries the term");
        assert!(err.contains("is on neither side"), "{err}");
    }

    /// A rewrite cannot capture: an equation's side is a term, a term has no
    /// binders, and a goal that binds a variable is not an equation, so the step
    /// refuses before any substitution happens. Pinned because "the matcher cannot
    /// capture" is a claim about the surface, not about the matcher.
    #[test]
    fn a_goal_under_a_binder_cannot_be_rewritten_at_all() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. forall k. S(p) = S(S(k)) -> (exists k. S(p) = S(p))\n\
steps:\n\
  intros\n\
  rewrite S(p) = S(S(k))\n";
        let err = run_script(&env, text).expect_err("the goal is not an equation");
        assert!(err.contains("the goal is not an equation"), "{err}");
    }
}

#[cfg(test)]
mod rewrite_in_tests {
    use super::*;

    /// A proof whose equation is a premise: `rewrite` cannot touch it, because the
    /// goal is what the premise implies. The step rewrites the hypothesis and puts
    /// the result in the frame, and `assumption` spends it.
    #[test]
    fn a_hypothesis_is_rewritten_by_an_equation_from_the_frame() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. forall q. forall k. S(p) = S(S(k)) -> S(p)*S(q) = 1 -> S(S(k))*S(q) = 1\n\
steps:\n\
  intros\n\
  rewrite_in S(p) = S(S(k))\n\
  assumption\n";
        let proved = run_script(&env, text).expect("the rewritten hypothesis is the goal");
        assert_eq!(proved.steps(), 11);
        assert!(proved.hyps().is_empty());
    }

    /// An equation the frame does not state is refused by name.
    #[test]
    fn an_equation_the_frame_does_not_state_is_refused() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. forall q. forall k. S(p) = S(S(k)) -> S(p)*S(q) = 1 -> S(S(k))*S(q) = 1\n\
steps:\n\
  intros\n\
  rewrite_in S(q) = S(S(k))\n";
        let err = run_script(&env, text).expect_err("no hypothesis states that equation");
        assert!(err.contains("no hypothesis states"), "{err}");
    }

    /// An equation about a sum does not rewrite a factor inside a hypothesis: the
    /// occurrence has to be exact, the same discipline `rewrite` follows.
    #[test]
    fn an_equation_about_a_sum_does_not_rewrite_a_factor_in_a_hypothesis() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall p. forall q. forall k. S(p) + S(q) = S(S(k)) -> S(p)*S(q) = 1 -> S(S(k))*S(q) = 1\n\
steps:\n\
  intros\n\
  rewrite_in S(p) + S(q) = S(S(k))\n";
        let err = run_script(&env, text).expect_err("a sum is not a factor");
        assert!(err.contains("no hypothesis carries"), "{err}");
    }
}

#[cfg(test)]
mod neg_tests {
    use super::*;

    fn neg(t: Term) -> Term {
        Term::Neg(Box::new(t))
    }

    /// The sign belongs to the polynomial and not to an atom: `a - a` cancels, and
    /// `(a - b) + (b - a)` cancels. If `poly_of` let a `Neg` fall to its atom arm,
    /// both would be two atoms that never meet, and `identity` would refuse a
    /// statement that is true - a decision procedure reporting a true equation as
    /// unprovable is the worst failure it can have.
    #[test]
    fn a_negation_cancels_in_the_polynomial() {
        let env = Env::nat();
        let (a, b) = (Term::var("a"), Term::var("b"));
        let d1 = Prop::Eq(Term::add(a.clone(), neg(a.clone())), Term::lit(0));
        assert!(identity(&env, &d1).is_ok(), "a - a = 0");
        let lhs = Term::add(
            Term::add(a.clone(), neg(b.clone())),
            Term::add(b.clone(), neg(a.clone())),
        );
        assert!(identity(&env, &Prop::Eq(lhs, Term::lit(0))).is_ok(), "(a-b)+(b-a) = 0");
        let d3 = Prop::Eq(Term::add(a.clone(), neg(b.clone())), Term::add(b.clone(), neg(a.clone())));
        assert!(identity(&env, &d3).is_err(), "a - b = b - a is not an identity");
        let p = poly_of("add", "mul", &Term::add(a.clone(), neg(a.clone()))).expect("a polynomial");
        assert_eq!(poly_to_term(&p), Term::lit(0));
        let q = poly_of("add", "mul", &Term::add(neg(a.clone()), neg(a.clone()))).expect("a polynomial");
        assert!(
            identity(&env, &Prop::Eq(poly_to_term(&q), neg(Term::mul(Term::lit(2), a.clone())))).is_ok(),
            "-a + -a = -2a"
        );
    }

    /// `a - b` is a sum with a negated summand, and the printer writes it back as
    /// the subtraction it is: `show` then `script::parse_text` is the same
    /// proposition, for every shape a sign can take.
    #[test]
    fn a_printed_difference_reads_back_as_the_same_prop() {
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let props = vec![
            Prop::Eq(Term::add(a.clone(), neg(b.clone())), c.clone()),
            Prop::Eq(a.clone(), neg(b.clone())),
            Prop::Eq(neg(Term::lit(3)), a.clone()),
            Prop::Eq(neg(Term::add(a.clone(), b.clone())), c.clone()),
            Prop::Eq(
                Term::add(a.clone(), neg(b.clone())),
                Term::add(c.clone(), neg(a.clone())),
            ),
        ];
        for prop in props {
            let text = crate::show::show(&prop);
            let read = crate::script::parse_text(&format!(
                "script 1\ngoal: {text}\nsteps:\n  intros\n"
            ))
            .unwrap_or_else(|e| panic!("the printed statement reads back: {text}: {e:?}"))
            .goal;
            assert_eq!(read, prop, "round trip of {text}");
        }
    }

    /// The whole interpreter on a subtraction: the goal line is read by the parser
    /// and walked by `run_steps`, and `identity` sees the sign.
    #[test]
    fn a_script_proves_a_subtraction_and_refuses_a_false_one() {
        let env = Env::nat();
        let proved = run_script(
            &env,
            "script 1\ngoal: forall a. forall b. (a - b) + b = a\nsteps:\n  intros\n  identity\n",
        )
        .expect("the difference cancels");
        assert_eq!(proved.steps(), 3, "two intros and the decision");

        let refused = run_script(
            &env,
            "script 1\ngoal: forall a. forall b. a - b = b - a\nsteps:\n  intros\n  identity\n",
        );
        assert!(refused.is_err(), "a - b = b - a is not an identity");
    }

    /// A sign is not a constructor, and the refusal says so by name: a negated
    /// side of an equation is the polynomial's business.
    #[test]
    fn a_negation_is_not_a_constructor_and_the_refusal_names_it() {
        let env = Env::nat();
        let error = constructor_head(&env, &neg(Term::var("a")))
            .expect_err("a sign is not a constructor");
        assert!(format!("{error:?}").contains("Neg"), "{error:?}");
    }

    /// No pattern matches a sign: `add(a, -b)` has no clause, and the call stays
    /// stuck instead of binding a pattern variable to a negation.
    #[test]
    fn a_negation_matches_no_pattern() {
        let env = Env::nat();
        let (a, b) = (Term::var("a"), Term::var("b"));
        let def = env.fn_def("add").expect("add is in the table").clone();
        for clause in &def.clauses {
            let mut red = 0usize;
            let mut memo = Memo::new();
            let bind = env
                .matches(clause, &[a.clone(), neg(b.clone())], &mut red, &mut memo)
                .expect("matching a sign is not an error");
            assert!(bind.is_none(), "no clause matches `-b`: {clause:?}");
        }

        let sum = Term::add(a.clone(), neg(b.clone()));
        let mut red = 0usize;
        let mut memo = Memo::new();
        assert_eq!(
            env.nf(&sum, &mut red, &mut memo).expect("a stuck call is not an error"),
            sum,
            "the call is stuck on the sign and does not reduce"
        );
    }

    /// A sign is not a name to apply: `check_term` refuses an application whose
    /// head is a `Neg` instead of walking past the head it cannot read.
    #[test]
    fn an_application_whose_head_is_a_sign_is_refused() {
        let env = Env::nat();
        let (a, b) = (Term::var("a"), Term::var("b"));
        assert!(neg(a.clone()).head().is_none(), "a sign has no head");
        let applied = Term::App(Box::new(neg(a.clone())), vec![b.clone()]);
        let error = env.check_term(&applied).expect_err("a sign is not applied");
        assert!(format!("{error:?}").contains("Neg"), "{error:?}");
    }
}

#[cfg(test)]
mod conjunction_tests {
    use super::*;

    /// A conjunction hypothesis, opened by the left rule. The kernel has had
    /// `and_elim_left` all along and the surface had no word for it, so a proof that
    /// arrived at a conjunction could not take it apart.
    #[test]
    fn the_left_conjunct_comes_out_of_a_conjunction() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall a. forall b. (a + 0 = a /\\ b + 0 = b) -> a + 0 = a\n\
steps:\n\
  intros\n\
  and_left\n\
  assumption\n";
        let proved = run_script(&env, text).expect("the left conjunct is the goal");
        assert_eq!(proved.steps(), 8);
        assert!(proved.hyps().is_empty());
    }

    /// The same on the right.
    #[test]
    fn the_right_conjunct_comes_out_of_a_conjunction() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall a. forall b. (a + 0 = a /\\ b + 0 = b) -> b + 0 = b\n\
steps:\n\
  intros\n\
  and_right\n\
  assumption\n";
        let proved = run_script(&env, text).expect("the right conjunct is the goal");
        assert_eq!(proved.steps(), 8);
        assert!(proved.hyps().is_empty());
    }

    /// A hypothesis that is not a conjunction is refused, and the message says what
    /// it found instead.
    #[test]
    fn a_hypothesis_that_is_not_a_conjunction_is_refused() {
        let env = Env::nat();
        let text = "script 1\n\
goal: forall a. forall b. (a + 0 = a) -> a + 0 = a\n\
steps:\n\
  intros\n\
  and_left\n";
        let err = run_script(&env, text).expect_err("no hypothesis is a conjunction");
        assert!(err.contains("no hypothesis is a conjunction"), "{err}");
        assert!(err.contains("the frame's newest is"), "{err}");
    }
}

#[cfg(test)]
mod clause_condition_tests {
    use super::*;

    /// `div` with one condition: `div(a, b) = 0` when `a < b`, and otherwise
    /// `S(div(a - b, b))`. The recursion subtracts the divisor, which is the only
    /// way a clause language with patterns alone can count how many times `b` fits:
    /// stepping the predecessor down one at a time counts the number itself, not the
    /// quotient, and `div(3, 2)` comes out two.
    ///
    /// The condition is what makes the definition total and the second clause what
    /// makes it a definition rather than a hole.
    fn div_env() -> Env {
        let mut env = Env::nat();
        // `div` subtracts the divisor, so the environment needs truncated
        // subtraction. Without it `sub(3, 2)` is a stuck call, the condition cannot be
        // decided, the unconditional clause answers at a stuck argument, and the
        // definition recurses for ever - which is the second thing this test found:
        // the stack overflows before `FUEL` counts a single reduction, because the
        // recursion is in the interpreter and not in the definition.
        env.insert_fn("sub".to_string(), crate::kernel::tests::sub_def());
        let a = Term::var("a");
        let b = Term::var("b");
        let clauses = vec![
            Clause { pats: vec![Pat::Bind("a".into()), Pat::Bind("b".into())], body: Term::zero() },
            Clause {
                pats: vec![Pat::Bind("a".into()), Pat::Bind("b".into())],
                body: Term::succ(Term::call(
                    "div",
                    vec![Term::call("sub", vec![Term::var("a"), Term::var("b")]), Term::var("b")],
                )),
            },
        ];
        env.insert_fn(
            "div".to_string(),
            FnDef { params: vec!["a".into(), "b".into()], rec: 0, clauses },
        );
        env.conds.insert(
            ("div".to_string(), 0),
            Cond::Lt(Term::var("a"), Term::var("b")),
        );
        env.check_clause_conditions("div").expect("the second clause is unconditional");
        let _ = (a, b);
        env
    }

    /// `sub`, `div` and `mod` as an environment of their own, in the test module and
    /// not in `Env::nat()`.
    ///
    /// The reason is not tidiness. `Cond` is decided on numerals, so at a free
    /// variable the condition is undecided, the conditional clause does not apply,
    /// the unconditional clause answers, and the recursion has no bottom:
    /// `div(S(S(0)), b)` was still running when it was killed at twenty seconds.
    /// A definition that diverges on open terms does not belong in the environment
    /// every library entry is proved in. It computes on numerals, and that is what
    /// this environment is for.
    fn divmod_env() -> Env {
        let mut env = Env::nat();
        env.insert_fn(
            "sub".to_string(),
            FnDef {
                params: vec!["m".into(), "n".into()],
                rec: 0,
                clauses: vec![
                    Clause { pats: vec![Pat::Zero, Pat::Bind("n".into())], body: Term::zero() },
                    Clause {
                        pats: vec![Pat::succ("k"), Pat::Zero],
                        body: Term::succ(Term::var("k")),
                    },
                    Clause {
                        pats: vec![Pat::succ("k"), Pat::succ("j")],
                        body: Term::call("sub", vec![Term::var("k"), Term::var("j")]),
                    },
                ],
            },
        );
        env.insert_fn(
            "div".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into()],
                rec: 0,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::Bind("b".into())],
                        body: Term::zero(),
                    },
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::Bind("b".into())],
                        body: Term::succ(Term::call(
                            "div",
                            vec![
                                Term::call("sub", vec![Term::var("a"), Term::var("b")]),
                                Term::var("b"),
                            ],
                        )),
                    },
                ],
            },
        );
        env.conds
            .insert(("div".to_string(), 0), Cond::Lt(Term::var("a"), Term::var("b")));
        env.insert_fn(
            "mod".to_string(),
            FnDef {
                params: vec!["a".into(), "b".into()],
                rec: 0,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::Bind("b".into())],
                        body: Term::var("a"),
                    },
                    Clause {
                        pats: vec![Pat::Bind("a".into()), Pat::Bind("b".into())],
                        body: Term::call(
                            "mod",
                            vec![
                                Term::call("sub", vec![Term::var("a"), Term::var("b")]),
                                Term::var("b"),
                            ],
                        ),
                    },
                ],
            },
        );
        env.conds
            .insert(("mod".to_string(), 0), Cond::Lt(Term::var("a"), Term::var("b")));
        env.check_clause_conditions("div").expect("div's second clause is unconditional");
        env.check_clause_conditions("mod").expect("mod's second clause is unconditional");
        env
    }

    /// The values the definitions are checked against before anything is stated
    /// about them: the remainder of 7 by 3 is 1 and the quotient 2, a dividend under
    /// the divisor has quotient 0 and is its own remainder, an exact division has
    /// remainder 0, and zero divides into nothing.
    #[test]
    fn div_and_mod_compute_the_values_they_are_named_for() {
        let env = divmod_env();
        let val = |t: Term| match env.normal(&t).expect("the definition reduces").0 {
            Term::Lit(n) => n,
            other => panic!("not a numeral: {other:?}"),
        };
        let d = |a: u128, b: u128| Term::call("div", vec![Term::lit(a), Term::lit(b)]);
        let m = |a: u128, b: u128| Term::call("mod", vec![Term::lit(a), Term::lit(b)]);
        assert_eq!(val(d(7, 3)), 2);
        assert_eq!(val(m(7, 3)), 1);
        assert_eq!(val(d(1, 2)), 0);
        assert_eq!(val(m(1, 2)), 1);
        assert_eq!(val(d(4, 2)), 2);
        assert_eq!(val(m(4, 2)), 0);
        assert_eq!(val(d(0, 5)), 0);
        assert_eq!(val(m(0, 5)), 0);
    }

    fn value(env: &Env, t: Term) -> u128 {
        match env.normal(&t).expect("the definition reduces").0 {
            Term::Lit(n) => n,
            other => panic!("not a numeral: {other:?}"),
        }
    }

    #[test]
    fn div_counts_how_many_times_the_divisor_fits() {
        let env = div_env();
        let div = |a: u128, b: u128| Term::call("div", vec![Term::lit(a), Term::lit(b)]);
        assert_eq!(value(&env, div(1, 2)), 0);
        assert_eq!(value(&env, div(3, 2)), 1);
        assert_eq!(value(&env, div(4, 2)), 2);
        assert_eq!(value(&env, div(7, 3)), 2);
    }

    /// A conditional clause with nothing after it is a hole, and the definition is
    /// refused when it is put in the environment rather than accepted with a gap.
    #[test]
    fn a_definition_with_a_hole_is_refused() {
        let mut env = Env::nat();
        env.insert_fn(
            "half".to_string(),
            FnDef {
                params: vec!["a".into()],
                rec: 0,
                clauses: vec![Clause {
                    pats: vec![Pat::Bind("a".into())],
                    body: Term::zero(),
                }],
            },
        );
        env.conds.insert(
            ("half".to_string(), 0),
            Cond::Lt(Term::var("a"), Term::lit(2)),
        );
        let err = env
            .check_clause_conditions("half")
            .expect_err("a condition with no fallback is a hole");
        assert!(format!("{err:?}").contains("would be a hole"), "{err:?}");
    }
}

#[cfg(test)]
mod discharge_tests {
    use super::*;

    /// Two rewrites with a `have` between them, where the second writes a variable
    /// that already occurs in the goal. This refused at composition - "the term
    /// being replaced does not occur on that side" - while every step before it had
    /// closed: the discharge applied the equation backward over the whole side, and
    /// backward is not the inverse of forward when the written term is already there.
    #[test]
    fn a_rewrite_that_writes_an_occurring_term_composes() {
        let env = Env::nat();
        let text = concat!(
            "script 1\n",
            "goal: forall a. forall q. forall r. forall k. a = q*S(k) + r -> r = k -> ",
            "S(a) = (q + 1)*S(k) + 0\n",
            "steps:\n",
            "  intros\n",
            "  have h5 : a = q*S(k) + r\n",
            "    assumption\n",
            "  rewrite\n",
            "  have h9 : r = k\n",
            "    assumption\n",
            "  rewrite\n",
            "  identity\n"
        );
        let proved = run_script(&env, text).expect("the two rewrites compose");
        assert_eq!(proved.steps(), 19);
        assert!(proved.hyps().is_empty());
    }

    /// The same shape with no collision: the whole-side substitution is the exact
    /// inverse there, so the step keeps the one rule it always cost.
    #[test]
    fn a_rewrite_with_no_collision_keeps_its_cost() {
        let env = Env::nat();
        let text = concat!(
            "script 1\n",
            "goal: forall a. forall q. forall r. a = q + r -> r = 0 -> S(a) = S(q) + 0\n",
            "steps:\n",
            "  intros\n",
            "  have h5 : a = q + r\n",
            "    assumption\n",
            "  rewrite\n",
            "  have h9 : r = 0\n",
            "    assumption\n",
            "  rewrite\n",
            "  identity\n"
        );
        let proved = run_script(&env, text).expect("the rewrites compose");
        assert_eq!(proved.steps(), 16);
        assert!(proved.hyps().is_empty());
    }
}

#[cfg(test)]
mod layer_tests {
    use super::*;

    /// Beta is substitution: `(\\x. x + 1) 2` is `3`.
    #[test]
    fn a_binder_applied_reduces() {
        let env = Env::nat();
        let body = Term::add(Term::var("x"), Term::lit(1));
        let t = Term::apply(Term::lam("x", body), vec![Term::lit(2)]);
        let (nf, _) = env.normal(&t).expect("the term reduces");
        assert_eq!(nf, Term::lit(3), "beta did not put the argument in the body");
    }

    /// The substitution renames the binder instead of capturing the argument:
    /// `(\\x. \\y. x) y` is `\\y'. y` and not `\\y. y`.
    #[test]
    fn a_binder_that_would_capture_is_renamed() {
        let env = Env::nat();
        let inner = Term::lam("x", Term::lam("y", Term::var("x")));
        let t = Term::apply(inner, vec![Term::var("y")]);
        let (nf, _) = env.normal(&t).expect("the term reduces");
        match nf {
            Term::Lam(name, body) => {
                assert_ne!(name.as_str(), "y", "the binder kept the name of the free variable");
                assert_eq!(*body, Term::var("y"), "the body is the free variable");
            }
            other => panic!("beta did not leave a binder: {other:?}"),
        }
    }

    /// The layer is off in the tree's own environment, and the rule says so by
    /// name rather than being reachable.
    #[test]
    fn the_layer_rules_refuse_in_the_environment_the_library_uses() {
        let env = Env::nat();
        let hyp = assume(&env, &Prop::Eq(Term::lit(1), Term::lit(1))).expect("assume");
        let goal = Prop::Eq(quot_of(&Term::lit(1)), quot_of(&Term::lit(1)));
        let error = quot_sound(&env, "r", &hyp, &goal).expect_err("the layer is off");
        assert!(
            format!("{error:?}").contains("layer is off"),
            "the refusal names the layer: {error:?}"
        );
    }

    /// With the layer on, `quot_sound` takes `r(a, b)` to `quot(a) = quot(b)` and
    /// nothing else: a hypothesis about two other terms is refused.
    #[test]
    fn quot_sound_is_the_relation_at_the_two_terms_the_goal_names() {
        let mut env = Env::nat_with_layer();
        env.insert_prop(
            "r".to_string(),
            PropDef {
                params: vec!["a".to_string(), "b".to_string()],
                body: Prop::Eq(Term::var("a"), Term::var("b")),
            },
        );
        let goal = Prop::Eq(quot_of(&Term::lit(1)), quot_of(&Term::lit(2)));
        let good = assume(&env, &Prop::Eq(Term::lit(1), Term::lit(2))).expect("assume");
        let proved = quot_sound(&env, "r", &good, &goal).expect("the rule applies");
        assert_eq!(proved.concl(), &goal);
        assert!(
            proved.rule_uses().iter().any(|(name, _)| *name == "quot_sound"),
            "the theorem carries the layer's rule: {:?}",
            proved.rule_uses()
        );

        let wrong = assume(&env, &Prop::Eq(Term::lit(3), Term::lit(4))).expect("assume");
        assert!(
            quot_sound(&env, "r", &wrong, &goal).is_err(),
            "a hypothesis about other terms is not this goal's premise"
        );
    }

    /// `quot_lift` needs the respect statement for the function the goal names:
    /// the same shape about another function is refused.
    #[test]
    fn quot_lift_wants_the_respect_statement_of_the_goal_s_function() {
        let mut env = Env::nat_with_layer();
        env.insert_prop(
            "r".to_string(),
            PropDef {
                params: vec!["a".to_string(), "b".to_string()],
                body: Prop::Eq(Term::var("a"), Term::var("b")),
            },
        );
        let f = Term::lam("z", Term::var("z"));
        let respect = |f: &Term| {
            Prop::All(intern("x"),
                Box::new(Prop::All(intern("y"),
                    Box::new(Prop::Imp(
                        Box::new(Prop::Eq(Term::var("x"), Term::var("y"))),
                        Box::new(Prop::Eq(
                            Term::apply(f.clone(), vec![Term::var("x")]),
                            Term::apply(f.clone(), vec![Term::var("y")]),
                        )),
                    )),
                )),
            )
        };
        let goal = Prop::All(intern("x"),
            Box::new(Prop::All(intern("y"),
                Box::new(Prop::Imp(
                    Box::new(Prop::Eq(Term::var("x"), Term::var("y"))),
                    Box::new(Prop::Eq(
                        Term::call("lift", vec![f.clone(), Term::var("x")]),
                        Term::call("lift", vec![f.clone(), Term::var("y")]),
                    )),
                )),
            )),
        );
        let premise = assume(&env, &respect(&f)).expect("assume");
        let proved = quot_lift(&env, "r", &premise, &goal).expect("the rule applies");
        assert_eq!(proved.concl(), &goal);

        let other = Term::lam("z", Term::add(Term::var("z"), Term::lit(1)));
        let wrong = assume(&env, &respect(&other)).expect("assume");
        assert!(
            quot_lift(&env, "r", &wrong, &goal).is_err(),
            "a respect statement about another function is not this goal's premise"
        );
    }
}

// ---------------------------------------------------------------------------
// History: kernel2, the prototype this file used to be
//
// The module comment above used to read as follows, and it described a file that
// was built beside an older kernel to answer one question: does a kernel whose
// term language has no `+`, `*` or `^` in it close the theorems the tree already
// closes, and at what cost. That question was answered and this file is now the
// kernel, so the text is kept here rather than at the top, where it would
// describe a tree that no longer exists:
//
//   "kernel2: the core the user chose, built beside the old kernel. Nothing in
//    `kernel.rs` moves for this: the old kernel is still what every module in the
//    tree is proved against. This file is the prototype the user asked for."
//
// Two of its claims were wrong when they were written and are worth naming,
// because a reader who trusted them built on a kernel that is not this one:
//
// - "Rules: twenty". The three lists count thirty-two, and `gates/trust.tsv`
//   pins thirty-two, the layer's three included.
// - "`sym`, `trans`, `succ_congr`, `add_congr` and `mul_congr` are not rules
//   here". `sym` and `trans` are in `LOGIC`, `succ_congr` in `ARITHMETIC` and
//   `add_congr` in `LOGIC` - all four are rules and all four are counted.
//   **`mul_congr` has never existed in this file.** `grep -n "fn mul_congr"`
//   answers nothing: the name was in the comment and nowhere in the code, so a
//   reader who went looking for it was looking for a function this tree does not
//   have.


#[cfg(test)]
mod size_tests {
    use super::*;

    /// A `Term` is 32 bytes.
    ///
    /// It was 24 with a `String` name in `Var` and 48 with one in `Lam`: a
    /// `String` is a pointer, a length and a capacity, and the boxed binder paid
    /// for the box on top. `Sym` is one `u32`, so a name costs four bytes in
    /// every variant and the box around the binder is gone. The number is pinned
    /// because the reducer recurses on terms: at 48 the stack ran out on
    /// `exists k. 19683 + k = 279841`, and a field that grows again brings that
    /// back without a test saying so.
    #[test]
    fn a_term_is_thirty_two_bytes() {
        assert_eq!(std::mem::size_of::<Term>(), 32);
    }
    /// The index a cell's header carries and the rule it names round-trip, on the
    /// environment every proof in the tree is checked in.
    #[test]
    fn a_rule_index_finds_the_rule_it_names() {
        let env = Env::nat();
        for name in ["add", "mul", "pow", "mod2"] {
            let index = env
                .rule_index(name)
                .unwrap_or_else(|| panic!("`{}` is not in the table", name));
            assert_eq!(env.rule_at(index).map(|(n, _)| n), Some(name));
        }
        assert_eq!(env.rule_index("not-a-function-of-this-environment"), None);
        assert!(env.fns().count() <= u16::MAX as usize + 1);
    }

}
