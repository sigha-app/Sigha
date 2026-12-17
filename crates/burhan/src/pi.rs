//! The Π layer: sorts, dependent function types, and a checker over them.
//!
//! **Why a second layer and not four more rules in `kernel.rs`.** The kernel has
//! no types. `Prop` is a closed list of the shapes a statement can take, `Term`
//! is a term over the naturals, and a rule rewrites one into another. A Pi is a
//! *type former*: it makes a type out of a type and a family of types. Written
//! into `Prop` it would give all 46 rules a case they never need, and it would
//! leave `Prop::All` and a `Prop::Pi` as two spellings of one thing. So the Pi
//! lives in this module, above the kernel, and the kernel is untouched: `Thm`
//! still has private fields, the rules are still the kernel's own 46, and the `trusted_lists` tests
//! at the bottom of `kernel.rs` still pin 21 + 24 + 1. A theorem is still made only by a rule. This layer
//! *reads* theorems; it never makes one.
//!
//! **What the layer has.**
//!
//! - [`Sort`]: `Prop` and `Type n` as one ladder, with the level rule written as
//!   arithmetic (`imax`) instead of a table of pairs.
//! - [`Term`]: `Pi`, `Lam`, `App`, the naturals (`Nat`, numerals, successor), and
//!   the two atoms that join it to the kernel - `Prop` (a proposition of the
//!   kernel, as a type of sort `Prop`) and `Proof` (a theorem, as a proof of its
//!   conclusion). Both atoms can only be built from a `Thm`, which only a rule
//!   can make, so neither can be forged.
//! - [`infer`] and [`check`]: one judgement each, in the bidirectional shape, so
//!   a lambda is checked against a Pi and everything else is inferred and
//!   compared. A lambda carries its domain, so `infer` answers for one too.
//! - [`def_eq`]: beta-normalisation, then alpha-equivalence. No delta and no
//!   iota, because there is no definition to unfold and no recursor to reduce.
//! - [`subst_term`]: capture-avoiding, renaming a binder to a fresh name when it
//!   would capture. The kernel's own `subst` refuses instead, and that stays
//!   right: there a person wrote the substitution, and a silent rename would hide
//!   their mistake. Here the substitution is what beta *is*, so a refusal is a
//!   beta-reduction that cannot happen.
//!
//! **The universe rule.** A sort is written as a level: `Prop` is 0 and `Type n`
//! is `n + 1`, so `Sort n : Sort (n + 1)` is one line. `Π (x : A). B` where
//! `A : Sort u` and `B : Sort v` has sort `Sort (imax u v)`, and `imax u 0 = 0`:
//! a Pi whose codomain is a proposition is a proposition whatever its domain is.
//! That single clause is what keeps `Prop` impredicative, and it is also what
//! makes `Π (n : Nat). p` a proposition, which is the shape every quantified
//! theorem in `peano` has.
//!
//! **What the layer does not have, and what the next phase is.** Inductive types
//! and their eliminators (`Nat` here is a primitive with no recursor);
//! termination and positivity checking (nothing recursive can be written at all:
//! `Term` has no fixpoint, so there is nothing to check yet); a global
//! environment of constants, `let`, and metavariables; `delta` and `iota` in
//! definitional equality, and proof irrelevance; and anything that turns a `Term`
//! back into a `Thm` - the layer can state a Pi over a kernel proposition and
//! apply it, and what comes back is a type, not a theorem.
//!
//! **Why the tests are at the bottom of this file and not in `tests/`.** The
//! matrix rule is that every test in `crates/burhan/tests` is the evidence of a
//! cell, and a cell is a property of an arithmetic operation (`Add`, `Mul`, `Le`,
//! `DivMod`, `Pow`, `Z`). A Pi is not one of those, so a `tests/pi.rs` would have
//! to invent a row whose columns say nothing. These are still `cargo test -p
//! burhan` tests: the suite runs them, and the count in the report is theirs.

use crate::kernel::{self, Error, Term as KTerm, Prop, Thm};
use crate::peano;
use crate::recorder::nat_env;

/// The most steps `normalize` takes before it refuses.
///
/// A well-typed term is expected to have a normal form - the calculus here is the
/// one Girard's result covers - but nothing in this module proves that, so the
/// budget refuses instead of hanging. A term that does *not* type-check can still
/// be handed to `def_eq`, and `(λ x. x x) (λ x. x x)` has no normal form at all.
const NORMALIZE_FUEL: u32 = 200_000;

/// A sort: `Prop`, or `Type n` for a universe level.
///
/// The two are one ladder. `Prop` sits at level 0, `Type 0` at level 1, `Type 1`
/// at level 2, and `Sort n : Sort (n + 1)` is the whole of what a sort says about
/// itself. Writing the level as a number is what makes the Pi rule one line
/// instead of a table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sort {
    /// The sort of propositions.
    Prop,
    /// The sort of types at level `n`: `Nat` and `Prop` are in `Type 0`, and
    /// `Type n` itself is in `Type (n + 1)`.
    Type(u32),
}

impl Sort {
    /// The level this sort sits at: `Prop` is 0, and `Type n` is `n + 1`.
    ///
    /// `u64` and not `u32` so that the level of the largest `Type` is a number
    /// like any other: `Type(u32::MAX)` sits at `u32::MAX + 1`, and a ladder that
    /// could not name it would overflow on the way to refusing it.
    pub fn level(self) -> u64 {
        match self {
            Sort::Prop => 0,
            Sort::Type(n) => u64::from(n) + 1,
        }
    }

    /// The sort at a level: level 0 is `Prop`, every level above it is the `Type`
    /// one below, and a level past `Type(u32::MAX)` has no sort.
    pub fn at(level: u64) -> Option<Sort> {
        if level == 0 {
            return Some(Sort::Prop);
        }
        // `try_from` and not `as`: a level past `u32::MAX + 1` has no `Type`, and
        // a cast would wrap it into one that does.
        u32::try_from(level - 1).ok().map(Sort::Type)
    }

    /// `Sort n : Sort (n + 1)`, or `None` above the largest level there is.
    ///
    /// A refused level rather than a wrapped one, for the same reason the kernel
    /// refuses a numeral sum that would overflow `u128`: a level that wrapped
    /// would put `Sort 0` above everything, which is the inconsistency the whole
    /// ladder exists to avoid.
    pub fn next(self) -> Option<Sort> {
        Sort::at(self.level() + 1)
    }
}

/// The shape of a term.
///
/// A [`Term`] can only be built by the functions below, and a `Node` is only ever
/// read, so the two atoms that stand for a kernel theorem - `Proof` and `All` -
/// cannot be built by hand.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Node {
    /// A variable: bound by an enclosing Π or λ, or bound in the context.
    Var(String),
    /// A sort, as a term.
    Sort(Sort),
    /// `Π (name : dom). cod`, the dependent function type.
    Pi(String, Box<Term>, Box<Term>),
    /// `λ (name : dom). body`, with the domain written down.
    Lam(String, Box<Term>, Box<Term>),
    /// `f a`.
    App(Box<Term>, Box<Term>),
    /// The type of the naturals.
    Nat,
    /// A type declared in the kernel's inductive environment, by name.
    ///
    /// The layer cannot check the declaration - that is `data::Env`'s job - so a
    /// `Declared` name is a claim the caller's environment backs, and `infer` reads
    /// it as `Type 0`, which is where a declared inductive lives. It is a type
    /// former and nothing more: no constructor, no recursor, no iota.
    Declared(String),
    /// A numeral, of type `Nat`.
    Lit(u128),
    /// The successor of a natural, of type `Nat`.
    Succ(Box<Term>),
    /// A proposition of the kernel, as a type of sort `Prop`.
    Prop(Prop),
    /// A kernel theorem's conclusion, as a proof of it.
    Proof(Prop),
    /// A kernel `All` theorem, as a proof of `Π (x : Nat). Prop(body)`.
    All(String, Box<Prop>),
    /// `Id (A) (a) (b)`: the identity type, the type of proofs that `a` and `b`
    /// are the same value of `A`.
    ///
    /// Two things about it are easy to get wrong, and both were got wrong here
    /// before the tests caught them:
    ///
    /// **It is not an atom in `normalize`.** Its three parts are terms, and two
    /// identities are the same type only when their parts reduce to the same
    /// terms - `Id Nat (fact (S n)) x` and `Id Nat ((S n) * fact n) x` are one
    /// type, and a normalizer that leaves the parts alone says they are two. But
    /// it must *return* the rebuilt node rather than fall through to the loop: the
    /// loop treats a new term as progress, so a node that rebuilds itself without
    /// changing spins until the budget dies.
    Id(Box<Term>, Box<Term>, Box<Term>),
    /// `refl (a)`: the one way to build an identity, a proof that `a` is `a`.
    ///
    /// It carries a term and reduces to nothing, so it looks like an atom - and it
    /// is not one for the purpose of comparing two of them: `refl (f x)` and
    /// `refl (f y)` are the same proof exactly when `f x` and `f y` are the same
    /// term, so the carried term is normalized. Leaving it alone cost a failing
    /// test: `ap S (refl 0)` did not compare equal to `refl (S 0)`.
    Refl(Box<Term>),
    /// `Quot (A) (R)`: the quotient of a type by a relation, as a type.
    Quot(Box<Term>, Box<Term>),
    /// `mk (A) (R) (a)`: the class of `a` in the quotient.
    Mk(Box<Term>, Box<Term>, Box<Term>),
    /// `sound (A) (R) (a) (b) (p)`: two related values have equal classes.
    ///
    /// The rule a quotient cannot do without, and the one that makes it more than a
    /// wrapper: `p : R a b` gives `Id (Quot A R) (mk a) (mk b)`. It does not reduce:
    /// it is a proof, and the class it is about is neither side.
    Sound(
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
    ),
    /// `lift (A) (R) (B) (f) (respect) (q)`: a function out of the quotient.
    ///
    /// `f : A -> B` and `respect` is the proof that `f` gives equal results on
    /// related arguments. The elimination rule of a quotient, and the one place a
    /// quotient is more than a wrapper.
    Lift(
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
        Box<Term>,
    ),
    /// `J (motive) (base) (b) (p)`: the eliminator of the identity type.
    ///
    /// The motive is `λ (x : A). λ (q : Id A a x). Type`, `base` is a proof of the
    /// motive at `a` and at `refl a`, and `p` is a proof of `Id A a b`. What comes
    /// back is the motive at `b` and at `p`. It is the rule that says the only way
    /// to have an identity is to have the two sides be one term.
    J(Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    /// A constructor of a declared type, applied to its arguments.
    ///
    /// The name is checked against the environment the term is typed in, so a
    /// constructor of a type nobody declared is refused rather than assumed.
    Ctor(String, Vec<Term>),
    /// `a + b`, on the naturals.
    Add(Box<Term>, Box<Term>),
    /// `a * b`, on the naturals.
    Mul(Box<Term>, Box<Term>),
    /// `rec` on the built-in naturals: a motive, the case at zero, the case at a
    /// successor, and the value. The successor case names its own binder and the
    /// hypothesis for its predecessor.
    NatRec(Box<Term>, Box<Term>, Box<NatCase>, Box<Term>),
    /// `rec (motive) (cases) (scrutinee)`: the eliminator of a declared type.
    ///
    /// `cases` carries one case per constructor, each naming the constructor it is
    /// about: the name is what iota matches on, so reduction does not need the
    /// environment the term was typed in.
    Rec(Box<Term>, Vec<Case>, Box<Term>),
}

/// The successor case of a [`Node::NatRec`]: the name its predecessor is bound to,
/// the name the hypothesis is bound to, and the body.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NatCase {
    pub binder: String,
    pub ih: String,
    pub body: Term,
}

/// One case of a [`Node::Rec`]: the constructor it is about, the names its
/// arguments are bound to, and the body.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Case {
    pub ctor: String,
    pub binders: Vec<String>,
    /// One name per recursive argument, with the position of the argument it is
    /// the hypothesis for. A case over a constructor with no recursive argument
    /// names none, and iota needs no signature to know which is which.
    pub ihs: Vec<(usize, String)>,
    pub body: Term,
}

/// A term of the Π layer.
///
/// The field is private and the node is only readable. `Term::proof` and
/// `Term::all` are the only ways a proof atom gets in, and each takes a `Thm`,
/// which only a kernel rule can make: a `Proof` written by hand would be a proof
/// of whatever its author liked.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Term(Node);

impl Term {
    /// A variable, bound by an enclosing Π or λ or in the context.
    pub fn var(name: &str) -> Term {
        Term(Node::Var(name.to_string()))
    }

    /// A sort, as a term.
    pub fn sort(s: Sort) -> Term {
        Term(Node::Sort(s))
    }

    /// `Π (name : dom). cod`.
    pub fn pi(name: &str, dom: Term, cod: Term) -> Term {
        Term(Node::Pi(name.to_string(), Box::new(dom), Box::new(cod)))
    }

    /// `λ (name : dom). body`.
    pub fn lam(name: &str, dom: Term, body: Term) -> Term {
        Term(Node::Lam(name.to_string(), Box::new(dom), Box::new(body)))
    }

    /// `f a`.
    pub fn app(f: Term, a: Term) -> Term {
        Term(Node::App(Box::new(f), Box::new(a)))
    }

    /// The type of the naturals.
    pub fn nat() -> Term {
        Term(Node::Nat)
    }

    /// A type declared in the kernel's inductive environment, by name.
    pub fn declared(name: &str) -> Term {
        Term(Node::Declared(name.to_string()))
    }

    /// A constructor of a declared type, applied to its arguments.
    pub fn ctor(name: &str, args: Vec<Term>) -> Term {
        Term(Node::Ctor(name.to_string(), args))
    }

    /// `a + b` on the naturals.
    ///
    /// `plus` and `times` rather than `add` and `mul`: these build the syntax
    /// node, they do not add two terms the way `std::ops::Add` would, and a
    /// constructor named after the operator is a constructor that reads as one.
    pub fn plus(a: Term, b: Term) -> Term {
        Term(Node::Add(Box::new(a), Box::new(b)))
    }

    /// `a * b` on the naturals.
    pub fn times(a: Term, b: Term) -> Term {
        Term(Node::Mul(Box::new(a), Box::new(b)))
    }

    /// The eliminator of the built-in naturals.
    pub fn nat_rec(motive: Term, zero: Term, case: NatCase, scrutinee: Term) -> Term {
        Term(Node::NatRec(
            Box::new(motive),
            Box::new(zero),
            Box::new(case),
            Box::new(scrutinee),
        ))
    }

    /// The quotient of a type by a relation.
    pub fn quot(a: Term, r: Term) -> Term {
        Term(Node::Quot(Box::new(a), Box::new(r)))
    }

    /// The class of a value in a quotient.
    pub fn mk(a: Term, r: Term, x: Term) -> Term {
        Term(Node::Mk(Box::new(a), Box::new(r), Box::new(x)))
    }

    /// Two related values have equal classes.
    pub fn sound(a: Term, r: Term, x: Term, y: Term, p: Term) -> Term {
        Term(Node::Sound(
            Box::new(a),
            Box::new(r),
            Box::new(x),
            Box::new(y),
            Box::new(p),
        ))
    }

    /// A function out of a quotient, with the proof that it respects the relation.
    pub fn lift(a: Term, r: Term, b: Term, f: Term, respect: Term, q: Term) -> Term {
        Term(Node::Lift(
            Box::new(a),
            Box::new(r),
            Box::new(b),
            Box::new(f),
            Box::new(respect),
            Box::new(q),
        ))
    }

    /// The identity type at a type and two values of it.
    pub fn id(a: Term, x: Term, y: Term) -> Term {
        Term(Node::Id(Box::new(a), Box::new(x), Box::new(y)))
    }

    /// The proof that a term is itself.
    pub fn refl(a: Term) -> Term {
        Term(Node::Refl(Box::new(a)))
    }

    /// The eliminator of the identity type: a motive, its value at `refl`, and the
    /// identity it is applied to.
    pub fn j(motive: Term, base: Term, b: Term, p: Term) -> Term {
        Term(Node::J(
            Box::new(motive),
            Box::new(base),
            Box::new(b),
            Box::new(p),
        ))
    }

    /// `ap`: the same function applied to two equal arguments gives two equal
    /// results, `Id B (f x) (f y)` from `Id A x y`.
    ///
    /// It is derived and not a rule: it is `J` with the motive `λ (z : A). λ (q :
    /// Id A x z). Id B (f x) (f z)` and the base `refl (f x)`. Nothing here is
    /// trusted beyond the eliminator the layer already has.
    pub fn ap(
        f: &Term,
        a_ty: &Term,
        b_ty: &Term,
        x: &Term,
        y: &Term,
        p: &Term,
    ) -> Term {
        let z = KTerm::var("__z");
        let motive = Term::lam(
            "__z",
            a_ty.clone(),
            Term::lam(
                "__q",
                Term::id(a_ty.clone(), x.clone(), z.clone()),
                Term::id(
                    b_ty.clone(),
                    Term::app(f.clone(), x.clone()),
                    Term::app(f.clone(), z.clone()),
                ),
            ),
        );
        Term::j(
            motive,
            Term::refl(Term::app(f.clone(), x.clone())),
            y.clone(),
            p.clone(),
        )
    }

    /// The eliminator of a declared type: a motive, one case per constructor, and
    /// the value being eliminated.
    pub fn rec(motive: Term, cases: Vec<Case>, scrutinee: Term) -> Term {
        Term(Node::Rec(Box::new(motive), cases, Box::new(scrutinee)))
    }

    /// A numeral, of type `Nat`.
    pub fn lit(n: u128) -> Term {
        Term(Node::Lit(n))
    }

    /// The successor of a natural.
    pub fn succ(t: Term) -> Term {
        Term(Node::Succ(Box::new(t)))
    }

    /// A proposition of the kernel, as a type of sort `Prop`.
    pub fn prop(p: Prop) -> Term {
        Term(Node::Prop(p))
    }

    /// A kernel theorem, as a proof of its conclusion.
    ///
    /// Refused when the theorem carries a hypothesis - its conclusion holds under
    /// that hypothesis and not on its own - and when the conclusion has a free
    /// variable, because then the theorem is about a variable and the atom would
    /// be a proof about every term at once. Both refusals are the whole of what
    /// keeps this atom honest: a `Proof` is closed, so a substitution never has to
    /// look inside one.
    pub fn proof(t: &Thm) -> Result<Term, Error> {
        if !t.hyps().is_empty() {
            return Err(Error::Shape(
                "proof: the theorem carries hypotheses, so it is not a proof of its conclusion alone",
            ));
        }
        if !peano::free_vars(t.concl()).is_empty() {
            return Err(Error::Shape(
                "proof: the theorem's conclusion has a free variable, so the proof is about a variable",
            ));
        }
        Ok(Term(Node::Proof(t.concl().clone())))
    }

    /// A kernel `All` theorem, as a proof of `Π (x : Nat). Prop(body)`.
    ///
    /// This is the bridge from the kernel's universal to the Pi: the kernel's
    /// quantifier is over the naturals and its statement is a `Prop`, so the
    /// theorem is exactly an inhabitant of that Pi. The body may mention the name
    /// the universal binds and nothing else, for the same reason `proof` refuses
    /// an open conclusion.
    pub fn all(t: &Thm) -> Result<Term, Error> {
        if !t.hyps().is_empty() {
            return Err(Error::Shape(
                "all: the theorem carries hypotheses, so its statement is conditional",
            ));
        }
        let (name, body) = match t.concl() {
            Prop::All(name, body) => (name, body),
            _ => return Err(Error::Shape("all: the theorem is not a universal")),
        };
        if peano::free_vars(body).iter().any(|v| v != name) {
            return Err(Error::Shape(
                "all: the body has a free variable other than the one it binds",
            ));
        }
        Ok(Term(Node::All(name.clone(), body.clone())))
    }

    /// The shape of this term.
    pub fn node(&self) -> &Node {
        &self.0
    }
}

/// The local variables a term is checked under, each with its type.
///
/// Shadowing is allowed and the latest binding of a name wins, the way a reader of
/// `Π (x : Nat). Π (x : Prop). ...` reads it.
#[derive(Clone, Default, Debug)]
pub struct Ctx {
    vars: Vec<(String, Term)>,
    env: crate::data::Env,
}

impl Ctx {
    /// The empty context.
    pub fn new() -> Ctx {
        Ctx::default()
    }

    /// A context that knows the declared types of an environment, so a
    /// constructor or an eliminator can be typed against it.
    pub fn with_env(env: crate::data::Env) -> Ctx {
        Ctx {
            vars: Vec::new(),
            env,
        }
    }

    /// The declared types this context is typed in.
    pub fn env(&self) -> &crate::data::Env {
        &self.env
    }

    /// This context with one more variable bound, shadowing an older binding of
    /// the same name.
    pub fn bind(&self, name: &str, ty: Term) -> Ctx {
        let mut next = self.clone();
        next.vars.push((name.to_string(), ty));
        next
    }

    /// The type of `name`, the latest binding first.
    pub fn lookup(&self, name: &str) -> Option<&Term> {
        self.vars
            .iter()
            .rev()
            .find(|(bound, _)| bound == name)
            .map(|(_, ty)| ty)
    }
}

/// `imax u v`: the level of a Pi whose domain and codomain sit at `u` and `v`.
///
/// A codomain in `Prop` (level 0) makes the Pi a proposition whatever the domain
/// is, and that clause is the whole of impredicativity. Every other pair is the
/// larger of the two.
fn imax(u: u64, v: u64) -> u64 {
    if v == 0 { 0 } else { u.max(v) }
}

/// The sort of `t`, or `msg` when `t` is not a type at all.
fn sort_of(ctx: &Ctx, t: &Term, msg: &'static str) -> Result<Sort, Error> {
    match infer(ctx, t)?.node() {
        Node::Sort(s) => Ok(*s),
        _ => Err(Error::Shape(msg)),
    }
}

/// The type of `t`, or the step that fails.
///
/// The three rules that make a type - a sort, a Pi, and the two atoms that carry a
/// kernel proposition - are the only places a sort is produced. A lambda is
/// inferred too, because it carries its domain: without the annotation there
/// would be nothing to infer it from.
pub fn infer(ctx: &Ctx, t: &Term) -> Result<Term, Error> {
    match t.node() {
        Node::Var(name) => ctx
            .lookup(name)
            .cloned()
            .ok_or(Error::Shape("infer: the variable is not bound in the context")),
        Node::Sort(s) => Ok(Term::sort(
            s.next()
                .ok_or(Error::Numeral("infer: no sort above the largest level"))?,
        )),
        Node::Nat | Node::Declared(..) => Ok(Term::sort(Sort::Type(0))),
        Node::Lit(..) => Ok(Term::nat()),
        Node::Succ(a) => {
            check(ctx, a, &Term::nat())?;
            Ok(Term::nat())
        }
        Node::Prop(..) => Ok(Term::sort(Sort::Prop)),
        Node::Proof(p) => Ok(Term::prop(p.clone())),
        Node::All(name, body) => Ok(Term::pi(name, Term::nat(), Term::prop((**body).clone()))),
        Node::Pi(name, dom, cod) => {
            let u = sort_of(ctx, dom, "infer: the domain of a Pi is not a type")?;
            let under = ctx.bind(name, (**dom).clone());
            let v = sort_of(&under, cod, "infer: the codomain of a Pi is not a type")?;
            let level = imax(u.level(), v.level());
            Ok(Term::sort(Sort::at(level).ok_or(Error::Numeral(
                "infer: the Pi's level is above the largest one",
            ))?))
        }
        Node::Lam(name, dom, body) => {
            sort_of(ctx, dom, "infer: the domain of a lambda is not a type")?;
            let under = ctx.bind(name, (**dom).clone());
            let ty = infer(&under, body)?;
            sort_of(&under, &ty, "infer: the body's type is not a type")?;
            Ok(Term::pi(name, (**dom).clone(), ty))
        }
        Node::App(f, a) => {
            let ft = normalize(&infer(ctx, f)?)?;
            let (name, dom, cod) = match ft.node() {
                Node::Pi(name, dom, cod) => (name, dom, cod),
                _ => return Err(Error::Shape("infer: the function's type is not a Pi")),
            };
            check(ctx, a, dom)?;
            subst_term(cod, name, a)
        }
        Node::Add(a, b) | Node::Mul(a, b) => {
            check(ctx, a, &Term::nat())?;
            check(ctx, b, &Term::nat())?;
            Ok(Term::nat())
        }
        Node::NatRec(motive, zero, case, scrutinee) => {
            check(ctx, scrutinee, &Term::nat())?;
            let (x, dom, cod) = match motive.node() {
                Node::Lam(x, dom, cod) => (x.clone(), (**dom).clone(), (**cod).clone()),
                _ => {
                    return Err(Error::Shape(
                        "infer: the eliminator's motive is not a lambda",
                    ))
                }
            };
            if normalize(&dom)? != Term::nat() {
                return Err(Error::Shape(
                    "infer: the motive of a recursion on the naturals is not over the naturals",
                ));
            }
            sort_of(
                &ctx.bind(&x, Term::nat()),
                &cod,
                "infer: the motive's body is not a type",
            )?;
            check(ctx, zero, &subst_term(&cod, &x, &Term::lit(0))?)?;
            let under = ctx
                .bind(&case.binder, Term::nat())
                .bind(&case.ih, subst_term(&cod, &x, &KTerm::var(&case.binder))?);
            let succ = Term::succ(KTerm::var(&case.binder));
            check(&under, &case.body, &subst_term(&cod, &x, &succ)?)?;
            subst_term(&cod, &x, scrutinee)
        }
        Node::Ctor(name, args) => {
            let (sig, ctor) = ctor_of(ctx.env(), name)?;
            if args.len() != ctor.args.len() {
                return Err(Error::Shape(
                    "infer: the constructor is applied to a different number of arguments",
                ));
            }
            for (arg, ty) in args.iter().zip(ctor.args.iter()) {
                check(ctx, arg, &ty_to_term(ty, &sig)?)?;
            }
            Ok(Term::declared(&sig.name))
        }
        Node::Rec(motive, cases, scrutinee) => {
            let sty = normalize(&infer(ctx, scrutinee)?)?;
            let ind = match sty.node() {
                Node::Declared(name) => name.clone(),
                _ => {
                    return Err(Error::Shape(
                        "infer: the eliminated value is not of a declared type",
                    ))
                }
            };
            let sig = ctx.env().signature(&ind).cloned().ok_or(Error::Shape(
                "infer: the eliminated type is not declared in this context",
            ))?;
            if cases.len() != sig.ctors.len() {
                return Err(Error::Shape(
                    "infer: the eliminator needs one case per constructor",
                ));
            }
            let (x, dom, cod) = match motive.node() {
                Node::Lam(x, dom, cod) => (x.clone(), (**dom).clone(), (**cod).clone()),
                _ => {
                    return Err(Error::Shape(
                        "infer: the eliminator's motive is not a lambda",
                    ))
                }
            };
            if normalize(&dom)? != Term::declared(&ind) {
                return Err(Error::Shape(
                    "infer: the motive's domain is not the eliminated type",
                ));
            }
            // The motive is a function to a type: its body, under its own binder,
            // has to be a sort.
            let mty = infer(ctx, motive)?;
            let mcod = match mty.node() {
                Node::Pi(_, _, cod) => (**cod).clone(),
                _ => {
                    return Err(Error::Shape(
                        "infer: the eliminator's motive is not a function",
                    ))
                }
            };
            sort_of(
                &ctx.bind(&x, dom.clone()),
                &mcod,
                "infer: the motive's body is not a type",
            )?;
            for (case, ctor) in cases.iter().zip(sig.ctors.iter()) {
                if case.ctor != ctor.name {
                    return Err(Error::Shape(
                        "infer: the cases are not in the signature's constructor order",
                    ));
                }
                let recursive = sig.recursive_args(ctor);
                if case.ihs.len() != recursive.len() {
                    return Err(Error::Shape(
                        "infer: a case names one induction hypothesis per recursive argument, and \
                         this one does not",
                    ));
                }
                if case.ihs.iter().map(|(i, _)| *i).ne(recursive.iter().copied()) {
                    return Err(Error::Shape(
                        "infer: a case's induction hypotheses are not for the recursive arguments \
                         of its constructor",
                    ));
                }
                if case.binders.len() != ctor.args.len() {
                    return Err(Error::Shape(
                        "infer: a case binds a different number of arguments than its constructor",
                    ));
                }
                let mut under = ctx.clone();
                for (b, ty) in case.binders.iter().zip(ctor.args.iter()) {
                    under = under.bind(b, ty_to_term(ty, &sig)?);
                }
                let at = Term::ctor(
                    &ctor.name,
                    case.binders.iter().map(|b| KTerm::var(b)).collect(),
                );
                let expected = subst_term(&cod, &x, &at)?;
                // The hypothesis for a recursive argument is the motive at that
                // argument: the value it stands for is a strict subterm, which is
                // what the signature's positivity check is there to guarantee.
                for (i, ih) in case.ihs.iter() {
                    let arg = KTerm::var(&case.binders[*i]);
                    let ih_ty = subst_term(&cod, &x, &arg)?;
                    under = under.bind(ih, ih_ty);
                }
                check(&under, &case.body, &expected)?;
            }
            subst_term(&cod, &x, scrutinee)
        }
        Node::Quot(a, r) => {
            let sort = sort_of(ctx, a, "infer: the quotient is not of a type")?;
            check(ctx, r, &relation_ty(a))?;
            Ok(Term::sort(sort))
        }
        Node::Sound(a, r, x, y, p) => {
            check(ctx, x, a)?;
            check(ctx, y, a)?;
            let at = Term::app(
                Term::app((**r).clone(), (**x).clone()),
                (**y).clone(),
            );
            check(ctx, p, &at)?;
            Ok(Term::id(
                Term::quot((**a).clone(), (**r).clone()),
                Term::mk((**a).clone(), (**r).clone(), (**x).clone()),
                Term::mk((**a).clone(), (**r).clone(), (**y).clone()),
            ))
        }
        Node::Mk(a, r, x) => {
            sort_of(ctx, a, "infer: the quotient is not of a type")?;
            check(ctx, x, a)?;
            Ok(Term::quot((**a).clone(), (**r).clone()))
        }
        Node::Lift(a, r, b, f, respect, q) => {
            let fty = Term::pi("__x", (**a).clone(), (**b).clone());
            check(ctx, f, &fty)?;
            check(ctx, q, &Term::quot((**a).clone(), (**r).clone()))?;
            let respect_ty = Term::pi(
                "__x",
                (**a).clone(),
                Term::pi(
                    "__y",
                    (**a).clone(),
                    Term::pi(
                        "__p",
                        Term::id((**a).clone(), KTerm::var("__x"), KTerm::var("__y")),
                        Term::id(
                            (**b).clone(),
                            Term::app((**f).clone(), KTerm::var("__x")),
                            Term::app((**f).clone(), KTerm::var("__y")),
                        ),
                    ),
                ),
            );
            check(ctx, respect, &respect_ty)?;
            Ok((**b).clone())
        }
        Node::Id(a, x, y) => {
            let ty = sort_of(ctx, a, "infer: the identity type is not indexed by a type")?;
            check(ctx, x, a)?;
            check(ctx, y, a)?;
            Ok(Term::sort(ty))
        }
        Node::Refl(t) => {
            let ty = infer(ctx, t)?;
            Ok(Term::id(ty, (**t).clone(), (**t).clone()))
        }
        Node::J(motive, base, b, p) => {
            // The motive is a term, and its body is the family: `λ (x : A). λ (q :
            // Id A a x). T`. Its type is only what says the shape is a family.
            let (xname, xdom, inner) = match motive.node() {
                Node::Lam(n, d, body) => (n.clone(), (**d).clone(), (**body).clone()),
                _ => {
                    return Err(Error::Shape(
                        "infer: the identity eliminator's motive is not a lambda",
                    ))
                }
            };
            let (pname, pdom, cod) = match inner.node() {
                Node::Lam(n, d, body) => (n.clone(), (**d).clone(), (**body).clone()),
                _ => {
                    return Err(Error::Shape(
                        "infer: the identity eliminator's motive does not take the identity",
                    ))
                }
            };
            sort_of(
                &ctx.bind(&xname, xdom.clone()).bind(&pname, pdom.clone()),
                &cod,
                "infer: the identity eliminator's motive does not end in a type",
            )?;
            // `pdom` is `Id A a x`, which fixes the type and the start of the
            // identity the eliminator is about.
            let (a_ty, a_start) = match pdom.node() {
                Node::Id(t, l, _) => ((**t).clone(), (**l).clone()),
                _ => {
                    return Err(Error::Shape(
                        "infer: the identity eliminator's second binder is not an identity",
                    ))
                }
            };
            let pt = normalize(&infer(ctx, p)?)?;
            let p_ty = match pt.node() {
                Node::Id(t, _, _) => (**t).clone(),
                _ => {
                    return Err(Error::Shape(
                        "infer: the identity eliminator is applied to something that is not an identity",
                    ))
                }
            };
            if !def_eq(&p_ty, &a_ty)? {
                return Err(Error::Shape(
                    "infer: the identity is at a different type than the motive's",
                ));
            }
            check(ctx, b, &p_ty)?;
            // The motive's second domain, read at the value the identity ends at.
            let pdom_at_b = subst_term(&pdom, &xname, b)?;
            if !def_eq(
                &normalize(&pdom_at_b)?,
                &Term::id(a_ty.clone(), a_start.clone(), (**b).clone()),
            )? {
                return Err(Error::Shape(
                    "infer: the identity does not match the motive's index",
                ));
            }
            // The base is the motive at the start of the identity, and at `refl`.
            let at_start = Term::app(
                Term::app((**motive).clone(), a_start.clone()),
                Term::refl(a_start.clone()),
            );
            check(ctx, base, &at_start)?;
            let at_b = subst_term(&cod, &pname, p)?;
            subst_term(&at_b, &xname, b)
        }
    }
}

/// The type a quotient's relation has to have: `A -> A -> Type 0`.
fn relation_ty(a: &Term) -> Term {
    Term::pi(
        "__x",
        a.clone(),
        Term::pi(
            "__y",
            a.clone(),
            Term::sort(Sort::Type(0)),
        ),
    )
}

/// The signature and constructor a constructor name belongs to.
fn ctor_of(
    env: &crate::data::Env,
    name: &str,
) -> Result<(crate::data::Signature, crate::data::Ctor), Error> {
    for sig in env.signatures() {
        if let Some(ctor) = sig.ctor(name) {
            return Ok((sig.clone(), ctor.clone()));
        }
    }
    Err(Error::Shape(
        "infer: no declared type has a constructor with this name",
    ))
}

/// A constructor's argument type as a type of this layer.
fn ty_to_term(ty: &crate::data::Ty, sig: &crate::data::Signature) -> Result<Term, Error> {
    match ty {
        crate::data::Ty::Nat => Ok(Term::nat()),
        crate::data::Ty::SelfType => Ok(Term::declared(&sig.name)),
        crate::data::Ty::Named(name, args) => {
            // The layer names a declared type and has no way to carry its
            // parameters, so a type applied to arguments is refused rather than read
            // as the bare name: `List Nat` and `List Bool` would be one type, and the
            // day a real parameterised type arrives (`Quot R`) that is a direct road
            // to `False`.
            if !args.is_empty() {
                return Err(Error::Shape(
                    "pi: a declared type applied to arguments is not bridged yet, and this refuses rather than dropping them",
                ));
            }
            Ok(Term::declared(name))
        }
        crate::data::Ty::Arrow(a, b) => Ok(Term::pi(
            "_",
            ty_to_term(a, sig)?,
            ty_to_term(b, sig)?,
        )),
        crate::data::Ty::Param(_) => Err(Error::Shape(
            "pi: a constructor argument that is a type parameter is not bridged yet",
        )),
    }
}

/// Does `t` have type `ty`?
///
/// A lambda is checked against a Pi, which is where the dependent part lives: the
/// codomain is read at the lambda's own binder before the body is checked.
/// Everything else is inferred and compared up to definitional equality.
pub fn check(ctx: &Ctx, t: &Term, ty: &Term) -> Result<(), Error> {
    if let Node::Lam(name, dom, body) = t.node() {
        let ty = normalize(ty)?;
        let (pname, pdom, pcod) = match ty.node() {
            Node::Pi(pname, pdom, pcod) => (pname, pdom, pcod),
            _ => return Err(Error::Shape("check: a lambda is checked against a Pi")),
        };
        if !def_eq(dom, pdom)? {
            return Err(Error::Mismatch(
                "check: the lambda's domain is not the Pi's domain",
            ));
        }
        // The Pi binds one name and the lambda binds another; the body is checked
        // against the codomain read at the lambda's binder.
        let cod = subst_term(pcod, pname, &KTerm::var(name))?;
        let under = ctx.bind(name, (**dom).clone());
        return check(&under, body, &cod);
    }
    let it = infer(ctx, t)?;
    if def_eq(&it, ty)? {
        Ok(())
    } else {
        Err(Error::Mismatch("check: the term's type is not the one required"))
    }
}

/// `t[name := with]`, renaming a binder to a fresh name when it would capture.
///
/// A binder that shadows the name stops the substitution, which is what makes the
/// result capture-free. When the term being substituted mentions the binder, the
/// binder is renamed first, to a name that occurs nowhere in either term, so the
/// rename itself cannot capture.
pub fn subst_term(t: &Term, name: &str, with: &Term) -> Result<Term, Error> {
    match t.node() {
        Node::Var(v) if v == name => Ok(with.clone()),
        Node::Var(..)
        | Node::Sort(..)
        | Node::Nat
        | Node::Declared(..)
        | Node::Lit(..)
        | Node::Proof(..) => Ok(t.clone()),
        Node::Succ(a) => Ok(Term::succ(subst_term(a, name, with)?)),
        Node::App(f, a) => Ok(Term::app(
            subst_term(f, name, with)?,
            subst_term(a, name, with)?,
        )),
        Node::Prop(p) => Ok(Term::prop(kernel::subst_var(p, name, &expr_of(with)?)?)),
        Node::Add(a, b) => Ok(Term::plus(
            subst_term(a, name, with)?,
            subst_term(b, name, with)?,
        )),
        Node::Mul(a, b) => Ok(Term::times(
            subst_term(a, name, with)?,
            subst_term(b, name, with)?,
        )),
        Node::NatRec(motive, zero, case, scrutinee) => {
            let motive = subst_term(motive, name, with)?;
            let zero = subst_term(zero, name, with)?;
            let scrutinee = subst_term(scrutinee, name, with)?;
            let body = if case.binder == name || case.ih == name {
                case.body.clone()
            } else {
                subst_term(&case.body, name, with)?
            };
            Ok(Term::nat_rec(
                motive,
                zero,
                NatCase {
                    binder: case.binder.clone(),
                    ih: case.ih.clone(),
                    body,
                },
                scrutinee,
            ))
        }
        Node::Quot(a, r) => Ok(Term::quot(
            subst_term(a, name, with)?,
            subst_term(r, name, with)?,
        )),
        Node::Sound(a, r, x, y, p) => Ok(Term::sound(
            subst_term(a, name, with)?,
            subst_term(r, name, with)?,
            subst_term(x, name, with)?,
            subst_term(y, name, with)?,
            subst_term(p, name, with)?,
        )),
        Node::Mk(a, r, x) => Ok(Term::mk(
            subst_term(a, name, with)?,
            subst_term(r, name, with)?,
            subst_term(x, name, with)?,
        )),
        Node::Lift(a, r, b, f, respect, q) => Ok(Term::lift(
            subst_term(a, name, with)?,
            subst_term(r, name, with)?,
            subst_term(b, name, with)?,
            subst_term(f, name, with)?,
            subst_term(respect, name, with)?,
            subst_term(q, name, with)?,
        )),
        Node::Id(a, x, y) => Ok(Term::id(
            subst_term(a, name, with)?,
            subst_term(x, name, with)?,
            subst_term(y, name, with)?,
        )),
        Node::Refl(t) => Ok(Term::refl(subst_term(t, name, with)?)),
        Node::J(motive, base, b, p) => Ok(Term::j(
            subst_term(motive, name, with)?,
            subst_term(base, name, with)?,
            subst_term(b, name, with)?,
            subst_term(p, name, with)?,
        )),
        Node::Ctor(n, args) => Ok(Term::ctor(
            n,
            args.iter()
                .map(|a| subst_term(a, name, with))
                .collect::<Result<Vec<_>, Error>>()?,
        )),
        Node::Rec(motive, cases, scrutinee) => {
            let motive = subst_term(motive, name, with)?;
            let scrutinee = subst_term(scrutinee, name, with)?;
            let mut out = Vec::with_capacity(cases.len());
            for case in cases {
                let shadowed = case.binders.iter().any(|b| b == name)
                    || case.ihs.iter().any(|(_, ih)| ih == name);
                let body = if shadowed {
                    case.body.clone()
                } else {
                    subst_term(&case.body, name, with)?
                };
                out.push(Case {
                    ctor: case.ctor.clone(),
                    binders: case.binders.clone(),
                    ihs: case.ihs.clone(),
                    body,
                });
            }
            Ok(Term::rec(motive, out, scrutinee))
        }
        Node::All(x, body) => {
            if x == name {
                return Ok(t.clone());
            }
            let inside = expr_of(with)?;
            if !occurs(with, x) {
                return Ok(Term(Node::All(
                    x.clone(),
                    Box::new(kernel::subst_var(body, name, &inside)?),
                )));
            }
            let fresh = fresh_name(x, &[with, t]);
            let renamed = kernel::subst_var(body, x, &KTerm::var(&fresh))?;
            Ok(Term(Node::All(
                fresh,
                Box::new(kernel::subst_var(&renamed, name, &inside)?),
            )))
        }
        Node::Pi(x, dom, cod) => {
            let (binder, d, c) = subst_under(x, dom, cod, name, with)?;
            Ok(Term::pi(&binder, d, c))
        }
        Node::Lam(x, dom, body) => {
            let (binder, d, b) = subst_under(x, dom, body, name, with)?;
            Ok(Term::lam(&binder, d, b))
        }
    }
}

/// A Π or a λ under a substitution: the binder (renamed when it would capture),
/// the domain and the body. The domain sits outside the binder and is always
/// substituted; the body only when the binder is not the name being replaced.
///
/// The binder comes back out because a rename has to be written into the term
/// that is rebuilt around it. Returning only the two children renamed the body
/// and left the binder where it was, which is a capture: `(λ x. λ y. x) y`
/// normalised to `λ y. y`, and the free `y` became the bound one.
fn subst_under(
    binder: &str,
    dom: &Term,
    body: &Term,
    name: &str,
    with: &Term,
) -> Result<(String, Term, Term), Error> {
    if binder == name {
        return Ok((binder.to_string(), dom.clone(), body.clone()));
    }
    let dom = subst_term(dom, name, with)?;
    if !occurs(with, binder) {
        return Ok((binder.to_string(), dom, subst_term(body, name, with)?));
    }
    let fresh = fresh_name(binder, &[with, body]);
    let renamed = subst_term(body, binder, &KTerm::var(&fresh))?;
    Ok((fresh, dom, subst_term(&renamed, name, with)?))
}

/// Does `name` occur anywhere in `t`, free or bound?
///
/// Free is the question capture asks; free or bound is the question a *fresh* name
/// asks, and a fresh name has to answer the second one. One function answers both
/// because the conservative answer is the safe one for each: a binder renamed when
/// it did not need to be is still correct, a binder not renamed when it did is a
/// captured term.
fn occurs(t: &Term, name: &str) -> bool {
    match t.node() {
        Node::Var(v) => v == name,
        Node::Sort(_) | Node::Nat | Node::Declared(_) | Node::Lit(_) | Node::Proof(_) => false,
        Node::Succ(a) => occurs(a, name),
        Node::App(f, a) => occurs(f, name) || occurs(a, name),
        Node::Pi(x, dom, cod) => x == name || occurs(dom, name) || occurs(cod, name),
        Node::Lam(x, dom, body) => x == name || occurs(dom, name) || occurs(body, name),
        Node::Prop(p) => peano::free_vars(p).iter().any(|v| v == name),
        Node::All(x, body) => x == name || peano::free_vars(body).iter().any(|v| v == name),
        Node::Add(a, b) | Node::Mul(a, b) => occurs(a, name) || occurs(b, name),
        Node::NatRec(motive, zero, case, scrutinee) => {
            occurs(motive, name)
                || occurs(zero, name)
                || occurs(scrutinee, name)
                || occurs(&case.body, name)
        }
        Node::Quot(a, r) => occurs(a, name) || occurs(r, name),
        Node::Mk(a, r, x) => occurs(a, name) || occurs(r, name) || occurs(x, name),
        Node::Sound(a, r, x, y, p) => {
            occurs(a, name)
                || occurs(r, name)
                || occurs(x, name)
                || occurs(y, name)
                || occurs(p, name)
        }
        Node::Lift(a, r, b, f, respect, q) => {
            occurs(a, name)
                || occurs(r, name)
                || occurs(b, name)
                || occurs(f, name)
                || occurs(respect, name)
                || occurs(q, name)
        }
        Node::Id(a, x, y) => occurs(a, name) || occurs(x, name) || occurs(y, name),
        Node::Refl(t) => occurs(t, name),
        Node::J(motive, base, b, p) => {
            occurs(motive, name) || occurs(base, name) || occurs(b, name) || occurs(p, name)
        }
        Node::Ctor(_, args) => args.iter().any(|a| occurs(a, name)),
        Node::Rec(motive, cases, scrutinee) => {
            occurs(motive, name)
                || occurs(scrutinee, name)
                || cases.iter().any(|c| occurs(&c.body, name))
        }
    }
}

/// A name that occurs in none of `terms`, derived from `base` so that two runs on
/// the same input agree.
fn fresh_name(base: &str, terms: &[&Term]) -> String {
    let mut n = 0u32;
    loop {
        let candidate = format!("{base}#{n}");
        if !terms.iter().any(|t| occurs(t, &candidate)) {
            return candidate;
        }
        n += 1;
    }
}

/// The kernel term a Π-layer term stands for inside an embedded proposition.
///
/// Only the three shapes the kernel's `Term` has are accepted. A lambda or a Pi
/// inside a proposition is not a natural-number term, so it is refused rather than
/// guessed at.
fn expr_of(t: &Term) -> Result<Term, Error> {
    match t.node() {
        Node::Var(v) => Ok(KTerm::var(v)),
        Node::Lit(n) => Ok(Term::lit(*n)),
        Node::Succ(a) => Ok(Term::Succ(Box::new(expr_of(a)?))),
        // A constructor of a declared type is a kernel symbol, so a term built
        // from constructors is a kernel term.
        Node::Ctor(name, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(expr_of(a)?);
            }
            Ok(Term::sym(name.clone(), out))
        }
        _ => Err(Error::Shape(
            "subst: only a variable, a numeral, a successor or a constructor goes into an embedded proposition",
        )),
    }
}

/// The numeral a term stands for, when it is a numeral written either way.
fn as_numeral(t: &Term) -> Option<u128> {
    match t.node() {
        Node::Lit(n) => Some(*n),
        Node::Succ(a) => as_numeral(a).map(|n| n + 1),
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// `t` in beta-normal form, or a refusal when the budget runs out.
pub fn normalize(t: &Term) -> Result<Term, Error> {
    let mut fuel = NORMALIZE_FUEL;
    normalize_in(t, &mut fuel)
}

fn normalize_in(t: &Term, fuel: &mut u32) -> Result<Term, Error> {
    // The head of the term is walked in a loop and not by a recursive call on the
    // reduced term: a reduction that keeps its own shape - `(λ x. x x) (λ x. x x)`
    // is the smallest one - would otherwise spend a stack frame per step and
    // overflow long before the budget ran out. Measured on the tree this was
    // written on: the recursive version aborted the test binary with SIGABRT at
    // 200,000 steps of budget, and the loop refuses at the same budget.
    let mut current = t.clone();
    loop {
        spend(fuel)?;
        let next: Term = match current.node() {
            Node::App(f, a) => {
                let f = normalize_in(f, fuel)?;
                let a = normalize_in(a, fuel)?;
                match f.node() {
                    Node::Lam(name, _, body) => subst_term(body, name, &a)?,
                    _ => return Ok(Term::app(f, a)),
                }
            }
            Node::Pi(x, dom, cod) => {
                return Ok(Term::pi(
                    x,
                    normalize_in(dom, fuel)?,
                    normalize_in(cod, fuel)?,
                ))
            }
            Node::Lam(x, dom, body) => {
                return Ok(Term::lam(
                    x,
                    normalize_in(dom, fuel)?,
                    normalize_in(body, fuel)?,
                ))
            }
            Node::Succ(a) => return Ok(Term::succ(normalize_in(a, fuel)?)),
            Node::Var(..)
            | Node::Sort(..)
            | Node::Nat
            | Node::Declared(..)
            | Node::Lit(..)
            | Node::Prop(..)
            | Node::Proof(..)
            | Node::All(..)
            | Node::Ctor(..)
            | Node::Quot(..)
            | Node::Mk(..)
            // `sound` is a proof and not a class: it never reduces, and that is the
            // constraint that keeps the quotient sound. If it reduced, `lift` would
            // be defined on a proof whose two sides are different classes and the
            // respect argument would be decoration.
            | Node::Sound(..) => return Ok(current.clone()),
            Node::Lift(a, r, b, f, respect, q) => {
                let q = normalize_in(q, fuel)?;
                // The computation rule of the quotient: a function out of it, at a
                // class, is the function at the value the class was built from.
                match q.node() {
                    Node::Mk(_, _, at) => Term::app((**f).clone(), (**at).clone()),
                    _ => {
                        return Ok(Term::lift(
                            (**a).clone(),
                            (**r).clone(),
                            (**b).clone(),
                            (**f).clone(),
                            (**respect).clone(),
                            q,
                        ))
                    }
                }
            }
            // `refl` carries a term, and two proofs of the same identity are the
            // same proof when the terms they carry are the same term. So the term is
            // normalized and the node is returned rather than looped, for the reason
            // the `Id` arm gives. This came from a test: with `refl` left alone,
            // `ap S (refl 0)` did not compare equal to `refl (S 0)`.
            Node::Refl(t) => return Ok(Term::refl(normalize_in(t, fuel)?)),
            // The identity type is not an atom: its three parts are terms, and two
            // identities are the same type only when their parts reduce to the same
            // terms. `refl` is an atom, because it carries a term and no reduction.
            Node::Id(a, x, y) => {
                return Ok(Term::id(
                    normalize_in(a, fuel)?,
                    normalize_in(x, fuel)?,
                    normalize_in(y, fuel)?,
                ))
            }
            Node::J(motive, base, b, p) => {
                let p = normalize_in(p, fuel)?;
                // The eliminator at `refl` is the base: that is the whole content of
                // the rule, and the reason the identity type is not a new axiom.
                match p.node() {
                    Node::Refl(t) => {
                        let _ = t;
                        let _ = b;
                        (**base).clone()
                    }
                    _ => {
                        return Ok(Term::j(
                            (**motive).clone(),
                            (**base).clone(),
                            (**b).clone(),
                            p,
                        ))
                    }
                }
            }
            Node::Add(a, b) => {
                let a = normalize_in(a, fuel)?;
                let b = normalize_in(b, fuel)?;
                match (as_numeral(&a), as_numeral(&b)) {
                    (Some(x), Some(y)) => Term::lit(x.saturating_add(y)),
                    _ => return Ok(Term::plus(a, b)),
                }
            }
            Node::Mul(a, b) => {
                let a = normalize_in(a, fuel)?;
                let b = normalize_in(b, fuel)?;
                match (as_numeral(&a), as_numeral(&b)) {
                    (Some(x), Some(y)) => Term::lit(x.saturating_mul(y)),
                    _ => return Ok(Term::times(a, b)),
                }
            }
            Node::NatRec(motive, zero, case, scrutinee) => {
                let scrutinee = normalize_in(scrutinee, fuel)?;
                // A numeral and a successor are the same value here: `Lit(3)` is
                // `S(S(S(0)))` written short, and the recursion reads both.
                let predecessor = match scrutinee.node() {
                    Node::Lit(0) => None,
                    Node::Lit(n) => Some(Term::lit(n - 1)),
                    Node::Succ(t) => Some((**t).clone()),
                    _ => {
                        return Ok(Term::nat_rec(
                            (**motive).clone(),
                            (**zero).clone(),
                            (**case).clone(),
                            scrutinee,
                        ))
                    }
                };
                match predecessor {
                    None => (**zero).clone(),
                    Some(t) => {
                        let ih = Term::nat_rec(
                            (**motive).clone(),
                            (**zero).clone(),
                            (**case).clone(),
                            t.clone(),
                        );
                        let mut body = subst_term(&case.body, &case.binder, &t)?;
                        body = subst_term(&body, &case.ih, &ih)?;
                        body
                    }
                }
            }
            Node::Rec(motive, cases, scrutinee) => {
                let scrutinee = normalize_in(scrutinee, fuel)?;
                match scrutinee.node() {
                    Node::Ctor(name, args) => {
                        let case = cases
                            .iter()
                            .find(|c| &c.ctor == name)
                            .ok_or(Error::Shape("normalize: no case for this constructor"))?;
                        if case.binders.len() != args.len() {
                            return Err(Error::Shape(
                                "normalize: the case binds a different number of arguments",
                            ));
                        }
                        let mut body = case.body.clone();
                        for (b, a) in case.binders.iter().zip(args.iter()) {
                            body = subst_term(&body, b, a)?;
                        }
                        // The hypothesis for a recursive argument is the eliminator
                        // again at that argument, which is what makes the reduction
                        // structural: the argument is a strict subterm.
                        for (i, ih) in case.ihs.iter() {
                            let at = args.get(*i).cloned().ok_or(Error::Shape(
                                "normalize: an induction hypothesis has no argument",
                            ))?;
                            let ih_term = Term::rec(
                                (**motive).clone(),
                                cases.clone(),
                                at,
                            );
                            body = subst_term(&body, ih, &ih_term)?;
                        }
                        body
                    }
                    _ => {
                        return Ok(Term::rec(
                            (**motive).clone(),
                            cases.clone(),
                            scrutinee,
                        ))
                    }
                }
            }
        };
        current = next;
    }
}

fn spend(fuel: &mut u32) -> Result<(), Error> {
    if *fuel == 0 {
        return Err(Error::Shape(
            "normalize: the term did not reach a normal form in the step budget",
        ));
    }
    *fuel -= 1;
    Ok(())
}

/// Are `a` and `b` the same term up to definitional equality?
///
/// Beta-normalise both, then compare them up to the names of their binders. There
/// is no delta (no definition to unfold) and no iota (no recursor to reduce), so
/// this is the whole of the equality the checker uses.
pub fn def_eq(a: &Term, b: &Term) -> Result<bool, Error> {
    Ok(alpha_eq(&normalize(a)?, &normalize(b)?))
}

fn alpha_eq(a: &Term, b: &Term) -> bool {
    alpha(a, b, &mut Vec::new(), &mut Vec::new())
}

/// The de Bruijn distance from the top of a binder stack, so two stacks of
/// different heights still agree on which binder a variable refers to.
fn pos(stack: &[String], name: &str) -> Option<usize> {
    stack
        .iter()
        .rposition(|bound| bound == name)
        .map(|i| stack.len() - 1 - i)
}

fn alpha(a: &Term, b: &Term, sa: &mut Vec<String>, sb: &mut Vec<String>) -> bool {
    match (a.node(), b.node()) {
        (Node::Var(x), Node::Var(y)) => match (pos(sa, x), pos(sb, y)) {
            (Some(i), Some(j)) => i == j,
            (None, None) => x == y,
            _ => false,
        },
        (Node::Sort(s), Node::Sort(t)) => s == t,
        (Node::Nat, Node::Nat) => true,
        (Node::Declared(x), Node::Declared(y)) => x == y,
        (Node::Lit(m), Node::Lit(n)) => m == n,
        (Node::Prop(p), Node::Prop(q)) => p == q,
        (Node::Proof(p), Node::Proof(q)) => p == q,
        (Node::All(x, p), Node::All(y, q)) => x == y && p == q,
        (Node::Add(a, b), Node::Add(c, d)) | (Node::Mul(a, b), Node::Mul(c, d)) => {
            alpha(a, c, sa, sb) && alpha(b, d, sa, sb)
        }
        (Node::NatRec(ma, za, ca, sa1), Node::NatRec(mb, zb, cb, sb1)) => {
            ca.binder == cb.binder
                && ca.ih == cb.ih
                && alpha(ma, mb, sa, sb)
                && alpha(za, zb, sa, sb)
                && alpha(&ca.body, &cb.body, sa, sb)
                && alpha(sa1, sb1, sa, sb)
        }
        (Node::Quot(a, r), Node::Quot(c, s)) => alpha(a, c, sa, sb) && alpha(r, s, sa, sb),
        (Node::Sound(a, r, x, y, p), Node::Sound(c, s, u, v, q)) => {
            alpha(a, c, sa, sb)
                && alpha(r, s, sa, sb)
                && alpha(x, u, sa, sb)
                && alpha(y, v, sa, sb)
                && alpha(p, q, sa, sb)
        }
        (Node::Mk(a, r, x), Node::Mk(c, s, y)) => {
            alpha(a, c, sa, sb) && alpha(r, s, sa, sb) && alpha(x, y, sa, sb)
        }
        (Node::Lift(a, r, b, f, w, q), Node::Lift(c, s, d, g, v, z)) => {
            alpha(a, c, sa, sb)
                && alpha(r, s, sa, sb)
                && alpha(b, d, sa, sb)
                && alpha(f, g, sa, sb)
                && alpha(w, v, sa, sb)
                && alpha(q, z, sa, sb)
        }
        (Node::Id(a, x, y), Node::Id(c, z, w)) => {
            alpha(a, c, sa, sb) && alpha(x, z, sa, sb) && alpha(y, w, sa, sb)
        }
        (Node::Refl(x), Node::Refl(y)) => alpha(x, y, sa, sb),
        (Node::J(m1, b1, v1, p1), Node::J(m2, b2, v2, p2)) => {
            alpha(m1, m2, sa, sb)
                && alpha(b1, b2, sa, sb)
                && alpha(v1, v2, sa, sb)
                && alpha(p1, p2, sa, sb)
        }
        (Node::Ctor(n, xs), Node::Ctor(m, ys)) => {
            n == m
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(a, b)| alpha(a, b, sa, sb))
        }
        (Node::Rec(ma, ca, sa1), Node::Rec(mb, cb, sb1)) => {
            ca.len() == cb.len()
                && alpha(ma, mb, sa, sb)
                && alpha(sa1, sb1, sa, sb)
                && ca.iter().zip(cb.iter()).all(|(x, y)| {
                    x.ctor == y.ctor
                        && x.binders == y.binders
                        && x.ihs == y.ihs
                        && alpha(&x.body, &y.body, sa, sb)
                })
        }
        (Node::Succ(x), Node::Succ(y)) => alpha(x, y, sa, sb),
        (Node::App(f, x), Node::App(g, y)) => alpha(f, g, sa, sb) && alpha(x, y, sa, sb),
        (Node::Pi(x, d, c), Node::Pi(y, e, f)) | (Node::Lam(x, d, c), Node::Lam(y, e, f)) => {
            if !alpha(d, e, sa, sb) {
                return false;
            }
            sa.push(x.clone());
            sb.push(y.clone());
            let same = alpha(c, f, sa, sb);
            sa.pop();
            sb.pop();
            same
        }
        _ => false,
    }
}

/// A term as one line, for a failure message.
pub fn show(t: &Term) -> String {
    match t.node() {
        Node::Var(v) => v.clone(),
        Node::Sort(Sort::Prop) => "Prop".to_string(),
        Node::Sort(Sort::Type(n)) => format!("Type {n}"),
        Node::Pi(x, dom, cod) => format!("Π ({} : {}). {}", x, show(dom), show(cod)),
        Node::Lam(x, dom, body) => format!("λ ({} : {}). {}", x, show(dom), show(body)),
        Node::App(f, a) => format!("({} {})", show(f), show(a)),
        Node::Nat => "Nat".to_string(),
        Node::Declared(name) => name.clone(),
        Node::Lit(n) => format!("{n}"),
        Node::Succ(a) => format!("S({})", show(a)),
        Node::Prop(p) => format!("Prop({})", peano::show(p)),
        Node::Proof(p) => format!("Proof({})", peano::show(p)),
        Node::All(x, body) => format!("All({}, {})", x, peano::show(body)),
        Node::Ctor(name, args) => {
            let parts: Vec<String> = args.iter().map(show).collect();
            format!("{name}({})", parts.join(", "))
        }
        Node::Quot(a, r) => format!("Quot({}, {})", show(a), show(r)),
        Node::Mk(_, _, x) => format!("mk({})", show(x)),
        Node::Sound(_, _, x, y, _) => format!("sound({}, {})", show(x), show(y)),
        Node::Lift(_, _, _, f, _, q) => format!("lift({}, {})", show(f), show(q)),
        Node::Id(a, x, y) => format!("Id({}, {}, {})", show(a), show(x), show(y)),
        Node::Refl(t) => format!("refl(nat_env(), {})", show(t)),
        Node::J(_, _, _, p) => format!("J({})", show(p)),
        Node::Add(a, b) => format!("({} + {})", show(a), show(b)),
        Node::Mul(a, b) => format!("({} * {})", show(a), show(b)),
        Node::NatRec(_, _, _, scrutinee) => format!("rec({})", show(scrutinee)),
        Node::Rec(_, _, scrutinee) => format!("rec({})", show(scrutinee)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::assume;

    fn empty() -> Ctx {
        Ctx::new()
    }

    fn eq(a: Term, b: Term) -> Term {
        Term::prop(Prop::Eq(a, b))
    }

    /// `Π (A : Type 0). Π (x : A). A`
    fn id_ty() -> Term {
        Term::pi(
            "A",
            Term::sort(Sort::Type(0)),
            Term::pi("x", KTerm::var("A"), KTerm::var("A")),
        )
    }

    /// `λ (A : Type 0). λ (x : A). x`
    fn id() -> Term {
        Term::lam(
            "A",
            Term::sort(Sort::Type(0)),
            Term::lam("x", KTerm::var("A"), KTerm::var("x")),
        )
    }


    /// `Tree`: a leaf, or a node over two trees. The first declared type in the
    /// tree with a recursive argument, and the reason a case needs a hypothesis.
    fn tree_env() -> crate::data::Env {
        use crate::data::{Ctor, Signature, Ty};
        let mut env = crate::data::Env::new();
        env.declare(Signature {
            name: "Tree".to_string(),
            params: Vec::new(),
            ctors: vec![
                Ctor {
                    name: "leaf".to_string(),
                    args: Vec::new(),
                },
                Ctor {
                    name: "node".to_string(),
                    args: vec![Ty::SelfType, Ty::SelfType],
                },
            ],
        })
        .expect("the tree declares");
        env
    }






    /// `Quot Nat (λ a b. a = a)`: every two naturals are related, so two different
    /// representatives are two classes that the quotient says are one.
    fn trivial_quotient() -> (Term, Term) {
        let nat = Term::nat();
        let r = Term::lam(
            "a",
            nat.clone(),
            Term::lam(
                "b",
                nat.clone(),
                Term::id(nat.clone(), KTerm::var("a"), KTerm::var("a")),
            ),
        );
        (nat, r)
    }

    #[test]
    fn sound_gives_an_identity_between_classes_and_never_reduces() {
        let ctx = Ctx::new();
        let (nat, r) = trivial_quotient();
        let proof = Term::refl(Term::lit(0));
        let sound = Term::sound(
            nat.clone(),
            r.clone(),
            Term::lit(0),
            Term::lit(1),
            proof.clone(),
        );
        assert_eq!(
            infer(&ctx, &sound).expect("sound has a type"),
            Term::id(
                Term::quot(nat.clone(), r.clone()),
                Term::mk(nat.clone(), r.clone(), Term::lit(0)),
                Term::mk(nat.clone(), r.clone(), Term::lit(1)),
            ),
            "two related values have equal classes"
        );
        // It never reduces: the two classes stay two classes.
        assert!(
            !def_eq(
                &Term::mk(nat.clone(), r.clone(), Term::lit(0)),
                &Term::mk(nat.clone(), r.clone(), Term::lit(1))
            )
            .expect("the comparison runs"),
            "two classes are not the same class, and `sound` does not make them one term"
        );
        assert!(
            !def_eq(&sound, &proof).expect("the comparison runs"),
            "`sound` is not the proof it was built from"
        );
    }

    #[test]
    fn adversarial_a_class_equality_needs_the_relation_and_nothing_else() {
        // The attack: claim `mk 0 = mk 1` with a proof that does not prove `R 0 1`.
        // `R a b` is `a = a`, so `refl 1` proves `R 1 1` and not `R 0 1`.
        let ctx = Ctx::new();
        let (nat, r) = trivial_quotient();
        assert!(
            infer(
                &ctx,
                &Term::sound(
                    nat.clone(),
                    r.clone(),
                    Term::lit(0),
                    Term::lit(1),
                    Term::refl(Term::lit(1)),
                )
            )
            .is_err(),
            "a proof of the wrong relation does not make two classes equal"
        );
        // And the relation itself is checked: `R` that is not `A -> A -> Type` is
        // refused where the quotient is formed.
        assert!(
            infer(&ctx, &Term::quot(nat.clone(), Term::lit(0))).is_err(),
            "a relation that is not a relation is refused"
        );
    }

    #[test]
    fn adversarial_a_lift_on_a_soundness_proof_is_stuck() {
        // The constraint the quotient rests on: the computation rule of `lift` fires
        // on `mk` and never on `sound`. If it fired on `sound`, `lift` would be
        // defined on a proof whose two sides are different classes and the respect
        // argument would be decoration.
        let _ctx = Ctx::new();
        let (nat, r) = trivial_quotient();
        let succ = Term::lam("k", nat.clone(), Term::succ(KTerm::var("k")));
        let respect = Term::lam(
            "x",
            nat.clone(),
            Term::lam(
                "y",
                nat.clone(),
                Term::lam(
                    "p",
                    Term::id(nat.clone(), KTerm::var("x"), KTerm::var("x")),
                    Term::ap(
                        &succ,
                        &nat,
                        &nat,
                        &KTerm::var("x"),
                        &KTerm::var("y"),
                        &Term::refl(KTerm::var("x")),
                    ),
                ),
            ),
        );
        let at_class = Term::lift(
            nat.clone(),
            r.clone(),
            nat.clone(),
            succ.clone(),
            respect.clone(),
            Term::mk(nat.clone(), r.clone(), Term::lit(0)),
        );
        assert!(
            def_eq(&at_class, &Term::succ(Term::lit(0))).expect("the reduction runs"),
            "at a class it computes"
        );
        let at_sound = Term::lift(
            nat.clone(),
            r.clone(),
            nat.clone(),
            succ.clone(),
            respect,
            Term::sound(
                nat.clone(),
                r.clone(),
                Term::lit(0),
                Term::lit(1),
                Term::refl(Term::lit(0)),
            ),
        );
        assert!(
            !def_eq(&at_sound, &Term::succ(Term::lit(0))).expect("the comparison runs")
                && !def_eq(&at_sound, &Term::succ(Term::lit(1))).expect("the comparison runs"),
            "a lift on a soundness proof reduces to neither side"
        );
    }

    #[test]
    fn two_representatives_of_one_class_lift_to_related_results() {
        // The respect argument is what carries the result across, and not the
        // computation rule: `lift` at `mk 0` is `f 0` and at `mk 1` is `f 1`, and the
        // only thing that says those are equal is `respect` applied to the relation.
        let ctx = Ctx::new();
        let (nat, r) = trivial_quotient();
        let succ = Term::lam("k", nat.clone(), Term::succ(KTerm::var("k")));
        let respect = Term::lam(
            "x",
            nat.clone(),
            Term::lam(
                "y",
                nat.clone(),
                Term::lam(
                    "p",
                    Term::id(nat.clone(), KTerm::var("x"), KTerm::var("x")),
                    Term::ap(
                        &succ,
                        &nat,
                        &nat,
                        &KTerm::var("x"),
                        &KTerm::var("y"),
                        &Term::refl(KTerm::var("x")),
                    ),
                ),
            ),
        );
        let at = |n: u128| {
            Term::lift(
                nat.clone(),
                r.clone(),
                nat.clone(),
                succ.clone(),
                respect.clone(),
                Term::mk(nat.clone(), r.clone(), Term::lit(n)),
            )
        };
        assert!(
            def_eq(&at(0), &Term::succ(Term::lit(0))).expect("the reduction runs"),
            "the first representative"
        );
        assert!(
            def_eq(&at(1), &Term::succ(Term::lit(1))).expect("the reduction runs"),
            "and the second"
        );
        // The bridge between them is `respect` at the relation, which is a proof and
        // not a reduction.
        let bridged = Term::app(
            Term::app(Term::app(respect, Term::lit(0)), Term::lit(1)),
            Term::refl(Term::lit(0)),
        );
        assert_eq!(
            infer(&ctx, &bridged).expect("the respect argument types"),
            Term::id(
                nat.clone(),
                Term::succ(Term::lit(0)),
                Term::succ(Term::lit(1))
            ),
            "and it is the identity between the two results"
        );
    }

    #[test]
    fn a_lift_out_of_a_quotient_computes_at_a_class() {
        // The one question: does `lift` at `mk` reduce in the normalizer the layer
        // already has, or does it need a rule of its own.
        //
        // `Quot Nat (λ a b. a = b)`, the function `S`, its respect proof built from
        // `ap`, and `lift S respect (mk 0)`.
        let ctx = Ctx::new();
        let nat = Term::nat();
        let r = Term::lam(
            "a",
            nat.clone(),
            Term::lam(
                "b",
                nat.clone(),
                Term::id(nat.clone(), KTerm::var("a"), KTerm::var("b")),
            ),
        );
        let succ = Term::lam("k", nat.clone(), Term::succ(KTerm::var("k")));
        let respect = Term::lam(
            "x",
            nat.clone(),
            Term::lam(
                "y",
                nat.clone(),
                Term::lam(
                    "p",
                    Term::id(nat.clone(), KTerm::var("x"), KTerm::var("y")),
                    Term::ap(
                        &succ,
                        &nat,
                        &nat,
                        &KTerm::var("x"),
                        &KTerm::var("y"),
                        &KTerm::var("p"),
                    ),
                ),
            ),
        );
        let class = Term::mk(nat.clone(), r.clone(), Term::lit(0));
        let lifted = Term::lift(
            nat.clone(),
            r.clone(),
            nat.clone(),
            succ.clone(),
            respect,
            class,
        );
        assert_eq!(
            infer(&ctx, &lifted).expect("the lift has a type"),
            nat,
            "a lift out of the quotient is a natural"
        );
        assert!(
            def_eq(&lifted, &Term::succ(Term::lit(0))).expect("the reduction runs"),
            "lift at a class is the function at the value the class was built from"
        );
        println!("QUOT-LIFT: type={}", show(&nat));
    }

    #[test]
    fn ap_is_derived_and_carries_an_identity_through_a_function() {
        // `Pi (x y : Nat) (p : x = y). S x = S y`, with `ap` and no new rule.
        let ctx = Ctx::new();
        let nat = Term::nat();
        let (x, y) = (KTerm::var("x"), KTerm::var("y"));
        let succ = Term::lam("k", nat.clone(), Term::succ(KTerm::var("k")));
        let statement = Term::pi(
            "x",
            nat.clone(),
            Term::pi(
                "y",
                nat.clone(),
                Term::pi(
                    "p",
                    Term::id(nat.clone(), x.clone(), y.clone()),
                    Term::id(
                        nat.clone(),
                        Term::succ(x.clone()),
                        Term::succ(y.clone()),
                    ),
                ),
            ),
        );
        let proof = Term::lam(
            "x",
            nat.clone(),
            Term::lam(
                "y",
                nat.clone(),
                Term::lam(
                    "p",
                    Term::id(nat.clone(), x.clone(), y.clone()),
                    Term::ap(
                        &succ,
                        &nat,
                        &nat,
                        &x,
                        &y,
                        &KTerm::var("p"),
                    ),
                ),
            ),
        );
        check(&ctx, &proof, &statement).expect("ap is a proof of the congruence");
        // And it computes: `ap S` at `refl 0` is `refl (S 0)`.
        let at_refl = Term::app(
            Term::app(
                Term::app(proof.clone(), Term::lit(0)),
                Term::lit(0),
            ),
            Term::refl(Term::lit(0)),
        );
        assert!(
            def_eq(&at_refl, &Term::refl(Term::succ(Term::lit(0)))).expect("the reduction runs"),
            "`ap` at `refl` is `refl`"
        );
        println!("AP: statement={}", show(&statement));
    }

    #[test]
    fn a_fact_identity_is_a_statement_of_this_layer() {
        // The statement that was unwritable twice over: `fact` as a term of this
        // layer, and an identity between two applications of it.
        //   Pi (n : Nat). Id Nat (fact (S n)) ((S n) * fact n)
        let ctx = Ctx::new();
        let nat = Term::nat();
        let case = NatCase {
            binder: "n".to_string(),
            ih: "ih".to_string(),
            body: Term::times(
                Term::succ(KTerm::var("n")),
                KTerm::var("ih"),
            ),
        };
        let fact = Term::lam(
            "n",
            nat.clone(),
            Term::nat_rec(
                Term::lam("k", nat.clone(), nat.clone()),
                Term::succ(Term::lit(0)),
                case,
                KTerm::var("n"),
            ),
        );
        let at = |t: Term| Term::app(fact.clone(), t);
        let statement = Term::pi(
            "n",
            nat.clone(),
            Term::id(
                nat.clone(),
                at(Term::succ(KTerm::var("n"))),
                Term::times(
                    Term::succ(KTerm::var("n")),
                    at(KTerm::var("n")),
                ),
            ),
        );
        // The proof is `refl`: the two sides are the same term once the recursion
        // takes its step, so the identity is a conversion and not an induction.
        let proof = Term::lam(
            "n",
            nat.clone(),
            Term::refl(Term::times(
                Term::succ(KTerm::var("n")),
                at(KTerm::var("n")),
            )),
        );
        check(&ctx, &proof, &statement).expect("the fact identity is a theorem of this layer");
        // `infer` gives the type in normal form, so the two are compared as types
        // and not as trees.
        assert!(
            def_eq(
                &infer(&ctx, &proof).expect("the proof has a type"),
                &statement
            )
            .expect("the comparison runs"),
            "and its type is the statement"
        );
        println!("FACT-IDENTITY: statement={}", show(&statement));
    }

    #[test]
    fn the_identity_type_makes_symmetry_a_theorem() {
        // `Π (a b : Nat) (p : a = b). b = a` - the statement this layer could not
        // write before, because it binds a proof of an identity.
        let ctx = Ctx::new();
        let nat = Term::nat();
        let (a, b) = (KTerm::var("a"), KTerm::var("b"));
        let statement = Term::pi(
            "a",
            nat.clone(),
            Term::pi(
                "b",
                nat.clone(),
                Term::pi(
                    "p",
                    Term::id(nat.clone(), a.clone(), b.clone()),
                    Term::id(nat.clone(), b.clone(), a.clone()),
                ),
            ),
        );
        // The motive: `λ (x : Nat). λ (q : a = x). x = a`.
        let motive = Term::lam(
            "x",
            nat.clone(),
            Term::lam(
                "q",
                Term::id(nat.clone(), a.clone(), KTerm::var("x")),
                Term::id(nat.clone(), KTerm::var("x"), a.clone()),
            ),
        );
        let proof = Term::lam(
            "a",
            nat.clone(),
            Term::lam(
                "b",
                nat.clone(),
                Term::lam(
                    "p",
                    Term::id(nat.clone(), a.clone(), b.clone()),
                    Term::j(
                        motive,
                        Term::refl(a.clone()),
                        b.clone(),
                        KTerm::var("p"),
                    ),
                ),
            ),
        );
        check(&ctx, &proof, &statement).expect("symmetry of identity is a theorem");
        assert_eq!(
            infer(&ctx, &proof).expect("the proof has a type"),
            statement,
            "and its type is the statement"
        );

        // Iota: the eliminator at `refl a` is the base, so the symmetry at `refl a`
        // computes to `refl a`.
        let at_refl = Term::app(
            Term::app(
                Term::app(
                    proof.clone(),
                    Term::lit(0),
                ),
                Term::lit(0),
            ),
            Term::refl(Term::lit(0)),
        );
        assert!(
            def_eq(&at_refl, &Term::refl(Term::lit(0))).expect("the reduction runs"),
            "J at `refl` reduces to the base"
        );
        println!("IDENTITY: statement={}", show(&statement));
    }

    #[test]
    fn a_declared_type_applied_to_arguments_is_refused_not_flattened() {
        // `Box Nat` and `Box Bool` are two types. The layer names a declared type and
        // cannot carry its parameters, so a type applied to arguments is refused
        // instead of being read as the bare name.
        use crate::data::{Ctor, Env, Signature, Ty};
        let mut env = Env::new();
        env.declare(Signature {
            name: "Box".to_string(),
            params: vec!["A".to_string()],
            ctors: vec![Ctor {
                name: "box".to_string(),
                args: vec![Ty::Param("A".to_string())],
            }],
        })
        .expect("the box declares");
        env.declare(Signature {
            name: "Pair".to_string(),
            params: Vec::new(),
            ctors: vec![Ctor {
                name: "pair".to_string(),
                args: vec![Ty::Named("Box".to_string(), vec![Ty::Nat])],
            }],
        })
        .expect("the pair declares");
        let ctx = Ctx::with_env(env);
        let refused = infer(&ctx, &Term::ctor("pair", vec![Term::lit(0)]))
            .expect_err("a type applied to arguments is refused");
        assert!(
            format!("{refused:?}").contains("applied to arguments"),
            "the refusal says which shape it refused: {refused:?}"
        );
        assert!(
            infer(&ctx, &Term::ctor("pair", vec![])).is_err(),
            "the arity is still checked first"
        );
    }

    #[test]
    fn a_recursive_argument_gets_an_induction_hypothesis() {
        // `count` by the eliminator: `leaf` is 0, `node a b` is `S(count a)`, and the
        // `count a` is the hypothesis the case is given. Before this the case had no
        // hypothesis and a recursive signature was refused outright.
        let env = tree_env();
        let ctx = Ctx::with_env(env);
        let tree = Term::declared("Tree");
        let motive = Term::lam("t", tree.clone(), Term::nat());
        let cases = vec![
            Case {
                ctor: "leaf".to_string(),
                binders: Vec::new(),
                ihs: Vec::new(),
                body: Term::lit(0),
            },
            Case {
                ctor: "node".to_string(),
                binders: vec!["a".to_string(), "b".to_string()],
                ihs: vec![(0, "ih_a".to_string()), (1, "ih_b".to_string())],
                body: Term::succ(KTerm::var("ih_a")),
            },
        ];
        let count = Term::lam(
            "t",
            tree.clone(),
            Term::rec(motive, cases, KTerm::var("t")),
        );
        assert_eq!(
            infer(&ctx, &count).expect("the eliminator has a type"),
            Term::pi("t", tree.clone(), Term::nat())
        );

        // iota, twice: `count (node leaf leaf)` is `S (count leaf)`, and `count leaf`
        // is `0`.
        let two = Term::ctor(
            "node",
            vec![Term::ctor("leaf", vec![]), Term::ctor("leaf", vec![])],
        );
        assert!(
            def_eq(
                &Term::app(count.clone(), two),
                &Term::succ(Term::lit(0))
            )
            .expect("the reduction runs"),
            "the hypothesis stands for the eliminator at the recursive argument"
        );
        println!("RECURSOR-IH: constructors=2 recursive_args=2 iota_reductions=2");
    }

    #[test]
    fn a_case_that_names_the_wrong_hypotheses_is_refused() {
        let env = tree_env();
        let ctx = Ctx::with_env(env);
        let tree = Term::declared("Tree");
        let motive = Term::lam("t", tree.clone(), Term::nat());
        // No hypothesis for the two recursive arguments: refused.
        let missing = vec![
            Case {
                ctor: "leaf".to_string(),
                binders: Vec::new(),
                ihs: Vec::new(),
                body: Term::lit(0),
            },
            Case {
                ctor: "node".to_string(),
                binders: vec!["a".to_string(), "b".to_string()],
                ihs: Vec::new(),
                body: Term::lit(0),
            },
        ];
        let t = Term::rec(motive.clone(), missing, KTerm::var("t"));
        assert!(
            infer(&ctx, &t).is_err(),
            "a case without its hypotheses is refused"
        );
        // A hypothesis for an argument that is not recursive: refused.
        let wrong = vec![
            Case {
                ctor: "leaf".to_string(),
                binders: Vec::new(),
                ihs: vec![(0, "ih".to_string())],
                body: Term::lit(0),
            },
            Case {
                ctor: "node".to_string(),
                binders: vec!["a".to_string(), "b".to_string()],
                ihs: vec![(0, "ih_a".to_string()), (1, "ih_b".to_string())],
                body: Term::succ(KTerm::var("ih_a")),
            },
        ];
        let t = Term::rec(motive, wrong, KTerm::var("t"));
        assert!(
            infer(&ctx, &t).is_err(),
            "a hypothesis for an argument that is not recursive is refused"
        );
    }

    #[test]
    fn a_negative_recursive_argument_is_refused_at_the_declaration() {
        // The precondition for any induction hypothesis: a declared type may not
        // occur to the left of an arrow in its own constructors. `Bad := mk (Bad ->
        // Nat)` is the smallest type that would make the eliminator unsound, and it
        // is refused where types are declared, before any term can name it.
        use crate::data::{Ctor, Env, Signature, Ty};
        let mut env = Env::new();
        let refused = env.declare(Signature {
            name: "Bad".to_string(),
            params: Vec::new(),
            ctors: vec![Ctor {
                name: "mk".to_string(),
                args: vec![Ty::Arrow(Box::new(Ty::SelfType), Box::new(Ty::Nat))],
            }],
        });
        let message = refused.expect_err("a negative recursive argument is refused");
        assert!(
            message.contains("negative") || message.contains("strictly"),
            "the refusal says why: {message}"
        );
        assert!(
            env.signature("Bad").is_none(),
            "and the type is not in the environment afterwards"
        );

        // And with the type refused, no eliminator over it can be built: the layer
        // has no `Bad` to type a constructor against.
        let ctx = Ctx::with_env(env);
        assert!(
            infer(&ctx, &Term::ctor("mk", vec![])).is_err(),
            "a constructor of a refused type has no type"
        );
    }

    #[test]
    fn the_eliminator_cannot_produce_false() {
        // The failure that matters: a proof of `False` out of the eliminator. The
        // motive says `False` and the case body is a proof of something else, so the
        // case does not check and no term is produced.
        let env = tree_env();
        let ctx = Ctx::with_env(env);
        let tree = Term::declared("Tree");
        let motive = Term::lam("t", tree.clone(), Term::prop(Prop::False));
        let zero_is_zero = crate::kernel::refl(&Term::lit(0)).expect("0 = 0 is a theorem");
        let cases = vec![
            Case {
                ctor: "leaf".to_string(),
                binders: Vec::new(),
                ihs: Vec::new(),
                body: Term::proof(&zero_is_zero).expect("a closed theorem is a proof"),
            },
            Case {
                ctor: "node".to_string(),
                binders: vec!["a".to_string(), "b".to_string()],
                ihs: vec![(0, "ih_a".to_string()), (1, "ih_b".to_string())],
                body: Term::proof(&zero_is_zero).expect("a closed theorem is a proof"),
            },
        ];
        let t = Term::rec(motive, cases, Term::ctor("leaf", vec![]));
        assert!(
            infer(&ctx, &t).is_err(),
            "a case whose body is not a proof of `False` is refused, so the eliminator produces no `False`"
        );
    }


    #[test]
    fn a_function_on_the_naturals_is_a_term_and_it_computes() {
        // `fact := rec (λ _. Nat) [0 ↦ S(0), S n ↦ (S n) * ih]`, as a term. This is
        // the definition the kernel does not have: there it is two axioms and two
        // entries in the trusted base.
        let ctx = Ctx::new();
        let nat = Term::nat();
        let motive = Term::lam("k", nat.clone(), nat.clone());
        let case = NatCase {
            binder: "n".to_string(),
            ih: "ih".to_string(),
            body: Term::times(Term::succ(KTerm::var("n")), KTerm::var("ih")),
        };
        let fact = Term::lam(
            "n",
            nat.clone(),
            Term::nat_rec(motive, Term::succ(Term::lit(0)), case, KTerm::var("n")),
        );
        assert_eq!(
            infer(&ctx, &fact).expect("the factorial has a type"),
            Term::pi("n", nat.clone(), nat.clone()),
            "a function from the naturals to the naturals"
        );
        assert!(
            def_eq(
                &Term::app(fact.clone(), Term::lit(0)),
                &Term::succ(Term::lit(0))
            )
            .expect("the reduction runs"),
            "fact 0 is 1"
        );
        let three = Term::succ(Term::succ(Term::succ(Term::lit(0))));
        assert!(
            def_eq(&Term::app(fact.clone(), three), &Term::lit(6)).expect("the reduction runs"),
            "fact 3 is 6"
        );
        println!("FACT: type={} fact(3)=6", show(&Term::pi("n", nat.clone(), nat.clone())));
    }

    #[test]
    fn a_recursion_whose_motive_is_not_over_the_naturals_is_refused() {
        let ctx = Ctx::new();
        let case = NatCase {
            binder: "n".to_string(),
            ih: "ih".to_string(),
            body: Term::lit(0),
        };
        let wrong = Term::nat_rec(
            Term::lam("k", Term::declared("C3"), Term::nat()),
            Term::lit(0),
            case,
            Term::lit(0),
        );
        assert!(
            infer(&ctx, &wrong).is_err(),
            "a recursion on the naturals has a motive over the naturals"
        );
    }

    #[test]
    fn the_recursor_eliminates_a_declared_value() {
        // Before the recursor this statement could not be written in this layer at
        // all: a value of a declared type could not be eliminated. Now it is a
        // proof term, and iota is what makes each case compute.
        use crate::c3;
        use crate::kernel::{self, Term, Prop};

        let env = c3::c3_environment().expect("the cube group declares C3");
        let ctx = Ctx::with_env(env.clone());
        let c3 = Term::declared("C3");
        let code = |t: &Term| {
            Term::sym(c3::CODE.to_string(), vec![expr_of(t).expect("the term is a kernel term")])
        };
        let eq_at = |t: &Term, n: u128| Prop::Eq(code(t), Term::lit(n));
        let inner = |t: &Term| Prop::Or(Box::new(eq_at(t, 1)), Box::new(eq_at(t, 2)));
        let whole = |t: &Term| Prop::Or(Box::new(eq_at(t, 0)), Box::new(inner(t)));

        let proof_at = |t: &Term, n: u128| -> kernel::Thm {
            let computed =
                kernel::convert(&env, &code(t), &Term::lit(n)).expect("the code computes");
            match n {
                0 => kernel::or_intro_left(&computed, &inner(t)).expect("the left side"),
                1 => kernel::or_intro_right(
                    &eq_at(t, 0),
                    &kernel::or_intro_left(&computed, &eq_at(t, 2)).expect("the middle"),
                )
                .expect("the right side"),
                _ => kernel::or_intro_right(
                    &eq_at(t, 0),
                    &kernel::or_intro_right(&eq_at(t, 1), &computed).expect("the right of it"),
                )
                .expect("the right side"),
            }
        };

        let names = [c3::CE, c3::CG, c3::CG2];
        let cases: Vec<Case> = names
            .iter()
            .enumerate()
            .map(|(i, name)| Case {
                ctor: (*name).to_string(),
                binders: Vec::new(),
                ihs: Vec::new(),
                body: Term::proof(&proof_at(&Term::ctor(name, vec![]), i as u128))
                    .expect("a closed theorem is a proof"),
            })
            .collect();
        let steps: usize = names
            .iter()
            .enumerate()
            .map(|(i, name)| proof_at(&Term::ctor(name, vec![]), i as u128).steps())
            .sum();

        let statement = Term::pi("x", c3.clone(), Term::prop(whole(&KTerm::var("x"))));
        let motive = Term::lam("x", c3.clone(), Term::prop(whole(&KTerm::var("x"))));
        let proof = Term::lam(
            "x",
            c3.clone(),
            Term::rec(motive, cases, KTerm::var("x")),
        );
        check(&ctx, &proof, &statement).expect("the eliminator proves the statement");
        assert_eq!(
            infer(&ctx, &proof).expect("the proof term has a type"),
            statement,
            "the proof term's type is the statement it was checked against"
        );

        // iota, on a motive into `Nat` so the reduction is a term and not a proof:
        // `(λ x. rec (λ _. Nat) [e ↦ 0, g ↦ 1, g2 ↦ 2]) g` is `1`.
        let nat_cases: Vec<Case> = names
            .iter()
            .enumerate()
            .map(|(i, name)| Case {
                ctor: (*name).to_string(),
                binders: Vec::new(),
                ihs: Vec::new(),
                body: Term::lit(i as u128),
            })
            .collect();
        let count = Term::lam(
            "x",
            c3.clone(),
            Term::rec(
                Term::lam("x", c3.clone(), Term::nat()),
                nat_cases,
                KTerm::var("x"),
            ),
        );
        assert!(
            def_eq(&Term::app(count, Term::ctor(c3::CG, vec![])), &Term::lit(1))
                .expect("the reduction runs"),
            "iota reduces the eliminator at a constructor"
        );
        println!(
            "RECURSOR: constructors=3 cases=3 kernel_steps={} iota_reductions=1 infer_depth=2 concl={}",
            steps,
            show(&statement)
        );
    }

    #[test]
    fn prop_is_a_type_at_level_zero() {
        assert_eq!(
            infer(&empty(), &Term::sort(Sort::Prop)).unwrap(),
            Term::sort(Sort::Type(0))
        );
    }

    #[test]
    fn nat_is_a_type_at_level_zero() {
        assert_eq!(
            infer(&empty(), &Term::nat()).unwrap(),
            Term::sort(Sort::Type(0))
        );
    }

    #[test]
    fn a_numeral_is_a_natural() {
        assert_eq!(infer(&empty(), &Term::lit(7)).unwrap(), Term::nat());
    }

    #[test]
    fn a_pi_over_the_naturals_is_a_type() {
        let ty = Term::pi("n", Term::nat(), Term::nat());
        assert_eq!(infer(&empty(), &ty).unwrap(), Term::sort(Sort::Type(0)));
    }

    #[test]
    fn a_pi_into_prop_is_a_prop_whatever_its_domain() {
        // The impredicative clause: the codomain is a proposition, so the Pi is
        // one, and the domain's level does not lift it.
        let over_nat = Term::pi(
            "n",
            Term::nat(),
            eq(KTerm::var("n") + Term::lit(0), KTerm::var("n")),
        );
        assert_eq!(infer(&empty(), &over_nat).unwrap(), Term::sort(Sort::Prop));
        let over_type = Term::pi("A", Term::sort(Sort::Type(0)), Term::prop(Prop::False));
        assert_eq!(infer(&empty(), &over_type).unwrap(), Term::sort(Sort::Prop));
    }

    #[test]
    fn a_pi_over_a_type_is_one_level_higher() {
        // `Π (A : Type 0). A` quantifies over every small type, so it is not
        // itself small: it sits at `Type 1`.
        let ty = Term::pi("A", Term::sort(Sort::Type(0)), KTerm::var("A"));
        assert_eq!(infer(&empty(), &ty).unwrap(), Term::sort(Sort::Type(1)));
        assert_eq!(infer(&empty(), &id_ty()).unwrap(), Term::sort(Sort::Type(1)));
    }

    #[test]
    fn the_polymorphic_identity_checks() {
        check(&empty(), &id(), &id_ty()).unwrap();
    }

    #[test]
    fn applying_the_identity_returns_the_argument() {
        let applied = Term::app(Term::app(id(), Term::nat()), Term::lit(5));
        assert_eq!(infer(&empty(), &applied).unwrap(), Term::nat());
        check(&empty(), &applied, &Term::nat()).unwrap();
    }

    #[test]
    fn a_lambda_has_an_inferred_pi_type() {
        let lam = Term::lam("n", Term::nat(), Term::lit(0));
        assert_eq!(
            infer(&empty(), &lam).unwrap(),
            Term::pi("n", Term::nat(), Term::nat())
        );
    }

    #[test]
    fn beta_reduces_an_application() {
        let redex = Term::app(
            Term::lam("n", Term::nat(), Term::succ(KTerm::var("n"))),
            Term::lit(3),
        );
        assert_eq!(normalize(&redex).unwrap(), Term::succ(Term::lit(3)));
    }

    #[test]
    fn beta_renames_a_binder_it_would_capture() {
        // (λ x. λ y. x) y  becomes  λ y#0. y, not λ y. y.
        let redex = Term::app(
            Term::lam(
                "x",
                Term::nat(),
                Term::lam("y", Term::nat(), KTerm::var("x")),
            ),
            KTerm::var("y"),
        );
        let normal = normalize(&redex).unwrap();
        assert_eq!(normal, Term::lam("y#0", Term::nat(), KTerm::var("y")));
    }

    #[test]
    fn definitional_equality_sees_through_binders() {
        let a = Term::pi("n", Term::nat(), KTerm::var("n"));
        let b = Term::pi("m", Term::nat(), KTerm::var("m"));
        assert!(def_eq(&a, &b).unwrap());
        let c = Term::pi("m", Term::nat(), KTerm::var("k"));
        assert!(!def_eq(&a, &c).unwrap());
    }

    #[test]
    fn a_kernel_universal_inhabits_a_pi() {
        let all = Term::all(&peano::add_zero().unwrap()).unwrap();
        let m = KTerm::var("__m");
        assert_eq!(
            infer(&empty(), &all).unwrap(),
            Term::pi(
                "__m",
                Term::nat(),
                Term::prop(Prop::Eq(m.clone() + Term::lit(0), m)),
            )
        );
    }

    #[test]
    fn applying_a_kernel_universal_instantiates_its_statement() {
        let all = Term::all(&peano::add_zero().unwrap()).unwrap();
        let applied = Term::app(all, Term::lit(3));
        assert_eq!(
            infer(&empty(), &applied).unwrap(),
            eq(Term::lit(3) + Term::lit(0), Term::lit(3))
        );
    }

    #[test]
    fn a_kernel_theorem_is_a_proof_of_its_conclusion() {
        let t = peano::add_zero_at(&Term::lit(3)).unwrap();
        let p = Term::proof(&t).unwrap();
        assert_eq!(infer(&empty(), &p).unwrap(), Term::prop(t.concl().clone()));
    }

    #[test]
    fn a_theorem_under_a_hypothesis_is_not_a_proof_atom() {
        let t = assume(nat_env(), Prop::False).unwrap();
        assert!(Term::proof(&t).is_err());
        assert!(Term::all(&t).is_err());
    }

    #[test]
    fn a_theorem_about_a_variable_is_not_a_proof_atom() {
        let t = peano::add_zero_at(&KTerm::var("x")).unwrap();
        assert!(Term::proof(&t).is_err());
    }

    #[test]
    fn a_theorem_that_is_not_a_universal_is_not_an_all_atom() {
        let t = peano::add_zero_at(&Term::lit(0)).unwrap();
        assert!(Term::all(&t).is_err());
    }

    #[test]
    fn prop_is_not_in_prop() {
        // The ladder is what stops this: `Prop`'s type is `Type 0`, and `Type 0`
        // is not `Prop`.
        assert!(check(&empty(), &Term::sort(Sort::Prop), &Term::sort(Sort::Prop)).is_err());
        assert!(check(&empty(), &Term::nat(), &Term::sort(Sort::Prop)).is_err());
    }

    #[test]
    fn a_pi_whose_domain_is_not_a_type_is_refused() {
        let bad = Term::pi("x", Term::lit(0), Term::nat());
        assert!(infer(&empty(), &bad).is_err());
    }

    #[test]
    fn a_pi_whose_codomain_is_not_a_type_is_refused() {
        let bad = Term::pi("x", Term::nat(), Term::lit(0));
        assert!(infer(&empty(), &bad).is_err());
    }

    #[test]
    fn applying_something_that_is_not_a_function_is_refused() {
        assert!(infer(&empty(), &Term::app(Term::lit(0), Term::lit(1))).is_err());
    }

    #[test]
    fn applying_a_function_to_the_wrong_type_is_refused() {
        let lam = Term::lam("n", Term::nat(), KTerm::var("n"));
        assert!(infer(&empty(), &Term::app(lam, Term::sort(Sort::Prop))).is_err());
    }

    #[test]
    fn a_lambda_whose_body_has_the_wrong_type_is_refused() {
        let lam = Term::lam("n", Term::nat(), Term::sort(Sort::Prop));
        assert!(check(&empty(), &lam, &Term::pi("n", Term::nat(), Term::nat())).is_err());
    }

    #[test]
    fn a_lambda_whose_domain_is_not_the_pis_domain_is_refused() {
        let lam = Term::lam("n", Term::nat(), KTerm::var("n"));
        let ty = Term::pi("n", Term::prop(Prop::False), Term::prop(Prop::False));
        assert!(check(&empty(), &lam, &ty).is_err());
    }

    #[test]
    fn a_lambda_is_checked_against_a_pi_and_nothing_else() {
        let lam = Term::lam("n", Term::nat(), KTerm::var("n"));
        assert!(check(&empty(), &lam, &Term::nat()).is_err());
    }

    #[test]
    fn a_free_variable_has_no_type() {
        assert!(infer(&empty(), &KTerm::var("x")).is_err());
    }

    #[test]
    fn a_shadowed_name_is_read_at_its_latest_binding() {
        let ctx = empty()
            .bind("x", Term::nat())
            .bind("x", Term::sort(Sort::Prop));
        assert_eq!(
            infer(&ctx, &KTerm::var("x")).unwrap(),
            Term::sort(Sort::Prop)
        );
    }

    #[test]
    fn substituting_a_function_into_a_proposition_is_refused() {
        let p = eq(KTerm::var("n"), Term::lit(0));
        let lam = Term::lam("z", Term::nat(), KTerm::var("z"));
        assert!(subst_term(&p, "n", &lam).is_err());
    }

    #[test]
    fn a_term_with_no_normal_form_is_refused_rather_than_run() {
        let delta = || Term::lam("x", Term::nat(), Term::app(KTerm::var("x"), KTerm::var("x")));
        let omega = Term::app(delta(), delta());
        assert!(normalize(&omega).is_err());
    }

    #[test]
    fn the_level_above_the_largest_one_is_refused() {
        assert!(infer(&empty(), &Term::sort(Sort::Type(u32::MAX))).is_err());
        assert!(Sort::at(u64::from(u32::MAX) + 2).is_none());
    }

    #[test]
    fn imax_makes_a_prop_codomain_a_prop() {
        assert_eq!(imax(0, 0), 0);
        assert_eq!(imax(3, 0), 0);
        assert_eq!(imax(0, 2), 2);
        assert_eq!(imax(2, 3), 3);
    }
}
