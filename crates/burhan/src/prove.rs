//! The prover: a goal in, a kernel-checked proof out, no proof steps written by
//! hand.
//!
//! The goal arrives as source (`theorem name (a b : Nat) : a + b = b + a := by
//! auto`), is lowered to the kernel's own `Prop`, and is then attacked by
//! rewriting: every library fact is a theorem the kernel already proves, read as
//! `lhs = rhs` at fresh variables, and a step replaces a subterm that matches
//! `lhs` with `rhs` - or the other way round - carrying the proof of that one
//! step with it. A chain of steps from the left side to the right side is closed
//! with `trans`, and the result is a `Thm`: the prover cannot claim a goal it did
//! not prove, because the only thing it can hand back is a value the kernel
//! built.
//!
//! Nothing here is trusted. Every rule is either a theorem of `peano` or an
//! axiom the kernel already names, every substitution is the kernel's own
//! `all_elim`, and every rewrite is lifted from a subterm to the whole term by
//! `add_congr`, `mul_congr` or `succ_congr`. The search is bounded twice - by
//! depth and by a budget of states kept - so a goal it cannot reach is answered
//! `unsolved` instead of searched forever, and a budget of four thousand is
//! four thousand terms rather than four thousand expansions of an unbounded
//! number of terms.
//!
//! What it does not do: no induction, no case analysis, no arithmetic on
//! numerals beyond what the rewrite rules fire on, and no goals that are not an
//! equation. `tests/prover.rs` states the corpus and the count, and
//! `tests/prover.rs::the_corpus_is_solved` fails the day the count moves down.

use std::sync::OnceLock;

use crate::recorder;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::pi;
use crate::elaborate;
use crate::source::{self, Declaration, DeclarationKind, Diagnostic, Tactic};
use crate::term_ops::{add_parts, mul_parts, sym_parts, apply_parts};

/// One rewrite rule: a theorem the kernel proves, read as `lhs = rhs` at fresh
/// variables, together with the function that builds it at any terms.
///
/// The two sides are not written here by hand. They are read off the theorem the
/// builder returns at `__r0 .. __rk`, so a pattern cannot disagree with the
/// theorem it stands for - the failure mode the statements matrix was written
/// for.
#[derive(Clone)]
pub struct Rule {
    pub name: &'static str,
    pub vars: Vec<String>,
    pub lhs: Term,
    pub rhs: Term,
    build: fn(&[Term]) -> Result<Thm, Error>,
}

impl Rule {

}

struct RuleDef {
    name: &'static str,
    arity: usize,
    build: fn(&[Term]) -> Result<Thm, Error>,
}


/// The rules the prover rewrites with: the arithmetic laws of `peano`, in the
/// form that takes the terms the pattern matched. `add_succ` and `mul_succ` are
/// here because a numeral only meets the recursive equations once it is read as a
/// successor, which `numeral_steps` does.
const RULE_DEFS: &[RuleDef] = &[
    RuleDef { name: "add_comm", arity: 2, build: add_comm },
    RuleDef { name: "add_assoc", arity: 3, build: add_assoc },
    RuleDef { name: "add4", arity: 4, build: add4 },
    RuleDef { name: "add_zero", arity: 1, build: add_zero },
    RuleDef { name: "zero_add", arity: 1, build: zero_add },
    RuleDef { name: "mul_comm", arity: 2, build: mul_comm },
    RuleDef { name: "mul_assoc", arity: 3, build: mul_assoc },
    RuleDef { name: "mul_zero", arity: 1, build: mul_zero },
    RuleDef { name: "zero_mul", arity: 1, build: zero_mul },
    RuleDef { name: "add_succ", arity: 2, build: add_succ },
    RuleDef { name: "mul_succ", arity: 2, build: mul_succ },
    RuleDef { name: "succ_mul", arity: 2, build: succ_mul },
    RuleDef { name: "distrib", arity: 3, build: distrib },
    RuleDef { name: "distrib_right", arity: 3, build: distrib_right },
];

fn build_library() -> Vec<Rule> {
    RULE_DEFS
        .iter()
        .map(|definition| {
            let vars: Vec<String> = (0..definition.arity).map(|i| format!("__r{i}")).collect();
            let arguments: Vec<Term> = vars.iter().map(|name| Term::var(name)).collect();
            let sample = (definition.build)(&arguments)
                .expect("every rule builds at its own fresh variables");
            let (lhs, rhs) = match sample.concl() {
                Prop::Eq(lhs, rhs) => (lhs.clone(), rhs.clone()),
                other => panic!(
                    "rule `{}` is not an equation: {}",
                    definition.name,
                    crate::peano::show(other)
                ),
            };
            Rule { name: definition.name, vars, lhs, rhs, build: definition.build }
        })
        .collect()
}

/// The library, built once: fourteen arithmetic laws the kernel already proves.
pub fn library() -> &'static [Rule] {
    static LIBRARY: OnceLock<Vec<Rule>> = OnceLock::new();
    LIBRARY.get_or_init(build_library)
}

/// Which side of a term a path goes into.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dir {
    Left,
    Right,
}

/// A match of a pattern against a term: the term each pattern variable stands
/// for, in the order the variables were declared.
pub(crate) fn match_pattern(
    pattern: &Term,
    subject: &Term,
    vars: &[String],
    bound: &mut Vec<Option<Term>>,
) -> bool {
    if let Term::Var(name) = pattern {
        if let Some(index) = vars.iter().position(|v| v == name) {
            return match &bound[index] {
                Some(existing) => existing == subject,
                None => {
                    bound[index] = Some(subject.clone());
                    true
                }
            };
        }
    }
    match (pattern, subject) {
        (Term::Var(a), Term::Var(b)) => a == b,
        (Term::Lit(a), Term::Lit(b)) => a == b,
        (Term::Succ(a), Term::Succ(b)) => match_pattern(a, b, vars, bound),
        (Term::add(a, b), Term::add(c, d)) | (Term::mul(a, b), Term::mul(c, d)) => {
            match_pattern(a, c, vars, bound) && match_pattern(b, d, vars, bound)
        }
        _ => false,
    }
}

/// Every subterm, root first, as a path from the root.
fn positions(term: &Term) -> Vec<Vec<Dir>> {
    let mut out = vec![Vec::new()];
    match term {
        Term::Var(_) | Term::Lit(_) | Term::App(_, _) => { }
        Term::Succ(a) => {
            for mut path in positions(a) {
                path.insert(0, Dir::Left);
                out.push(path);
            }
        }
        _ if add_parts(term).or_else(|| mul_parts(term)).is_some() => { let (a, b) = add_parts(term).or_else(|| mul_parts(term)).unwrap(); for mut path in positions(a) {
                path.insert(0, Dir::Left);
                out.push(path);
            }
            for mut path in positions(b) {
                path.insert(0, Dir::Right);
                out.push(path);
            }
        }
    }
    out
}

fn subterm<'a>(term: &'a Term, path: &[Dir]) -> Option<&'a Term> {
    let mut current = term;
    for step in path {
        current = match (current, step) {
            (Term::add(a, _), Dir::Left) | (Term::mul(a, _), Dir::Left) => a,
            (Term::add(_, b), Dir::Right) | (Term::mul(_, b), Dir::Right) => b,
            (Term::Succ(a), Dir::Left) => a,
            _ => return None,
        };
    }
    Some(current)
}

fn replace(term: &Term, path: &[Dir], with: &Term) -> Option<Term> {
    if path.is_empty() {
        return Some(with.clone());
    }
    match (term, path[0]) {
        (Term::add(a, b), Dir::Left) => {
            Some(Term::add(replace(a, &path[1..], with)?, b.clone()))
        }
        (Term::add(a, b), Dir::Right) => {
            Some(Term::add(a.clone(), replace(b, &path[1..], with)?))
        }
        (Term::mul(a, b), Dir::Left) => {
            Some(Term::mul(replace(a, &path[1..], with)?, b.clone()))
        }
        (Term::mul(a, b), Dir::Right) => {
            Some(Term::mul(a.clone(), replace(b, &path[1..], with)?))
        }
        (Term::Succ(a), Dir::Left) => {
            Some(Term::Succ(Box::new(replace(a, &path[1..], with)?)))
        }
        _ => { sigha_base::law!(catchall); None }
    }
}


/// One rewrite step: the term after it, and the theorem that says the step is
/// the one the kernel checked.
struct Step {
    next: Term,
    proof: Thm,
    /// Which law made it, or `None` for one of the numeral steps. The name is
    /// what `simplify` uses to pick the steps that only ever reduce, and
    /// `reversed` says whether the law was read backwards: `add_succ` forwards
    /// reduces `x + S(y)` and backwards grows it, so the name alone would let a
    /// loop into `simplify`.
    rule: Option<&'static str>,
    reversed: bool,
}




/// The summands of a sum, right-nested: `a + (b + c)` is `a`, `b`, `c`.
fn summands(e: &Term) -> Vec<Term> {
    let mut out = Vec::new();
    let mut current = e;
    while let Term::add(left, right) = current {
        out.push((**left).clone());
        current = right;
    }
    out.push(current.clone());
    out
}

/// The sum without `d` on the right, when the last summand is exactly `d`.
fn strip_sum(e: &Term, d: &Term) -> Option<Term> {
    match e {
        _ if add_parts(e).map(|(_, r)| r == d).unwrap_or(false) => { let (left, _) = add_parts(e).unwrap(); Some(left.clone()) },
        _ if add_parts(e).is_some() => { let (left, right) = add_parts(e).unwrap(); Some(Term::add(left.clone(), strip_sum(right, d)?)) },
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// A key that makes two terms the same node in the search's visited set.
pub(crate) fn key(term: &Term) -> String {
    match term {
        Term::Var(name) => format!("v{name}"),
        Term::Lit(n) => format!("#{n}"),
        Term::Succ(a) => format!("S({})", key(a)),
        _ if add_parts(term).is_some() => { let (a, b) = add_parts(term).unwrap(); format!("+({},{})", key(a), key(b)) },
        _ if mul_parts(term).is_some() => { let (a, b) = mul_parts(term).unwrap(); format!("*({},{})", key(a), key(b)) },
        _ if apply_parts(term).is_some() => { let (head, args) = apply_parts(term).unwrap(); 
            let mut out = format!("@{}(", key(head));
            for arg in args {
                out.push_str(&key(arg));
                out.push(',');
            }
            out.push(')');
            out
        }
        Term::App(_, _) if sym_parts(term).is_some() => { let (name, args) = sym_parts(term).unwrap(); 
            let mut out = format!("a{name}(");
            for arg in args {
                out.push_str(&key(arg));
                out.push(',');
            }
            out.push(')');
            out
        }
    }
}

/// How hard the prover may look.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// The longest chain of rewrites it will try.
    pub depth: usize,
    /// How many new states it may keep in total, across every depth.
    ///
    /// Counted per state the frontier stores, not per state it expands: an
    /// expansion is one term and produces every rewrite at every subterm of it,
    /// so counting expansions counts the side that does not grow while the
    /// states - each carrying its own proof - are what the memory is.
    pub budget: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits { depth: 4, budget: 3_000 }
    }
}

/// A proof the kernel built, with what it cost.
#[derive(Clone, Debug)]
pub struct Proof {
    pub theorem: Thm,
    pub steps: usize,
}

impl Proof {
    /// Render the derivation of this theorem without rerunning proof search.
    pub fn artifact(&self) -> Result<String, Error> {
        recorder::emit(&self.theorem)
    }
}

/// The laws that only ever make a term smaller or plainer. A numeral read as a
/// successor is the one step that grows a term, and it is here because it is what
/// lets the recursive equations fire at all.
fn reducing(step: &Step) -> bool {
    if step.reversed {
        return false;
    }
    match step.rule {
        None => true,
        Some(name) => reduces(name),
    }
}

/// Whether this law, applied forwards, only ever makes a term smaller or plainer.
///
/// The same list `reducing` reads, by name, so a layer that wants to try the laws
/// that reduce before the ones that rearrange does not keep a second copy of it.
/// A law that is not here is not forbidden, it is only tried later: `add_comm`
/// rewrites `a + 0` to `0 + a`, which is true and is not progress towards `a`.
pub(crate) fn reduces(name: &str) -> bool {
    matches!(
        name,
        "add_zero"
            | "zero_add"
            | "mul_zero"
            | "zero_mul"
            | "add_succ"
            | "mul_succ"
            | "succ_mul"
            | "distrib"
            | "distrib_right"
    )
}


/// `Lit n` written as a tower of successors, which is the shape `pow_succ` builds.
fn successors(n: u128) -> Term {
    let mut out = Term::Lit(0);
    for _ in 0..n {
        out = Term::Succ(Box::new(out));
    }
    out
}


fn count_successors(term: &Term) -> usize {
    numeral_value(term).map_or(0, |n| n as usize)
}

/// The number a term is, if it is a numeral written any of the ways a numeral can
/// be written.
fn numeral_value(term: &Term) -> Option<u128> {
    match term {
        Term::Lit(n) => Some(*n),
        Term::Succ(inner) => numeral_value(inner).map(|n| n + 1),
        _ => { sigha_base::law!(catchall); None }
    }
}

/// The prover's own normal form.
///
/// This is the two-sided sort: expand a side, sort its monomials, and compare the
/// two sorted sums. It is the tree's only *refutation* normal form: it decides a
/// refutation and proves nothing, and the separate `ring.rs` normaliser was deleted
/// on 13 December 2026 with the theorems that leaned on it. The normaliser that
/// builds proofs is `eisenstein::expand_all` with `same_terms_flat`.
/// A theorem this closes is marked `prover_backed` in the catalogue,
/// because a search answered it and nobody wrote the proof.
/// The polynomial normal form of a term, or `None` when the term is outside the
/// fragment this decides: `+` and `*` over variables, with no numeral and no
/// successor.
///
/// The restriction is the soundness argument, not a convenience. Inside the
/// fragment the two sides of an equation are equal exactly when their normal forms
/// are, so two different normal forms refute the goal. A numeral would break that:
/// `2 * a` and `a + a` are equal in the naturals and have different normal forms
/// here, because a coefficient is not a monomial.
fn polynomial(term: &Term) -> Option<Term> {
    let mut monomials = monomials(term)?;
    monomials.sort_by_key(|m| key(&build_product(m)));
    let mut out: Option<Term> = None;
    for monomial in &monomials {
        let product = build_product(monomial);
        out = Some(match out {
            None => product,
            Some(acc) => acc + product,
        });
    }
    Some(out.unwrap_or(Term::Lit(0)))
}

fn monomials(term: &Term) -> Option<Vec<Vec<Term>>> {
    match term {
        Term::Var(name) => Some(vec![vec![Term::var(name)]]),
        _ if add_parts(term).is_some() => { let (a, b) = add_parts(term).unwrap(); 
            let mut out = monomials(a)?;
            out.extend(monomials(b)?);
            Some(out)
        }
        _ if mul_parts(term).is_some() => { let (a, b) = mul_parts(term).unwrap(); 
            let left = monomials(a)?;
            let right = monomials(b)?;
            let mut out = Vec::new();
            for x in &left {
                for y in &right {
                    let mut product: Vec<Term> = x.clone();
                    product.extend(y.iter().cloned());
                    product.sort_by_key(key);
                    out.push(product);
                }
            }
            Some(out)
        }
        _ => { sigha_base::law!(catchall); None }
    }
}

fn build_product(factors: &[Term]) -> Term {
    let mut out: Option<Term> = None;
    for factor in factors {
        out = Some(match out {
            None => factor.clone(),
            Some(acc) => acc * factor.clone(),
        });
    }
    out.unwrap_or(Term::Lit(1))
}

/// A right-nested sum of a list: `s1 + (s2 + (s3 + ...))`.
fn nest(list: &[Term]) -> Option<Term> {
    let mut out: Option<Term> = None;
    for term in list.iter().rev() {
        out = Some(match out {
            None => term.clone(),
            Some(acc) => term.clone() + acc,
        });
    }
    out
}




/// How many nodes of sorting work the normal form may do before it gives up.
///
/// Measured, not chosen for looks. The sort is a bubble sort: one exchange per
/// inverted pair, and every exchange rebuilds the whole sum and carries a proof
/// of it, so one exchange costs the size of the term it rebuilds and the memory
/// is that size times the number of exchanges. Measured on a permutation of `m`
/// monomials of `w` factors each, one side, on this machine:
///
/// | m | w | nodes | exchanges | steps | heap |
/// |---|---|---|---|---|---|
/// | 32 | 3 | 191 | 312 | 54,792 | 33 MB |
/// | 56 | 3 | 335 | 1,210 | 196,302 | 199 MB |
/// | 32 | 8 | 511 | 312 | 373,192 | 180 MB |
/// | 48 | 8 | 767 | 840 | 614,000 | 427 MB |
///
/// The work is exchanges times nodes, and about half a kilobyte of heap goes
/// with every unit of it. The largest normal form this tree builds is
/// `affine::compose_is_associative`'s translation coordinate, 284 exchanges of
/// 171 nodes: 48,564 units. The bound is eight times that.
const SORT_WORK_LIMIT: usize = 400_000;

/// The largest term, in nodes, the normal form is attempted on at all.
///
/// One exchange rebuilds the whole term, so this is the other half of the same
/// product. Measured on permutations of `m` monomials of `w` factors: 32x8 is
/// 511 nodes and closes in 3.8 s at 339 MB, 48x8 is 767 and 10.1 s at 705 MB,
/// 64x8 is 1,023 and was killed. The largest normal form this tree builds is
/// 171 nodes (`affine::compose_is_associative`'s translation coordinate), so
/// this is four and a half times the tree's own worst case.
const NORMAL_TERM_LIMIT: usize = 768;

/// The number of nodes in a term, which is what one exchange costs to rebuild.
fn nodes(term: &Term) -> usize {
    match term {
        Term::Var(_) | Term::Lit(_) | Term::App(_, _) => { 1 },
        Term::Succ(a) => 1 + nodes(a),
        _ if add_parts(term).or_else(|| mul_parts(term)).is_some() => { let (a, b) = add_parts(term).or_else(|| mul_parts(term)).unwrap(); 1 + nodes(a) + nodes(b) },
    }
}


/// The product of a monomial: `[a, b, c]` reads as `a * (b * c)`.
fn nest_mul(list: &[Term]) -> Option<Term> {
    let mut out: Option<Term> = None;
    for term in list.iter().rev() {
        out = Some(match out {
            None => term.clone(),
            Some(acc) => term.clone() * acc,
        });
    }
    out
}

/// The terms of a polynomial, one monomial product per entry.
fn mono_terms(monomials: &[Vec<Term>]) -> Result<Vec<Term>, Error> {
    monomials
        .iter()
        .map(|mono| nest_mul(mono).ok_or(Error::Shape("poly: an empty monomial")))
        .collect()
}

/// The sum of a polynomial: its monomial products, added right to left.
fn poly_sum(monomials: &[Vec<Term>]) -> Result<Term, Error> {
    nest(&mono_terms(monomials)?).ok_or(Error::Shape("poly: an empty polynomial"))
}





/// How many monomials the expansion may produce before it gives up and leaves
/// the goal to the search. Measured, not chosen for looks: `(a+b+c)*(a+b+c)` is
/// nine monomials and closes, and a bound keeps a large product from spending
/// the whole budget on a proof nobody asked for.
const POLY_LIMIT: usize = 64;







/// Prove `goal` if a chain of rewrites reaches its right side from its left one.
///
/// `Ok(None)` means the search ended without a proof: either the goal is not an
/// equation, or no chain was found inside the bounds. It never means "probably
/// true".
///
/// The search runs from both ends at once and stops where the two meet. One
/// direction alone reaches `a * 2 = a + a` in six rewrites - a numeral is only a
/// successor after `numeral_steps` reads it, so the chain is longer than the
/// statement looks - and a breadth-first search to depth six is 3000 states wide.
/// Meeting in the middle is the same six rewrites at half the width.
pub fn prove(goal: &Prop, limits: Limits) -> Result<Option<Proof>, Error> {
    prove_with(goal, &[], limits)
}

/// `prove`, with equations a goal is allowed to assume as rewrite rules.
///
/// The assumptions are not axioms: each one enters the proof through
/// `recorder::assume`, so the theorem the search builds carries it as a hypothesis
/// and the caller has to discharge it - which is exactly what `imp_intro` and
/// `recorder::induction` do.
pub fn prove_with(
    goal: &Prop,
    assumed: &[Prop],
    limits: Limits,
) -> Result<Option<Proof>, Error> {
    prove_with_in(goal, assumed, None, limits)
}



/// One side of the search: every term it reached, and the proof that the term it
/// started from is equal to it.
struct Frontier {
    terms: std::collections::HashMap<String, (Term, Thm)>,
    queue: Vec<String>,
}

impl Frontier {
    fn start(term: &Term) -> Result<Frontier, Error> {
        let mut terms = std::collections::HashMap::new();
        terms.insert(key(term), (term.clone(), recorder::refl(term)?));
        Ok(Frontier { terms, queue: vec![key(term)] })
    }
}


/// The statement of a declaration as a type of the Pi layer: one Pi per binder,
/// the kernel's proposition at the end.
///
/// This is the elaboration the prover did not have: until now a goal was a kernel
/// `Prop` and nothing else, so the Pi layer could not be asked about it. Now the
/// statement has a type - `Pi (a : Nat). Pi (b : Nat). Prop(a + b = b + a)` - and
/// `pi::infer` types it.
pub fn pi_statement(declaration: &Declaration) -> Result<pi::Term, Diagnostic> {
    pi_statement_in(declaration, &crate::data::Env::new())
}

/// The same elaboration, against the inductive environment the declaration is
/// written in: a domain that names a declared type bridges to `pi::Term::declared`.
pub fn pi_statement_in(
    declaration: &Declaration,
    env: &crate::data::Env,
) -> Result<pi::Term, Diagnostic> {
    to_pi_type(&statement_of(declaration)?, env).map_err(|message| Diagnostic {
        span: declaration.span,
        message,
    })
}

fn to_pi_type(prop: &Prop, env: &crate::data::Env) -> Result<pi::Term, String> {
    match prop {
        Prop::All(name, body) => Ok(pi::Term::pi(
            name,
            pi::Term::nat(),
            to_pi_type(body, env)?,
        )),
        Prop::AllOf(domain, names, body) => {
            let mut ty = to_pi_type(body, env)?;
            let domain = domain_term(domain, env)?;
            for name in names.iter().rev() {
                ty = pi::Term::pi(name, domain.clone(), ty);
            }
            Ok(ty)
        }
        other => {
            sigha_base::law!(catchall);
            Ok(pi::Term::prop(other.clone()))
        }
    }
}

/// The Pi-layer type a quantifier's domain stands for.
///
/// `Nat` is the one type the layer has of its own: `pi::Term` names `Nat` and no
/// declared inductive, so `C3` - declared in the kernel's `data::Env` - has no
/// type here to bind yet, and bridging it needs a type former for a declared name
/// rather than a line in this match. `Z` is not a type at all but a quotient:
/// `ZEq(a, b, c, d)` is a relation on pairs, and a quantifier over a quotient is
/// the quotients stage, which is not approved. Both are refused with the reason,
/// because reading them as `Nat` is what the bridge did before it could tell.
fn domain_term(domain: &str, env: &crate::data::Env) -> Result<pi::Term, String> {
    if domain == "Z" {
        return Err(
            "`Z` is not a type in the Pi layer; `Z` is a quotient on pairs, which the Pi layer \
             cannot bind (the quotients stage is not approved)"
                .to_string(),
        );
    }
    if domain == "Nat" {
        return Ok(pi::Term::nat());
    }
    // `A -> B` is `Pi (_ : A). B`, and the arrow is the one type former the
    // quantifier's domain syntax writes for itself.
    if let Some((head, tail)) = domain.split_once("->") {
        return Ok(pi::Term::pi(
            "_",
            domain_term(head.trim(), env)?,
            domain_term(tail.trim(), env)?,
        ));
    }
    if env.signature(domain).is_some() {
        return Ok(pi::Term::declared(domain));
    }
    Err(format!(
        "`{domain}` is not a type in the Pi layer; it is neither `Nat`, an arrow over types \
         the layer has, nor a type declared in the environment this statement is checked in"
    ))
}

/// The prover's answer as a term of the Pi layer.
///
/// The kernel's `All` is the Pi over the naturals at `Prop`, so a closed universal
/// the prover proved is exactly an inhabitant of `Π (x : Nat). Prop(body)`. That
/// is the one place the two layers meet, and it is the kernel's theorem that is
/// read - not a second proof written in a second language. A goal that is not a
/// universal, or a proof that carries a hypothesis, is refused by `pi::Term::all`
/// itself rather than by a check here.
pub fn as_pi(proof: &Proof) -> Result<pi::Term, Error> {
    pi::Term::all(&proof.theorem)
}



/// Is this equation refuted by the polynomial decision?
///
/// The two sides are equal exactly when their normal forms are, inside the
/// fragment `polynomial` accepts, so two different normal forms are a refutation
/// and not a failure to find a proof. Nothing else is decided here.
fn refuted(body: &Prop) -> bool {
    let Prop::Eq(lhs, rhs) = body else { return false };
    match (polynomial(lhs), polynomial(rhs)) {
        (Some(left), Some(right)) => key(&left) != key(&right),
        _ => false,
    }
}

/// Everything the prover knows, in the order it tries it: the search, then
/// induction on a variable.
pub fn prove_goal(goal: &Prop, limits: Limits) -> Result<Option<Proof>, Error> {
    prove_goal_in(goal, None, limits)
}


/// What the prover did with one declaration of a source file.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub name: String,
    pub statement: Prop,
    pub proof: Option<Proof>,
}

impl Outcome {
    pub fn solved(&self) -> bool {
        self.proof.is_some()
    }
}

/// The statement a declaration makes, with its binders closed over it.
///
/// A file that wrote no definition reads the same as it did before there was an
/// elaborator: the lowering is `elaborate::statement` at an empty table.
pub fn statement_of(declaration: &Declaration) -> Result<Prop, Diagnostic> {
    elaborate::statement(declaration, &crate::defs::Defs::default())
}

/// The same statement, with the definitions the file declared before it unfolded.
///
/// Every application of a definition is replaced by the body it names here, so
/// what the prover is handed - and what the kernel checks - is a proposition the
/// kernel can read: `kernel::mk` refuses a theorem that still names a definition.
pub fn statement_of_in(declaration: &Declaration, defs: &crate::defs::Defs) -> Result<Prop, Diagnostic> {
    elaborate::statement(declaration, defs)
}

/// The same, against the inductive environment the file declared: a term that
/// names a constructor is a symbol of that environment, not a variable.
pub fn statement_of_in_env(
    declaration: &Declaration,
    defs: &crate::defs::Defs,
    env: &crate::data::Env,
) -> Result<Prop, Diagnostic> {
    elaborate::statement_in(declaration, defs, env)
}

/// What a file did: the definitions it added to the table, and the goals the
/// prover closed.
#[derive(Clone, Debug, Default)]
pub struct Checked {
    pub definitions: Vec<String>,
    /// The definitions whose body is a proposition, by name. They are in
    /// `definitions` too: this says which kind each one is, because a counter
    /// that cannot tell them apart cannot say what the language can write.
    pub propositions: Vec<String>,
    pub inductives: Vec<String>,
    pub outcomes: Vec<Outcome>,
}


/// Run a tactic script on a goal.
///
/// A script is a list of steps applied to the one goal in hand, in order. `auto`
/// is not a step: it hands the goal to the search, which is what `:= by auto` has
/// always done, so a script that names nothing but `auto` reads exactly as it did
/// before there was an executor.
///
/// What a script cannot say yet: a step that splits the goal into more than one.
/// `constructor` on a conjunction makes two goals, and a flat list has no way to
/// say which of the following steps belongs to which half. That is refused by
/// name rather than guessed at; a block form is what closes it, and it is a
/// decision about the surface, not about the engine.
///
/// `Ok(None)` is a script that ran out of steps with the goal still open, which is
/// an unsolved goal and not an error.
///
/// The one walker: `:= by` blocks reach it through `check_module`, and a
/// standalone script reaches it through `script::run`. It is `pub(crate)` so
/// there is one meaning for a step and not two.
pub(crate) fn run_script(
    script: &[Tactic],
    statement: &Prop,
    env: Option<&crate::data::Env>,
    limits: Limits,
) -> Result<Option<Proof>, String> {
    use crate::tactics::{Goal, Outcome, Tactic as Step};

    let mut goal = Goal::new(statement.clone());
    let mut builds: Vec<Box<dyn FnOnce(Vec<Thm>) -> Result<Thm, Error>>> = Vec::new();
    let mut closed: Option<Thm> = None;
    // The cost of the script is the cost of the searches it runs plus one for
    // each step the kernel takes on its own. `Proof::steps` counts search steps
    // everywhere else in this module, so a script that is one `auto` reports what
    // `:= by auto` reported before there was an executor.
    let mut steps = 0usize;
    for (index, step) in script.iter().enumerate() {
        let number = index + 1;
        if closed.is_some() {
            return Err(format!("step {number} comes after the goal was already closed"));
        }
        if matches!(step, Tactic::Auto) {
            let assumed: Vec<Prop> =
                goal.hyps().iter().filter_map(|h| h.prop().cloned()).collect();
            let found = if assumed.is_empty() {
                prove_goal_in(goal.target(), env, limits)
            } else {
                prove_with(goal.target(), &assumed, limits)
            }
            .map_err(|error| {
                format!("step {number} (`auto`): the kernel refused a search step: {error:?}")
            })?;
            match found {
                Some(proof) => {
                    steps += proof.steps;
                    closed = Some(proof.theorem);
                }
                None => return Ok(None),
            }
            continue;
        }
        // `intros` is the plural form and means every binder in reach; `intro`
        // names one. The engine's step is one binder, so the plural is the step
        // repeated while it applies, which is the only reading of the two forms
        // that keeps them different from each other.
        if matches!(step, Tactic::Intros) {
            let mut applied = 0usize;
            loop {
                // A binder and an implication's antecedent are both what `intros`
                // takes, and the engine has one step for each.
                let taken = crate::tactics::Intros
                    .apply(&goal)
                    .map_err(|error| {
                        format!("step {number} (`intros`): the kernel refused it: {error:?}")
                    })?
                    .or(crate::tactics::Imp.apply(&goal).map_err(|error| {
                        format!("step {number} (`intros`): the kernel refused it: {error:?}")
                    })?);
                let Some(outcome) = taken else { break };
                match outcome {
                    Outcome::Split { mut goals, build } if goals.len() == 1 => {
                        steps += 1;
                        goal = goals.remove(0);
                        builds.push(build);
                        applied += 1;
                    }
                    _ => break,
                }
            }
            if applied == 0 {
                return Err(format!(
                    "step {number} (`intros`) does not apply to this goal: {}",
                    crate::peano::show(goal.target())
                ));
            }
            continue;
        }
        let tactic: &dyn Step = match step {
            Tactic::Intro(written) => {
                // `intro x` names the binder it opens. The engine takes the name
                // from the goal, so a name written here that is not the goal's
                // would be a word the step did not mean: refuse it rather than
                // read it as `intro` and let the script say one thing and do
                // another.
                if let (Some(written), Prop::All(bound, _)) = (written, goal.target()) {
                    if written != bound {
                        return Err(format!(
                            "step {number} (`intro {written}`): the goal's binder is `{bound}`"
                        ));
                    }
                }
                &crate::tactics::Intros
            }
            Tactic::Rfl => &crate::tactics::Refl,
            Tactic::Exact(_) | Tactic::Assumption => &crate::tactics::Exact,
            Tactic::Constructor => &crate::tactics::Split,
            Tactic::Left => &crate::tactics::OrLeft,
            Tactic::Le => &crate::tactics::Le,
            Tactic::Zeq => &crate::tactics::Zeq,
            Tactic::Eval => &crate::tactics::Eval,
            Tactic::Right => &crate::tactics::OrRight,
            Tactic::Apply(_) => {
                return Err(format!(
                    "step {number} (`apply`): the surface has this form and this build has no step for it"
                ))
            }
            Tactic::ExactLaw(name) => {
                let step = crate::tactics::ExactLaw { name };
                let found = step.apply(&goal).map_err(|error| {
                    format!("step {number} (`exact_law {name}`): the kernel refused it: {error:?}")
                })?;
                match found {
                    Some(Outcome::Closed(theorem)) => {
                        steps += 1;
                        closed = Some(theorem);
                    }
                    _ => {
                        return Err(format!(
                            "step {number} (`exact_law {name}`): the law does not conclude this goal at the arguments the goal fixes: {}",
                            crate::peano::show(goal.target())
                        ))
                    }
                }
                continue;
            }
            Tactic::Exists(_) | Tactic::Obtain(_) => {
                return Err(format!(
                    "step {number}: `exists` and `obtain` are the kernel walker's steps, and this engine has no meaning for them yet"
                ))
            }
            Tactic::Intros => unreachable!("handled above"),
            Tactic::Auto => unreachable!("handled above"),
        };
        let outcome = tactic.apply(&goal).map_err(|error| {
            format!("step {number} (`{}`): the kernel refused it: {error:?}", tactic.name())
        })?;
        match outcome {
            None => {
                return Err(format!(
                    "step {number} (`{}`) does not apply to this goal: {}",
                    tactic.name(),
                    crate::peano::show(goal.target())
                ))
            }
            Some(Outcome::Closed(thm)) => {
                steps += 1;
                closed = Some(thm);
            }
            Some(Outcome::Split { mut goals, build }) => {
                if goals.len() != 1 {
                    return Err(format!(
                        "step {number} (`{}`) splits the goal into {} goals, and a flat script has no way to say which step belongs to which",
                        tactic.name(),
                        goals.len()
                    ));
                }
                steps += 1;
                goal = goals.remove(0);
                builds.push(build);
            }
        }
    }
    let Some(mut theorem) = closed else { return Ok(None) };
    while let Some(build) = builds.pop() {
        theorem = build(vec![theorem])
            .map_err(|error| format!("the script's steps do not compose: {error:?}"))?;
    }
    Ok(Some(Proof { theorem, steps }))
}

/// Prove every `:= by auto` declaration in a source file.
///
/// A declaration with a proof script is refused rather than skipped: this build
/// proves goals, it does not replay proof scripts, and a file that half-runs
/// would be a file whose result means nothing.
pub fn check_source(text: &str, limits: Limits) -> Result<Vec<Outcome>, Diagnostic> {
    Ok(check_module(text, limits)?.outcomes)
}

/// The same, keeping the definitions the file declared.
///
/// A `def` is elaborated, checked, and added to the table the rest of the file is
/// read against. It proves nothing, because it claims nothing: it says a name
/// stands for a term, and the theorems that use it are what the kernel checks,
/// after the name has been unfolded away.
pub fn check_module(text: &str, limits: Limits) -> Result<Checked, Diagnostic> {
    let module = source::parse(text)?;
    let mut env = elaborate::environment(&module)?;
    let mut defs = crate::defs::Defs::default();
    let mut checked = Checked::default();
    for declaration in &module.declarations {
        match declaration.kind {
            DeclarationKind::Definition => {
                let definition = elaborate::definition_in(declaration, &mut env, &defs)?;
                let name = match definition {
                    elaborate::Elaborated::Term(def) => {
                        let name = def.name.clone();
                        defs.insert(def)
                            .map_err(|message| Diagnostic { span: declaration.span, message })?;
                        name
                    }
                    elaborate::Elaborated::Function(name) => name,
                    elaborate::Elaborated::Prop(def) => {
                        let name = def.name.clone();
                        defs.insert_prop(*def)
                            .map_err(|message| Diagnostic { span: declaration.span, message })?;
                        checked.propositions.push(name.clone());
                        name
                    }
                };
                checked.definitions.push(name);
                continue;
            }
            DeclarationKind::Inductive => {
                // Declared above, into the environment the rest of the file is
                // read against. It claims nothing to prove: what a declaration
                // claims is checked by `data::Env::declare`, which has already
                // refused a bad one.
                checked.inductives.push(declaration.name.clone().unwrap_or_default());
                continue;
            }
            DeclarationKind::Theorem | DeclarationKind::Example => {}
        }
        let script = match &declaration.proof {
            source::Proof::Tactics(script) => script,
            _ => {
                return Err(Diagnostic {
                    span: declaration.span,
                    message: "a theorem is proved by a tactic script".to_string(),
                })
            }
        };
        let statement = statement_of_in_env(declaration, &defs, &env)?;
        let proof = run_script(script, &statement, Some(&env), limits).map_err(|message| Diagnostic {
            span: declaration.span,
            message,
        })?;
        let name = declaration
            .name
            .clone()
            .unwrap_or_else(|| format!("example at line {}", declaration.span.line));
        checked.outcomes.push(Outcome { name, statement, proof });
    }
    Ok(checked)
}

/// The prover's tests: goals in, kernel-checked proofs out.
///
/// Every goal here is written the way a person writes one - `theorem name (a b :
/// Nat) : a + b = b + a := by auto` - and the prover has to find the proof
/// itself. Nothing here builds a `Thm`, names a rule, or writes a step: the only
/// thing asserted about a solved goal is that the kernel's own value concludes
/// exactly the statement that was written down.
///
/// Two counts are pinned. `SOLVED` is how many goals the prover closes unaided,
/// and it is the number that has to go up; `three_terms` pins how many rewrite
/// steps one of them takes, so a prover that got slower says so here.
///
/// These live here rather than in `tests/` because the crate's matrix gate asks
/// every test in `crates/burhan/tests` to be the evidence of a matrix cell, and no
/// cell is about the prover.
#[cfg(test)]
mod tests {
    use super::*;

    /// The goals, in source, exactly as a user would write them.
///
/// The declarations start at column 1 because the parser ends a `by` script on a
/// line that begins a new declaration in the first column: an indented `theorem`
/// is read as another tactic. That is the parser's rule, not this file's choice.
    const CORPUS: &str = r#"burhan 1

theorem add_comm_goal (a b : Nat) : a + b = b + a := by auto
theorem add_assoc_goal (a b c : Nat) : (a + b) + c = a + (b + c) := by auto
theorem add_zero_goal (a : Nat) : a + 0 = a := by auto
theorem zero_add_goal (a : Nat) : 0 + a = a := by auto
theorem mul_comm_goal (a b : Nat) : a * b = b * a := by auto
theorem mul_assoc_goal (a b c : Nat) : (a * b) * c = a * (b * c) := by auto
theorem mul_zero_goal (a : Nat) : a * 0 = 0 := by auto
theorem zero_mul_goal (a : Nat) : 0 * a = 0 := by auto
theorem distrib_goal (a b c : Nat) : a * (b + c) = a * b + a * c := by auto
theorem distrib_right_goal (a b c : Nat) : (a + b) * c = a * c + b * c := by auto
theorem three_terms (a b c : Nat) : a + b + c = c + b + a := by auto
theorem add4_goal (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by auto
theorem ground_add : 2 + 3 = 5 := by auto
theorem ground_mul : 2 * 3 = 6 := by auto
theorem plus_two (a : Nat) : a + 2 = 2 + a := by auto
theorem times_two (a : Nat) : a * 2 = a + a := by auto
theorem two_times (a : Nat) : 2 * a = a + a := by auto
theorem times_three (a : Nat) : a * 3 = a + a + a := by auto
theorem two_distrib (a b : Nat) : (a + b) * 2 = a * 2 + b * 2 := by auto
theorem square (a b : Nat) : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by auto
theorem swap4 (a b c d : Nat) : a + (b + c) + d = d + (c + b) + a := by auto
theorem square_pow (a : Nat) : a ^ 2 = a * a := by auto
theorem cube_pow (a : Nat) : a ^ 3 = a * a * a := by auto
theorem one_pow (a : Nat) : a ^ 1 = a := by auto
theorem zero_pow (a : Nat) : a ^ 0 = 1 := by auto
theorem sum_square (a b : Nat) : (a + b) ^ 2 = (a + b) * (a + b) := by auto
theorem succ_shift (a : Nat) : a + S(0) = S(a) := by auto
theorem mixed_deep (a b : Nat) : (a + b) * (a + b) + 0 = a * a + a * b + b * a + b * b := by auto
theorem with_hypothesis (a b : Nat) : a = b -> a + 0 = b + 0 := by auto
theorem comm_under_hypothesis (a b c : Nat) : a + b = c -> b + a = c := by auto
theorem reorder5 (a b c d e : Nat) : a + (b + (c + (d + e))) = e + (d + (c + (b + a))) := by auto
theorem reorder6 (a b c d e f : Nat) : a + (b + (c + (d + (e + f)))) = f + (e + (d + (c + (b + a)))) := by auto
theorem reorder8 (a b c d e f g h : Nat) : a + (b + (c + (d + (e + (f + (g + h)))))) = h + (g + (f + (e + (d + (c + (b + a)))))) := by auto
theorem reorder10 (a b c d e f g h i j : Nat) : a + (b + (c + (d + (e + (f + (g + (h + (i + j)))))))) = j + (i + (h + (g + (f + (e + (d + (c + (b + a)))))))) := by auto
theorem square3 (a b c : Nat) : (a + b + c) * (a + b + c) = a * a + a * b + a * c + b * a + b * b + b * c + c * a + c * b + c * c := by auto
theorem square3_reordered (a b c : Nat) : (a + b + c) * (a + b + c) = c * c + b * b + a * a + c * b + b * c + a * c + c * a + b * a + a * b := by auto
theorem square4 (a b c d : Nat) : (a + b + c + d) * (a + b + c + d) = a * a + a * b + a * c + a * d + b * a + b * b + b * c + b * d + c * a + c * b + c * c + c * d + d * a + d * b + d * c + d * d := by auto
theorem dist3_right (a b c d : Nat) : (a + b + c) * d = a * d + b * d + c * d := by auto
theorem dist3_left (a b c d : Nat) : d * (a + b + c) = d * a + d * b + d * c := by auto
theorem quad_reordered (a b c d : Nat) : (b + a) * (d + c) = a * c + b * d + a * d + b * c := by auto
theorem sum_under_succ (a b c : Nat) : S(a + b + c) = S(c + a + b) := by auto
"#;

    /// How many goals of `CORPUS` the prover closes on its own. The number only
    /// goes up: a change that loses one is a change that has to explain itself.
    const SOLVED: usize = 41;

    #[test]
    fn every_proof_is_a_term_of_the_pi_layer() {
        // The prover targets one type layer and not a second copy of it: each
        // proof it returns is read by `pi::Term::all` as a Pi over the naturals,
        // and the Pi layer's own checker types it.
        let outcomes = check_source(CORPUS, Limits::default()).expect("the corpus parses");
        let mut checked = 0usize;
        for outcome in &outcomes {
            let Some(proof) = &outcome.proof else { continue };
            // A goal with binders is a universal and reads as a Pi; a goal with
            // none (`2 * 3 = 6`) is a closed theorem and reads as a proof of its
            // own statement. Both are the Pi layer's atoms over the same kernel
            // value, and neither is a second proof.
            let term = match proof.theorem.concl() {
                Prop::All(_, _) => as_pi(proof).expect("a closed universal is a Pi term"),
                _ => pi::Term::proof(&proof.theorem).expect("a closed theorem is a proof"),
            };
            pi::infer(&pi::Ctx::new(), &term).expect("the Pi layer types the proof");
            checked += 1;
        }
        assert_eq!(checked, SOLVED, "every solved goal reaches the Pi layer");
    }

    #[test]
    fn applying_a_proved_goal_reaches_a_kernel_statement() {
        // `Π (a : Nat). Prop(0 + a = a)` applied to `3` has type `Prop(0 + 3 = 3)`:
        // the Pi's elimination arrives at a proposition the kernel states.
        let text = "burhan 1\n\ntheorem zero_add_goal (a : Nat) : 0 + a = a := by auto\n";
        let outcomes = check_source(text, Limits::default()).expect("the file parses");
        let proof = outcomes[0].proof.as_ref().expect("it is proved");
        let term = as_pi(proof).expect("it is a Pi term");
        let applied = pi::Term::app(term, pi::Term::lit(3));
        let ty = pi::infer(&pi::Ctx::new(), &applied).expect("the application types");
        let expected = pi::Term::prop(Prop::Eq(
            Term::Lit(0) + Term::Lit(3),
            Term::Lit(3),
        ));
        assert!(
            pi::def_eq(&ty, &expected).expect("both are terms"),
            "the result type is the kernel statement at 3: {}",
            pi::show(&ty)
        );
    }

    #[test]
    fn the_corpus_is_solved() {
        let outcomes =
            check_source(CORPUS, Limits::default()).expect("the corpus is a source file");
        assert_eq!(outcomes.len(), SOLVED, "every declaration in the corpus is a goal");
        let solved: Vec<&str> = outcomes
            .iter()
            .filter(|outcome| outcome.solved())
            .map(|outcome| outcome.name.as_str())
            .collect();
        assert_eq!(
            solved.len(),
            SOLVED,
            "solved {solved:?} of {} goals",
            outcomes.len()
        );
        for outcome in &outcomes {
            let proof = outcome.proof.as_ref().expect("this goal is in SOLVED");
            assert_eq!(
                proof.theorem.concl(),
                &outcome.statement,
                "the proof of `{}` has to conclude the statement that was written",
                outcome.name
            );
        }
    }

    /// The first definition written in the language, end to end: the file declares
    /// `double`, the prover closes its definitional equation, and the kernel
    /// checks a theorem that never names it.
    #[test]
    fn a_definition_is_written_in_the_language_and_its_equation_is_proved() {
        let source = r#"burhan 1
def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double(n) = n + n := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        assert_eq!(checked.definitions, vec!["double".to_string()]);
        let outcome = &checked.outcomes[0];
        let proof = outcome.proof.as_ref().expect("the definitional equation is proved");
        let body = Term::var("n") + Term::var("n");
        assert_eq!(
            proof.theorem.concl(),
            &Prop::All("n".into(), Box::new(Prop::Eq(body.clone(), body))),
            "the kernel's conclusion is the body, not the name"
        );
        assert!(proof.theorem.hyps().is_empty(), "the equation is closed");
        assert!(proof.theorem.steps() > 0, "a closed theorem costs at least one kernel step");
    }

    /// A definition is unfolded everywhere it is written, not only where it is
    /// the whole statement: a numeral, a successor, and a definition written in
    /// terms of another one.
    #[test]
    fn a_definition_unfolds_inside_a_larger_goal() {
        let source = r#"burhan 1
def double (n : Nat) : Nat := n + n
def quad (n : Nat) : Nat := double(double(n))

theorem double_two : double(2) = 4 := by auto
theorem double_succ (n : Nat) : double(S(n)) = S(S(double(n))) := by auto
theorem quad_eq (n : Nat) : quad(n) = n + n + n + n := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        assert_eq!(checked.definitions, vec!["double".to_string(), "quad".to_string()]);
        let solved: Vec<&str> = checked
            .outcomes
            .iter()
            .filter(|outcome| outcome.solved())
            .map(|outcome| outcome.name.as_str())
            .collect();
        assert_eq!(solved, vec!["double_two", "double_succ", "quad_eq"]);
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert_eq!(proof.theorem.concl(), &outcome.statement);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    /// A name that is not a definition is not notation: the expansion refuses it
    /// with the reason, instead of leaving a name in a theorem the kernel would
    /// then have to read.
    #[test]
    fn an_application_of_a_name_that_is_not_a_definition_is_refused() {
        let source = r#"burhan 1
theorem bad (n : Nat) : triple(n) = n := by auto"#;
        let error = check_module(source, Limits::default()).expect_err("`triple` is not a definition");

        assert!(error.message.contains("`triple` is not a definition"), "{}", error.message);
    }

    /// A definition is only visible after it is written, which is what makes the
    /// table a file order and not a set.
    #[test]
    fn a_definition_written_later_does_not_reach_back() {
        let source = r#"burhan 1
theorem early (n : Nat) : double(n) = n + n := by auto
def double (n : Nat) : Nat := n + n"#;
        let error = check_module(source, Limits::default()).expect_err("the name is not defined yet");

        assert!(error.message.contains("`double` is not a definition"), "{}", error.message);
    }

    /// An inequality is written with its witness and proved through the kernel's
    /// `le_intro`, which is the only rule that makes a `Le`.
    #[test]
    fn an_inequality_is_proved_through_the_rule_that_makes_one() {
        let source = r#"burhan 1
theorem le_refl_goal (x : Nat) : x <= x (witness 0) := by auto
theorem zero_le_goal (y : Nat) : 0 <= y (witness y) := by auto
theorem lit_le_goal : 7 <= 9 (witness 2) := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        assert_eq!(checked.outcomes.len(), 3);
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert_eq!(proof.theorem.concl(), &outcome.statement);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    /// A `Le` proof goes through the recorder like every other step, so its
    /// artifact replays: the rule the kernel ran is the rule the file names.
    #[test]
    fn an_inequality_proof_replays_from_its_artifact() {
        let source = r#"burhan 1
theorem le_refl_goal (x : Nat) : x <= x (witness 0) := by auto
theorem zero_le_goal (y : Nat) : 0 <= y (witness y) := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            let text = proof.artifact().expect(&outcome.name);
            let report = roundtrip(&proof.theorem, &text);
            assert_eq!(report.remaining_hypotheses.len(), 0, "{}", outcome.name);
        }
    }

    /// An implication is a goal like any other: the antecedent is assumed and the
    /// consequent proved under it, and the kernel's `imp_intro` discharges it. A
    /// hypothesis the proof did not use is refused there, not dropped.
    #[test]
    fn an_implication_is_proved_under_its_antecedent() {
        let source = r#"burhan 1
theorem swap (a b : Nat) : a = b -> b = a := by auto
theorem add_one (a b : Nat) : a = b -> a + 1 = b + 1 := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert_eq!(proof.theorem.concl(), &outcome.statement);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    /// A definition whose body is a proposition: the name is notation for a
    /// statement, and the kernel checks the statement it was written out to.
    #[test]
    fn a_proposition_definition_is_notation_for_a_statement() {
        let source = r#"burhan 1
def nonempty (n : Nat) : Prop := 0 + n = n

theorem nonempty_zero : nonempty(0) := by auto
theorem nonempty_three : nonempty(3) := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");

        assert_eq!(checked.definitions, vec!["nonempty".to_string()]);
        let outcome = &checked.outcomes[0];
        let proof = outcome.proof.as_ref().expect("the statement is proved");
        assert_eq!(
            proof.theorem.concl(),
            &Prop::Eq(Term::lit(0) + Term::lit(0), Term::lit(0)),
            "the kernel sees the body, not the name"
        );
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    /// A name that stands for a proposition is not a term: using one in an
    /// arithmetic position is refused by the table, and the kernel never sees it.
    #[test]
    fn a_proposition_definition_in_a_term_position_is_refused() {
        let source = r#"burhan 1
def nonempty (n : Nat) : Prop := 0 + n = n

theorem bad (n : Nat) : n + nonempty(n) = n := by auto"#;
        let error = check_module(source, Limits::default()).expect_err("a proposition is not a term");

        assert!(error.message.contains("not a definition"), "{}", error.message);
    }

    /// A `match` in a source file is a `data::Fn`, and the environment that holds
    /// it is what makes it a function: the definition computes, which is the one
    /// thing a table of notation cannot do.
    #[test]
    fn a_match_definition_is_a_function_in_the_environment() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List

def length (xs : List) : Nat := match xs with
  | nil => 0
  | cons(a, rest) => S(length(rest))"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");
        assert_eq!(checked.definitions, vec!["length".to_string()]);
        assert_eq!(checked.inductives, vec!["List".to_string()]);

        let module = source::parse(source).expect("the source parses");
        let mut env = elaborate::environment(&module).expect("the types declare");
        let definition = &module.declarations[1];
        elaborate::definition_in(definition, &mut env, &crate::defs::Defs::default())
            .expect("the definition elaborates");

        let function = env.function("length").expect("`length` is a function");
        assert_eq!(function.arity(), 1);
        assert_eq!(function.ind, "List");
        assert_eq!(function.cases.len(), 2);

        // It computes: `length(cons(7, nil))` is `1`, by delta and iota.
        let cons = Term::sym("cons".to_string(), vec![Term::lit(7), Term::sym("nil".to_string(), vec![])]);
        let call = Term::sym("length".to_string(), vec![cons]);
        assert_eq!(
            env.normalize(&call).expect("it normalizes"),
            Term::lit(1),
            "a defined function and its value are the same term"
        );
    }

    /// A theorem about a defined function is proved by computation: the two sides
    /// of the equation have the same normal form in the environment, and the
    /// kernel's `convert` is the rule that says so. Without this step a definition
    /// is a table nothing can be proved about.
    #[test]
    fn a_goal_about_a_defined_function_is_closed_by_conversion() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List

def length (xs : List) : Nat := match xs with
  | nil => 0
  | cons(a, rest) => S(length(rest))

theorem two : length(cons(7, cons(8, nil))) = 2 := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file checks");
        let outcome = &checked.outcomes[0];
        let proof = outcome.proof.as_ref().expect("the statement is proved");
        assert_eq!(proof.steps, 1, "one step: the conversion");
        assert_eq!(proof.theorem.concl(), &outcome.statement);
        assert!(proof.theorem.hyps().is_empty());
    }

    /// The same step, on a false goal: `convert` compares normal forms and refuses
    /// when they differ, so nothing is accepted because it was normalised.
    #[test]
    fn a_false_goal_is_not_accepted_by_conversion() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List

def length (xs : List) : Nat := match xs with
  | nil => 0
  | cons(a, rest) => S(length(rest))

theorem wrong : length(nil) = 1 := by auto
theorem wrong_too : length(cons(1, nil)) = 2 := by auto"#;
        let checked = check_module(source, Limits::default()).expect("the file parses and checks");
        for outcome in &checked.outcomes {
            assert!(!outcome.solved(), "{} was accepted and it is false", outcome.name);
        }
    }

    /// The refusal comes from the environment, not from a check written beside it:
    /// a recursive call that does not descend into the constructor's recursive
    /// argument is not a function the kernel has.
    #[test]
    fn a_call_that_does_not_descend_is_refused() {
        let head = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
"#;
        // The argument is the head, which the constructor binds and which is not
        // the recursive one.
        let direct = format!(
            "{head}def length (xs : List) : Nat := match xs with\n  | nil => 0\n  | cons(h, t) => 1 + length(h)"
        );
        // The argument is computed from a recursive one: `f(n-1)`, the shape the
        // language has no arithmetic for on a value it is eliminating.
        let computed = format!(
            "{head}def pred (n : Nat) : Nat := n\ndef length (xs : List) : Nat := match xs with\n  | nil => 0\n  | cons(h, t) => 1 + length(pred(t))"
        );
        for text in [direct, computed] {
            let error = check_module(&text, Limits::default()).expect_err("it is refused");
            assert!(
                error.message.contains("does not descend"),
                "{}",
                error.message
            );
        }
    }

    /// A `match` on a value whose declared type is not the type the cases belong
    /// to is refused: the kernel is not handed a function over a value it cannot
    /// eliminate.
    #[test]
    fn a_match_on_the_wrong_type_is_refused() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
def length (n : Nat) : Nat := match n with
  | nil => 0
  | cons(h, t) => 1"#;
        let error = check_module(source, Limits::default()).expect_err("it is refused");
        assert!(
            error.message.contains("declared `Nat`") && error.message.contains("wrong type"),
            "{}",
            error.message
        );
    }

    /// An arm that is missing, or that names a constructor the type does not
    /// have, is refused where the cases are matched against the declaration.
    #[test]
    fn cases_that_do_not_fit_the_type_are_refused() {
        let missing = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
def length (xs : List) : Nat := match xs with
  | nil => 0"#;
        let error = check_module(missing, Limits::default()).expect_err("it is refused");
        assert!(error.message.contains("1 case(s) for 2 constructor(s)"), "{}", error.message);

        let foreign = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
def length (xs : List) : Nat := match xs with
  | nil => 0
  | zero => 1"#;
        let error = check_module(foreign, Limits::default()).expect_err("it is refused");
        assert!(
            error.message.contains("not the constructors of any type"),
            "{}",
            error.message
        );
    }

    /// Two functions calling each other is not a definition this language has: a
    /// name is defined once, and the second one is not in the environment when the
    /// first is read.
    #[test]
    fn mutual_recursion_is_refused() {
        let source = r#"burhan 1
inductive List (A : Type) : Type where
  | nil : List
  | cons : A -> List -> List
def even (xs : List) : Nat := match xs with
  | nil => 0
  | cons(h, t) => odd(t)"#;
        let error = check_module(source, Limits::default()).expect_err("it is refused");
        assert!(
            error.message.contains("may not name a definition"),
            "{}",
            error.message
        );
    }

    /// The file the language actually proves: `proofs/double.burhan`, read and
    /// checked on every run. It is the tree's answer to "0 lines of burhan
    /// generate a theorem", and the counts are pinned so a file that stops being
    /// read, or a theorem that stops closing, says so here.
    #[test]
    fn the_definition_file_in_the_tree_is_proved() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/proofs/double.burhan");
        let text = std::fs::read_to_string(path).expect("the proof file is in the tree");
        let checked = check_module(&text, Limits::default()).expect("the file checks");

        assert_eq!(
            checked.definitions,
            vec!["double".to_string(), "quad".to_string(), "positive".to_string()]
        );
        assert_eq!(checked.outcomes.len(), 5, "five theorems are written in the file");
        for outcome in &checked.outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            assert_eq!(proof.theorem.concl(), &outcome.statement);
            assert!(proof.theorem.hyps().is_empty(), "{}", outcome.name);
        }
    }

    fn roundtrip(theorem: &Thm, text: &str) -> crate::artifact::Report {
        let report = crate::artifact::check(text).unwrap_or_else(|e| panic!("{:?}", &e[..e.len().min(4)]));
        assert_eq!(report.conclusion, *theorem.concl());
        assert_eq!(crate::artifact::show_prop(&report.conclusion).as_bytes(),
                   crate::artifact::show_prop(theorem.concl()).as_bytes());
        assert_eq!(report.remaining_hypotheses, theorem.hyps());
        // Two different counts, and the artifact answers both. The text holds one
        // record per distinct step, so `report.steps` is `theorem.steps()`; the
        // replay applies a premise once per use, so `report.kernel_steps` is the
        // whole tree, `theorem.occurrences()`. They coincide only while nothing
        // is shared, which is why this compared the wrong one until a shared law
        // made the two numbers differ.
        assert_eq!(report.steps, theorem.steps());
        assert_eq!(report.kernel_steps, theorem.occurrences());
        report
    }

    #[test]
    fn rewrite_library_artifacts_replay() {
        let mut replayed = 0;
        for rule in library() {
            let args = rule.vars.iter().map(|var| Term::var(var)).collect::<Vec<_>>();
            let t = (rule.build)(&args).expect(rule.name);
            let text = recorder::emit(&t).expect(rule.name);
            let report = roundtrip(&t, &text);
            assert!(report.remaining_hypotheses.is_empty(), "{}", rule.name);
            println!("{} records={} kernel_steps={}", rule.name, report.steps, report.kernel_steps);
            replayed += 1;
        }
        assert_eq!(replayed, RULE_DEFS.len());
    }

    #[test]
    fn replay_distinguishes_declared_from_remaining_hypotheses() {
        let t = crate::peano::add_zero().unwrap();
        let report = roundtrip(&t, &recorder::emit(&t).unwrap());
        assert_eq!((report.assumptions, report.remaining_hypotheses.len()), (1, 0));
        let t = recorder::assume(Prop::Eq(Term::var("a"), Term::var("b"))).unwrap();
        let report = roundtrip(&t, &recorder::emit(&t).unwrap());
        assert_eq!((report.assumptions, report.remaining_hypotheses.len()), (1, 1));
    }

    #[test]
    fn prover_corpus_artifacts_replay() {
        let outcomes = check_source(CORPUS, Limits::default()).unwrap();
        assert_eq!(outcomes.len(), SOLVED);
        let mut most_trans = ("", 0, 0, 0);
        let mut deepest = ("", 0, 0, 0);
        for outcome in &outcomes {
            let proof = outcome.proof.as_ref().expect(&outcome.name);
            let text = proof.artifact().expect(&outcome.name);
            let report = roundtrip(&proof.theorem, &text);
            let mut depths = std::collections::HashMap::new();
            let mut trans = 0;
            let mut longest = 0;
            for line in text.lines().filter(|line| line.starts_with("step\t")) {
                let fields: Vec<_> = line.split('\t').collect();
                let depth = if fields[2] == "trans" {
                    trans += 1;
                    1 + fields[4].split(',').map(|id| depths[id]).max().unwrap()
                } else {
                    0
                };
                longest = longest.max(depth);
                depths.insert(fields[1], depth);
            }
            assert_eq!(depths.len(), report.steps);
            if trans > most_trans.1 {
                most_trans = (&outcome.name, trans, report.steps, report.kernel_steps);
            }
            if longest > deepest.1 {
                deepest = (&outcome.name, longest, report.steps, report.kernel_steps);
            }
        }
        assert!(deepest.1 > 1, "the corpus must test composed trans steps");
        println!("most trans records: {most_trans:?}; deepest consecutive trans chain: {deepest:?}");
    }

    #[test]
    fn a_scripted_theorem_is_the_theorem_the_script_proves() {
        let text = "burhan 1\n\ntheorem zero_right (a : Nat) : a + 0 = a := by auto\n";
        let theorem = scripted(text, "zero_right").expect("the script proves it");
        assert!(theorem.hyps().is_empty(), "a scripted theorem carries no hypotheses");
        assert!(matches!(theorem.concl(), Prop::All(..)), "the binders are closed over it");
        let absent = scripted(text, "no_such_theorem");
        assert!(absent.is_err(), "a name the script does not declare is refused");
        let broken = scripted("burhan 1\n\ntheorem bad (a : Nat) : a + 0 = 1 := by auto\n", "bad");
        assert!(broken.is_err(), "a theorem the script does not prove is refused");
    }

    #[test]
    fn the_chain_lengths_are_pinned() {
        // Two numbers that say what the prover costs, one per shape of work:
        //
        // - `a + b + c = c + b + a` is no rewrite at all: both sides are put in
        //   normal form and the two normal forms are the same term, so the search
        //   never runs.
        // - `a * 2 = a + a` is six, because a numeral is not a successor until
        //   `numeral_steps` reads it, and each read is a rewrite of its own.
        //
        // A change that moves either number is a change to the search, and this is
        // where it shows up.
        let outcomes = check_source(CORPUS, Limits::default()).expect("the corpus parses");
        let steps = |name: &str| {
            outcomes
                .iter()
                .find(|outcome| outcome.name == name)
                .and_then(|outcome| outcome.proof.as_ref())
                .map(|proof| proof.steps)
                .unwrap_or(0)
        };
        assert_eq!(
            steps("three_terms"),
            0,
            "the normal forms are equal, so the search is never entered"
        );
        assert_eq!(steps("times_two"), 6, "a numeral read as a successor, twice");
    }


    #[test]
    fn a_domain_the_pi_layer_does_not_have_is_refused_with_its_reason() {
        // The boundary is a fact and not an impression: `Nat` bridges because the
        // layer has it, `C3` is refused because the layer has no type former for a
        // declared inductive, and `Z` is refused because it is a quotient on pairs
        // and a quantifier over a quotient is a stage the layer does not have.
        let nat = Prop::AllOf(
            "Nat".to_string(),
            vec!["n".to_string()],
            Box::new(Prop::Eq(Term::var("n"), Term::var("n"))),
        );
        let empty = crate::data::Env::new();
        assert_eq!(
            to_pi_type(&nat, &empty).expect("`Nat` bridges"),
            pi::Term::pi(
                "n",
                pi::Term::nat(),
                pi::Term::prop(Prop::Eq(Term::var("n"), Term::var("n"))),
            )
        );

        let c3 = Prop::AllOf(
            "C3".to_string(),
            vec!["x".to_string()],
            Box::new(Prop::Eq(Term::var("x"), Term::var("x"))),
        );
        let refusal = to_pi_type(&c3, &empty).expect_err("`C3` has no Pi type without an env");
        assert!(refusal.contains("not a type in the Pi layer"), "{refusal}");
        assert!(refusal.contains("declared in the environment"), "{refusal}");

        // With the environment that declares it, the same domain bridges: the layer
        // names the declared type and `infer` reads it as `Type 0`.
        let declared_env = crate::c3::c3_environment().expect("the cube group declares C3");
        let bridged = to_pi_type(&c3, &declared_env).expect("`C3` bridges once it is declared");
        assert_eq!(
            bridged,
            pi::Term::pi(
                "x",
                pi::Term::declared("C3"),
                pi::Term::prop(Prop::Eq(Term::var("x"), Term::var("x"))),
            )
        );
        assert_eq!(
            pi::infer(&pi::Ctx::new(), &bridged).expect("the statement is a type"),
            pi::Term::sort(pi::Sort::Prop),
            "a Pi from a declared type to a proposition is itself a proposition"
        );

        // An arrow over types the layer has is a Pi, so `C3 -> C3` binds too.
        let arrow = Prop::AllOf(
            "C3 -> C3".to_string(),
            vec!["f".to_string()],
            Box::new(Prop::Eq(Term::var("f"), Term::var("f"))),
        );
        let bridged = to_pi_type(&arrow, &declared_env).expect("the arrow bridges");
        assert_eq!(
            bridged,
            pi::Term::pi(
                "f",
                pi::Term::pi("_", pi::Term::declared("C3"), pi::Term::declared("C3")),
                pi::Term::prop(Prop::Eq(Term::var("f"), Term::var("f"))),
            )
        );

        let z = Prop::AllOf(
            "Z".to_string(),
            vec!["a".to_string(), "b".to_string()],
            Box::new(Prop::Eq(Term::var("a"), Term::var("a"))),
        );
        let refusal = to_pi_type(&z, &empty).expect_err("`Z` is a quotient, not a Pi type");
        assert!(refusal.contains("not a type in the Pi layer"), "{refusal}");
        assert!(refusal.contains("quotient on pairs"), "{refusal}");
        assert!(refusal.contains("not approved"), "{refusal}");
    }

    #[test]
    fn a_statement_elaborates_to_a_pi_type() {
        // The elaboration the prover was missing: the goal is not only a kernel
        // `Prop`, it is a type of the Pi layer, one Pi per binder.
        let text = "burhan 1\n\ntheorem add_comm_goal (a b : Nat) : a + b = b + a := by auto\n";
        let module = crate::source::parse(text).expect("the file parses");
        let declaration = &module.declarations[0];
        let ty = pi_statement(declaration).expect("the statement elaborates");
        let expected = pi::Term::pi(
            "a",
            pi::Term::nat(),
            pi::Term::pi(
                "b",
                pi::Term::nat(),
                pi::Term::prop(Prop::Eq(
                    Term::var("a") + Term::var("b"),
                    Term::var("b") + Term::var("a"),
                )),
            ),
        );
        assert!(pi::def_eq(&ty, &expected).expect("both are terms"));
        let inferred = pi::infer(&pi::Ctx::new(), &ty).expect("the type of a type");
        // A Pi whose codomain is a proposition is itself a proposition: the
        // statement lives in `Prop`, which is what makes it a thing to prove.
        assert!(
            pi::def_eq(&inferred, &pi::Term::sort(pi::Sort::Prop)).expect("both are terms"),
            "the statement is a proposition: {}",
            pi::show(&inferred)
        );
    }

    #[test]
    fn a_proof_checks_against_the_pi_type_the_layer_can_read() {
        // `pi::Term::all` reads one leading universal as one Pi, so the proof of a
        // two-binder goal inhabits `Pi (a : Nat). Prop(All b. ...)` and not the
        // nested Pi above. That is the atom's shape, not a gap in the prover: the
        // prover's answer is checked here, against the type the layer states.
        let text = "burhan 1\n\ntheorem add_comm_goal (a b : Nat) : a + b = b + a := by auto\n";
        let outcomes = check_source(text, Limits::default()).expect("the file parses");
        let proof = outcomes[0].proof.as_ref().expect("it is proved");
        let term = as_pi(proof).expect("a closed universal is a Pi term");
        let ty = pi::infer(&pi::Ctx::new(), &term).expect("the Pi layer types the proof");
        pi::check(&pi::Ctx::new(), &term, &ty).expect("the proof inhabits its own type");
        match ty.node() {
            pi::Node::Pi(name, _, body) => {
                assert_eq!(name, "a");
                assert!(matches!(body.node(), pi::Node::Prop(_)), "one Pi, then the kernel prop");
            }
            other => panic!("expected a Pi, got {other:?}"),
        }
    }

    #[test]
    fn a_false_identity_is_refuted_and_not_searched() {
        // Two different polynomial normal forms are a refutation inside the
        // fragment, so `a + b = a` never reaches the search: measured, the goal
        // went from 1.7 s of budget to 1 ms of arithmetic.
        let false_goal = Prop::All(
            "a".to_string(),
            Box::new(Prop::All(
                "b".to_string(),
                Box::new(Prop::Eq(Term::var("a") + Term::var("b"), Term::var("a"))),
            )),
        );
        let mut body = &false_goal;
        while let Prop::All(_, inner) = body {
            body = inner;
        }
        assert!(refuted(body), "the two normal forms differ");
        assert!(prove_goal(&false_goal, Limits::default())
            .expect("the prover answers")
            .is_none());
    }

    #[test]
    fn a_true_identity_is_not_refuted() {
        // The same decision must not touch a goal it cannot decide: `a + b = b + a`
        // has one normal form, and `2 * a = a + a` is outside the fragment because
        // a coefficient is not a monomial - so it is left to the search.
        let commute = Prop::Eq(Term::var("a") + Term::var("b"), Term::var("b") + Term::var("a"));
        assert!(!refuted(&commute), "the normal forms are the same");
        let coefficients = Prop::Eq(
            Term::Lit(2) * Term::var("a"),
            Term::var("a") + Term::var("a"),
        );
        assert!(!refuted(&coefficients), "a numeral is outside the fragment");
    }

    #[test]
    fn induction_closes_a_goal_through_the_kernel_rule() {
        // `forall a. a + 0 = a` is in the library, so the search alone closes it.
        // This asks the induction path directly, which is the one that will carry
        // the goals the search cannot reach: a base at zero, a step at the
        // successor, and `recorder::induction` between them.
        let statement = Prop::All(
            "a".to_string(),
            Box::new(Prop::Eq(Term::var("a") + Term::Lit(0), Term::var("a"))),
        );
        let proof = prove_by_induction(&statement, Limits::default())
            .expect("the induction path answers")
            .expect("it closes the goal");
        assert_eq!(proof.theorem.concl(), &statement);
        assert_eq!(proof.theorem.hyps().len(), 0, "nothing is assumed at the end");
    }

    #[test]
    fn induction_refuses_a_goal_that_is_not_a_law() {
        let statement = Prop::All(
            "a".to_string(),
            Box::new(Prop::Eq(Term::var("a") + Term::var("b"), Term::var("a"))),
        );
        let limits = Limits { depth: 2, budget: 200 };
        assert!(prove_by_induction(&statement, limits)
            .expect("the induction path answers")
            .is_none());
    }

    #[test]
    fn a_goal_that_is_not_a_law_is_not_proved() {
        // `a + b = a` is false for every `b` that is not zero, so the only honest
        // answer is unsolved. The search is bounded, so this is an answer rather than
        // a search that never returns.
        let text = "burhan 1\n\ntheorem not_a_law (a b : Nat) : a + b = a := by auto\n";
        let limits = Limits { depth: 3, budget: 500 };
        let outcomes = check_source(text, limits).expect("the file parses");
        assert_eq!(outcomes.len(), 1);
        assert!(!outcomes[0].solved(), "a false goal was reported as proved");
    }

    #[test]
    fn a_goal_outside_the_fragment_is_not_proved() {
        // A conjunction is a proposition the prover has no rule for: it rewrites
        // equations and it assumes antecedents, and it has no way to build an
        // `And`. It is refused, not guessed. (An implication is inside the
        // fragment now - `identity_arrow` below - because the antecedent is
        // assumed and discharged; this test used to pin the arrow as refused,
        // and that pin moved when the arrow moved.)
        let text = "burhan 1\n\ntheorem both (a : Nat) : a + 0 = a /\\ a = a := by auto\n";
        let outcomes = check_source(text, Limits::default()).expect("the file parses");
        assert!(!outcomes[0].solved(), "a conjunction was reported as proved");

        let arrow = "burhan 1\n\ntheorem identity_arrow (a : Nat) : a + 0 = a -> a + 0 = a := by auto\n";
        let outcomes = check_source(arrow, Limits::default()).expect("the file parses");
        assert!(outcomes[0].solved(), "an implication is inside the fragment");
    }

    #[test]
    fn a_proposition_variable_is_refused_by_name() {
        // The kernel has no propositional atoms: its propositions are equations, the
        // connectives, and the quantified forms. So `(p : Prop) : p /\ q -> q /\ p`
        // cannot even be stated, and the error says which name it could not lower
        // rather than failing somewhere later.
        let text = "burhan 1\n\ntheorem swap (p q : Prop) : p /\\ q -> q /\\ p := by auto\n";
        let error = check_source(text, Limits::default()).expect_err("it is not statable");
        assert!(
            error.message.contains('p'),
            "the diagnostic names the term it could not lower: {}",
            error.message
        );
    }

    #[test]
    fn the_library_is_fourteen_laws_and_their_patterns_are_read_off_the_theorems() {
        // The patterns are not written in this file: each one is the conclusion of the
        // theorem its builder returns at fresh variables, so a pattern cannot say
        // something the kernel does not prove.
        let library = library();
        assert_eq!(library.len(), 14, "the rules the prover rewrites with");
        for rule in library {
            assert!(
                !rule.vars.is_empty(),
                "rule `{}` matches nothing without a variable",
                rule.name
            );
            assert_ne!(rule.lhs, rule.rhs, "rule `{}` rewrites nothing", rule.name);
        }
    }

    #[test]
    fn one_solved_goal_is_measured() {
        // The crate's one measurement line, read off a proof the prover found: the
        // hypotheses it carries, the nodes of the statement, and the kernel rule
        // applications that built it. `cargo xtask test-measurements` holds these
        // three numbers to `gates/test-measurements.tsv`.
        let outcomes = check_source(CORPUS, Limits::default()).expect("the corpus parses");
        let three_terms = outcomes
            .iter()
            .find(|outcome| outcome.name == "three_terms")
            .expect("three_terms is in the corpus");
        let proof = three_terms.proof.as_ref().expect("three_terms is solved");
        println!("{}", proof.theorem.measure_line());
        assert_eq!(proof.theorem.hyps().len(), 0);
    }
}
