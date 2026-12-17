//! Tactics: sugar over the rules, and nothing else.
//!
//! A tactic here expands to calls the kernel already checks, so nothing it builds
//! is a theorem a rule would refuse. None of them adds a rule, none widens
//! `TRUSTED`, and none of them searches: each one is a fixed sequence written
//! once instead of at every site.
//!
//! Measured on the tree before they existed: 87 proof functions carry 861 rule
//! calls in 1858 lines, and the binder plumbing alone was 23 chains of
//! `all_elim` (35 lines) and 25 chains of `all_intro` (34 lines) - the same two
//! shapes, written out by hand 48 times.
//!
//! # Goals
//!
//! The macros below fold a chain that a proof already builds; they do not change
//! what the proof is written against. A [`Goal`] is what the proof is written
//! against: the hypotheses in scope and the proposition still to be proved. A
//! [`Tactic`] reads a goal and answers with subgoals and the rule calls that put
//! their proofs back together, so a proof is a script over goals rather than a
//! row of calls to the kernel's rules.
//!
//! Two things keep that from being a second kernel:
//!
//! - **Every tactic ends in a rule.** A tactic answers with subgoals and a
//!   builder that composes their theorems with rules the kernel already has. It
//!   cannot hand back a theorem it made itself, and it never needs to.
//! - **The driver checks every theorem against the goal it closes.** [`run`]
//!   refuses a leaf whose conclusion is not the goal's target and a leaf that
//!   uses a hypothesis that is not in scope, and it makes the same check on what
//!   a builder returns. A tactic that is wrong is an error, not a theorem.
//!
//! So the goal stack adds no rule: `TRUSTED` is the same list, the kernel is the
//! same kernel, and the derivation a script produces is the derivation the
//! hand-written chain produces - the same rule calls in the same order. That is
//! measured, not asserted: `tests::the_twelve_binder_chain_is_the_same_derivation`
//! and `tests::the_three_deep_elim_chains_are_the_same_derivation` compare the
//! artifact text of the two spellings, and equal text means equal records.
//!
//! The one tactic here is [`Intros`]: the binder chain, one `all_intro` per
//! binder, leaving the body as the subgoal. The measured shape it replaces is the
//! twelve-call chain at the end of a statement quantified over twelve names, and
//! `run(&Intros, goal, leaf)` is that chain in one line.

/// Instantiate a quantified theorem at a list of terms: `all_elim`, repeated.
///
/// ```ignore
/// let t = at!(pow_add_all()?, a, p, x, q, y)?;   // five lines before
/// ```
#[macro_export]
macro_rules! at {
    ($t:expr, $($term:expr),+ $(,)?) => {{
        let mut __thm = $t;
        $(
            __thm = $crate::recorder::all_elim(&__thm, $term)?;
        )+
        ::core::result::Result::<_, $crate::kernel::Error>::Ok(__thm)
    }};
}

/// Close a theorem over a list of variable names: `all_intro`, repeated.
///
/// ```ignore
/// let t = close!(t, "__px", "__pp", "__pa")?;   // three lines before
/// ```
#[macro_export]
macro_rules! close {
    ($t:expr, $($name:expr),+ $(,)?) => {{
        let __close_thm = $t;
        let __close_names: &[&str] = &[$($name),+];
        $crate::tactics::close_at(&__close_thm, __close_names)
    }};
}

/// Close a theorem over a list of variable names, outermost first.
///
/// One order for every list of binders in this crate: the order the statement reads,
/// the order [`wrap_at`] takes, the order the published name constants are written,
/// and the order a hand-written proof names its quantifiers. `fraction::close` used
/// to reverse its own list while `close!` applied its own in the order given, so the
/// same four names were written two ways and the second way was a trap. Both call
/// this now.
pub fn close_at(t: &Thm, names: &[&str]) -> Result<Thm, Error> {
    if names.is_empty() {
        return Err(Error::Shape("close_at: no binder names"));
    }
    let mut out = t.clone();
    for name in names.iter().rev() {
        out = crate::recorder::all_intro(name, &out)?;
    }
    Ok(out)
}

/// Assume a proposition, prove under it, and discharge it: `assume` then
/// `imp_intro`, in that order.
///
/// The hypothesis lives inside the closure and nowhere else: the binding is the
/// macro's, so it cannot escape, and `imp_intro` refuses a body that does not
/// carry it. That refusal is the point - a body that ignored its hypothesis
/// would be a proof of an implication from a premise nobody used.
///
/// ```ignore
/// let t = under!(premise, |h| { let eq = sym(&h)?; ... })?;
/// ```
#[macro_export]
macro_rules! under {
    ($hyp:expr, |$h:ident| $body:block) => {{
        let __under_hyp: $crate::kernel::Prop = $hyp;
        let $h = $crate::recorder::assume(__under_hyp.clone())?;
        let __under_body = $body;
        $crate::recorder::imp_intro(&__under_hyp, &__under_body?)
    }};
}

/// Assume a proposition and hand the proof to whatever consumes it: the body is the
/// finisher, and it decides what the hypothesis is for.
///
/// [`under`] is the same shape with `imp_intro` welded on the end, which is right when
/// the goal is an implication and wrong everywhere else: `induction`'s step is proved
/// under the induction hypothesis and is not an implication, and a rule that takes a
/// hypothesis as an argument is not one either. `given!` assumes and stops there, so
/// the finisher can be `induction`, a chain, or any rule that wants the hypothesis.
///
/// ```ignore
/// let step = given!(p.clone(), |ih| {
///     chain(&[succ_add_ax(&m, &Term::lit(0))?, succ_congr(&ih)?])
/// })?;
/// ```
#[macro_export]
macro_rules! given {
    ($hyp:expr, |$h:ident| $body:block) => {{
        let __given_hyp: $crate::kernel::Prop = $hyp;
        let $h = $crate::recorder::assume(__given_hyp)?;
        $body
    }};
}

/// Open an existential at a fresh name: `exists_elim`, with the branch as a
/// closure over the assumption it is allowed to use.
///
/// The branch sees the body of the existential at `$fresh` as a theorem, which is
/// the assumption `exists_elim` discharges. The fresh name is the caller's: the
/// kernel refuses a branch whose conclusion mentions it, and this macro cannot
/// choose one for the caller without guessing what the goal is about.
///
/// ```ignore
/// let closed = open!(ex, "__w", |opened| { ...; exists_intro(&body, "k", &w, &eq)? })?;
/// ```
#[macro_export]
macro_rules! open {
    ($exists:expr, $fresh:expr, |$h:ident| $body:block) => {{
        let __open_exists = $exists;
        let __open_fresh: &str = $fresh;
        let $h = $crate::tactics::assume_at_fresh(&__open_exists, __open_fresh)?;
        let __open_branch = $body;
        $crate::recorder::exists_elim(&__open_exists, __open_fresh, &__open_branch?)
    }};
}

/// The body of an existential at a fresh name, assumed: what a branch needs
/// before `exists_elim` will take it.
pub fn assume_at_fresh(exists: &Thm, fresh: &str) -> Result<Thm, Error> {
    let Prop::Exists(name, body) = exists.concl() else {
        return Err(Error::Shape("open: the theorem is not an existential"));
    };
    let assumed = crate::kernel::subst_var(body, name, &crate::kernel::Term::var(fresh))?;
    crate::recorder::assume(assumed)
}

/// Open an existential chain at its own binder names and close it again around
/// whatever the continuation returns.
///
/// **Wrap the result of this, not the body inside it.** Measured on the
/// division test: wrapping the continuation's body with [`wrap`] puts the
/// `exists_intro` records under the `exists_elim` ones, and the artifact then
/// differs from the hand-written proof by 184 bytes while `steps()` and
/// `occurrences()` stay equal. Wrapping what `peel` returns - `wrap!(peel!(..)?, t)`
/// - is the shape a hand-written proof has, and the shape that makes the two
/// artifacts identical. The counters cannot see this; the artifact text can.
pub fn peel<F>(ex: &Thm, k: F) -> Result<Thm, Error>
where
    F: FnOnce(&[Thm]) -> Result<Thm, Error>,
{
    let mut names: Vec<String> = Vec::new();
    let mut bodies: Vec<Prop> = Vec::new();
    let mut cur = ex.concl().clone();
    while let Prop::Exists(name, body) = cur {
        names.push(name);
        bodies.push((*body).clone());
        cur = (*body).clone();
    }
    if names.is_empty() {
        return Err(Error::Shape("peel: the theorem is not an existential"));
    }
    let mut hyps: Vec<Thm> = Vec::with_capacity(names.len());
    for i in 0..names.len() {
        let assumed = crate::kernel::subst_var(&bodies[i], &names[i], &Term::var(&names[i]))?;
        hyps.push(crate::recorder::assume(assumed)?);
    }
    let mut out = k(&hyps)?;
    for i in (0..names.len() - 1).rev() {
        out = crate::recorder::exists_elim(&hyps[i], &names[i + 1], &out)?;
    }
    crate::recorder::exists_elim(ex, &names[0], &out)
}

/// Close an existential chain at self-witnesses, taking the chain from a theorem
/// that already has it.
pub fn wrap(body: &Thm, template: &Thm) -> Result<Thm, Error> {
    let mut names: Vec<String> = Vec::new();
    let mut cur = template.concl().clone();
    while let Prop::Exists(name, inner) = cur {
        names.push(name);
        cur = (*inner).clone();
    }
    if names.is_empty() {
        return Err(Error::Shape("wrap: the template is not an existential"));
    }
    let mut out = body.clone();
    for name in names.iter().rev() {
        let p = out.concl().clone();
        out = crate::recorder::exists_intro(&p, name, &Term::var(name), &out)?;
    }
    Ok(out)
}

/// Close an existential chain at a published list of binder names, outermost first.
///
/// [`wrap`] takes the chain from a theorem it is handed, so the caller has to keep
/// that theorem alive and clone it. A callee that publishes its names - the four in
/// [`crate::eisenstein::DIFFERENCE_DIVISION_NAMES`], for instance - lets the caller
/// close the chain from the same list the callee opened it with, and then there is
/// no template to hold and no second copy of the names to get wrong.
pub fn wrap_at(body: &Thm, names: &[&str]) -> Result<Thm, Error> {
    if names.is_empty() {
        return Err(Error::Shape("wrap_at: no binder names"));
    }
    let mut out = body.clone();
    for name in names.iter().rev() {
        let p = out.concl().clone();
        out = crate::recorder::exists_intro(&p, name, &Term::var(name), &out)?;
    }
    Ok(out)
}

/// Open an existential chain: `peel!(ex, |hyps| { .. })`.
#[macro_export]
macro_rules! peel {
    ($ex:expr, |$h:ident| $body:block) => {{
        let __peel_ex = $ex;
        let __peel_k = |$h: &[$crate::kernel::Thm]| -> ::core::result::Result<
            $crate::kernel::Thm,
            $crate::kernel::Error,
        > { $body };
        $crate::tactics::peel(&__peel_ex, __peel_k)
    }};
}

/// Close an existential chain at the binder names of `template`.
#[macro_export]
macro_rules! wrap {
    ($body:expr, $template:expr) => {{
        let __wrap_body = $body;
        let __wrap_template = $template;
        $crate::tactics::wrap(&__wrap_body, &__wrap_template)
    }};
}

/// Close one existential at a witness: `exists_elim`'s dual, and the one shape
/// [`wrap_at`] cannot do, because a witness is a term and `wrap_at` closes at the
/// binder's own name.
///
/// ```ignore
/// let at = exists_at!(body, "k", k.clone(), refl(&two_k)?)?;
/// ```
#[macro_export]
macro_rules! exists_at {
    ($body:expr, $name:expr, $witness:expr, $proof:expr) => {{
        let __exists_body: $crate::kernel::Prop = $body;
        let __exists_name: &str = $name;
        let __exists_witness: $crate::kernel::Term = $witness;
        let __exists_proof = $proof;
        $crate::recorder::exists_intro(&__exists_body, __exists_name, &__exists_witness, &__exists_proof)
    }};
}

/// Close an existential chain at a published list of binder names.
#[macro_export]
macro_rules! wrap_at {
    ($body:expr, $names:expr) => {{
        let __wrap_at_body = $body;
        $crate::tactics::wrap_at(&__wrap_at_body, &$names)
    }};
}

/// Print one coverage probe: the hand-written theorem beside the script that was
/// written with the macros, as statement, counters, state and artifact.
///
/// This is a measurement, not a guard: it prints what the two spellings came to and
/// refuses only a script that proves a different statement. Whether the artifacts
/// are the same text is the number the caller is reading, and a probe that differs
/// is a finding, not a broken test.
#[cfg(test)]
pub fn report_probe(label: &str, hand: &Thm, script: &Thm) {
    assert_eq!(
        hand.concl(),
        script.concl(),
        "{label}: the script proves a different statement"
    );
    let a = crate::recorder::emit(hand).expect("the hand-written derivation emits");
    let b = crate::recorder::emit(script).expect("the script emits");
    let fnv = |bytes: &[u8]| -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        for byte in bytes {
            h ^= *byte as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    };
    println!(
        "PROBE {label}: state {}/{} steps {}/{} occ {}/{} bytes {}/{} fnv {:016x}/{:016x} same={}",
        hand.derivation_state(),
        script.derivation_state(),
        hand.steps(),
        script.steps(),
        hand.occurrences(),
        script.occurrences(),
        a.len(),
        b.len(),
        fnv(a.as_bytes()),
        fnv(b.as_bytes()),
        a == b
    );
}

/// Which child of a node a rewrite descends into.
///
/// `Succ` has one child, so `L` is the only side that names anything there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    L,
    R,
}

/// `term[l] = term[r]` from `l = r`, by congruence at `path`.
///
/// The composition is the one a proof writes by hand: `add_congr(&refl(other),
/// &inner)` on the right, `add_congr(&inner, &refl(other))` on the left, and
/// `mul_congr` for a product. Nothing else is called, so the derivation is the
/// same tree the hand-written spelling builds.
pub fn rewrite_at(term: &Term, path: &[Side], eq: &Thm) -> Result<Thm, Error> {
    rewrite_in(term, path, eq, false)
}

/// The same with the equation read the other way round: `sym` at the leaf, where
/// a proof writes it.
pub fn rewrite_back_at(term: &Term, path: &[Side], eq: &Thm) -> Result<Thm, Error> {
    rewrite_in(term, path, eq, true)
}

fn rewrite_in(term: &Term, path: &[Side], eq: &Thm, back: bool) -> Result<Thm, Error> {
    let Prop::Eq(l, r) = eq.concl() else {
        return Err(Error::Shape("rewrite: the theorem is not an equation"));
    };
    if path.is_empty() {
        let from = if back { r } else { l };
        if term != from {
            return Err(Error::Mismatch(
                "rewrite: the term at the path is not the side of the equation",
            ));
        }
        return if back { crate::recorder::sym(eq) } else { Ok(eq.clone()) };
    }
    match (term, path[0]) {
        (Term::add(left, right), Side::L) => {
            let inner = rewrite_in(left, &path[1..], eq, back)?;
            let other = crate::recorder::refl(right)?;
            crate::recorder::add_congr(&inner, &other)
        }
        (Term::add(left, right), Side::R) => {
            let other = crate::recorder::refl(left)?;
            let inner = rewrite_in(right, &path[1..], eq, back)?;
            crate::recorder::add_congr(&other, &inner)
        }
        (Term::mul(left, right), Side::L) => {
            let inner = rewrite_in(left, &path[1..], eq, back)?;
            let other = crate::recorder::refl(right)?;
            crate::recorder::mul_congr(&inner, &other)
        }
        (Term::mul(left, right), Side::R) => {
            let other = crate::recorder::refl(left)?;
            let inner = rewrite_in(right, &path[1..], eq, back)?;
            crate::recorder::mul_congr(&other, &inner)
        }
        (Term::Succ(inner_term), Side::L) => {
            let t = rewrite_in(inner_term, &path[1..], eq, back)?;
            crate::recorder::succ_congr(&t)
        }
        _ => Err(Error::Shape(
            "rewrite: the path does not name a node of the term",
        )),
    }
}

/// Rewrite inside a term: `rewrite!(term, [R, R], eq)` is `rewrite_at`.
#[macro_export]
macro_rules! rewrite {
    ($term:expr, [$($side:ident),*], $eq:expr) => {{
        let __rw_term: $crate::kernel::Term = $term;
        let __rw_path: &[$crate::tactics::Side] = &[$($crate::tactics::Side::$side),*];
        let __rw_eq = $eq;
        $crate::tactics::rewrite_at(&__rw_term, __rw_path, &__rw_eq)
    }};
}

/// The same, with the equation read the other way: `sym` at the leaf.
#[macro_export]
macro_rules! rewrite_back {
    ($term:expr, [$($side:ident),*], $eq:expr) => {{
        let __rw_term: $crate::kernel::Term = $term;
        let __rw_path: &[$crate::tactics::Side] = &[$($crate::tactics::Side::$side),*];
        let __rw_eq = $eq;
        $crate::tactics::rewrite_back_at(&__rw_term, __rw_path, &__rw_eq)
    }};
}

use crate::kernel::{Error, Term, Prop, Thm};
use crate::term_ops::{add_parts, mul_parts, apply_parts};

// --- The goal stack --------------------------------------------------------

/// One thing in scope: a name the goal is quantified over, or a proposition
/// assumed.
///
/// The two are different questions for the kernel. `all_intro` refuses a name
/// that is free in a hypothesis, and `imp_intro` discharges a proposition, so a
/// goal that kept both in one list could not tell which check to make.
#[derive(Clone, Debug)]
pub enum Hyp {
    /// A binder name, the thing `all_intro` closes over.
    Var(String),
    /// A proposition in scope, with the theorem that put it there.
    ///
    /// The theorem is not decoration. A hypothesis that came from `assume` has a
    /// recorded derivation, one that arrived any other way may not, and the layer
    /// has to be able to say which it is holding. Keeping only the proposition
    /// hides that, and a hidden state is one somebody counts as an assumption when
    /// it is a claim.
    Assumed { prop: Box<Prop>, by: Thm },
}

/// Two hypotheses are the same when they say the same thing.
///
/// The theorem is how a hypothesis got into scope, not part of what it states, so
/// equality reads the proposition and the binder name and nothing else. Comparing
/// the theorems would compare derivations, and two scopes holding the same premise
/// reached two ways are the same scope.
impl PartialEq for Hyp {
    fn eq(&self, other: &Hyp) -> bool {
        match (self, other) {
            (Hyp::Var(a), Hyp::Var(b)) => a == b,
            (
                Hyp::Assumed { prop: a, .. },
                Hyp::Assumed { prop: b, .. },
            ) => a == b,
            _ => false,
        }
    }
}

impl Eq for Hyp {}

impl Hyp {
    /// Where this hypothesis came from: `binder` for a name, and the state of the
    /// theorem that put the proposition in scope otherwise.
    pub fn state(&self) -> &'static str {
        match self {
            Hyp::Var(_) => "binder",
            Hyp::Assumed { by, .. } => by.derivation_state(),
        }
    }

    /// The proposition this hypothesis states, if it states one.
    pub fn prop(&self) -> Option<&Prop> {
        match self {
            Hyp::Assumed { prop, .. } => Some(prop),
            // A binder states no proposition, and the arm says so where the law can
            // read it: an arm that answers `None` for a shape it did not name is the
            // one the `catchall` law is about.
            _ => {
                sigha_base::law!(catchall);
                None
            }
        }
    }

    /// The name a report prints for this hypothesis.
    pub fn label(&self) -> String {
        match self {
            Hyp::Var(name) => name.clone(),
            Hyp::Assumed { prop, .. } => crate::artifact::show_prop(prop),
        }
    }
}

/// What is left to prove: the hypotheses in scope and the target.
#[derive(Clone, Debug)]
pub struct Goal {
    hyps: Vec<Hyp>,
    target: Prop,
    /// The position in the target a step is allowed to work at.
    ///
    /// Empty means the whole target, which is what every tactic that closes or
    /// takes the target apart wants. A non-empty path is a goal posed *at* a
    /// position, and only a tactic that rewrites there will touch it: the layer does
    /// not search positions, it is told one. The path is a field and not a hidden
    /// detail so that an answer can print it.
    at: Vec<Side>,
}

impl Goal {
    /// A goal with nothing in scope, at the whole target.
    pub fn new(target: Prop) -> Goal {
        Goal {
            hyps: Vec::new(),
            target,
            at: Vec::new(),
        }
    }

    /// The same goal posed at a position in its target.
    pub fn at(target: Prop, at: Vec<Side>) -> Goal {
        Goal {
            hyps: Vec::new(),
            target,
            at,
        }
    }

    /// The position this goal is posed at: empty for the whole target.
    pub fn position(&self) -> &[Side] {
        &self.at
    }

    /// The same goal with a hypothesis in scope.
    ///
    /// A caller posing a goal in a context it already holds a theorem for needs
    /// this; the tactics build their own through `under`, and the difference is
    /// only who owns the assumption.
    pub fn assuming(&self, prop: Prop, by: Thm) -> Goal {
        let mut hyps = self.hyps.clone();
        hyps.push(Hyp::Assumed {
            prop: Box::new(prop),
            by,
        });
        Goal {
            hyps,
            target: self.target.clone(),
            at: self.at.clone(),
        }
    }

    /// The proposition still to be proved.
    pub fn target(&self) -> &Prop {
        &self.target
    }

    /// Everything in scope, in the order it was introduced.
    pub fn hyps(&self) -> &[Hyp] {
        &self.hyps
    }

    /// The binder names in scope, in the order they were introduced.
    pub fn vars(&self) -> Vec<&str> {
        self.hyps
            .iter()
            .filter_map(|h| match h {
                Hyp::Var(name) => Some(name.as_str()),
                Hyp::Assumed { .. } => None,
            })
            .collect()
    }

    /// The same scope and a new target, for a tactic that splits one goal into
    /// subgoals that are proved under the binders already in scope.
    fn with_target(&self, target: Prop) -> Goal {
        Goal {
            hyps: self.hyps.clone(),
            target,
            at: Vec::new(),
        }
    }

    /// The same goal with one more thing in scope and a new target.
    fn under(&self, hyp: Hyp, target: Prop) -> Goal {
        let mut hyps = self.hyps.clone();
        hyps.push(hyp);
        Goal {
            hyps,
            target,
            at: Vec::new(),
        }
    }
}

/// What a tactic did to a goal.
///
/// `Closed` carries its theorem by value, which is the large variant here and
/// the reason the lint fires: a tactic step is one outcome for one goal and is
/// used at once, so boxing it would make every caller unwrap a box to reach the
/// theorem it just asked for.
#[allow(clippy::large_enum_variant)]
pub enum Outcome {
    /// The goal is closed: this theorem proves it.
    Closed(Thm),
    /// The goal is replaced by these subgoals, and `build` puts their proofs
    /// back together into one for this goal.
    Split { goals: Vec<Goal>, build: Builder },
}

/// Composes the proofs of a tactic's subgoals into one for the goal it refined.
pub type Builder = Box<dyn FnOnce(Vec<Thm>) -> Result<Thm, Error>>;

/// A step from a goal to subgoals.
pub trait Tactic: Sync {
    /// The name a failure or a measurement prints.
    fn name(&self) -> &'static str;

    /// `Ok(None)` when this tactic has nothing to say about this goal, which is
    /// how a script falls through to the next tactic and, at the end, to the
    /// leaf.
    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error>;
}

/// The binder tactic: one `all_intro`, read off the goal.
///
/// A goal whose target is `forall x. p` becomes the goal `p` with `x` in scope,
/// and the builder closes the subgoal with `all_intro(x, ..)`. On any other
/// target it does not apply.
/// The reflexivity tactic: a goal of the shape `a = a` closes on the spot.
///
/// It is the smallest step that finishes something, which is why it is here: the
/// layer in `attempt` needs a goal the tree can actually close, and `intros` alone
/// only ever produces subgoals. `refl` goes through the recorder, so the theorem it
/// hands back has a derivation the checker can replay.
pub struct Refl;

impl Tactic for Refl {
    fn name(&self) -> &'static str {
        "refl"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        // A goal posed at a position is not the whole target, and closing it with
        // reflexivity would prove the wrong thing: `a = a` at the left of `a = b`
        // says something about the left side, not about the equation.
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Eq(a, b) = goal.target() else {
            return Ok(None);
        };
        if a != b {
            return Ok(None);
        }
        Ok(Some(Outcome::Closed(crate::recorder::refl(a)?)))
    }
}

/// The conjunction split: a goal `p and q` becomes the two goals `p` and `q`.
///
/// The first goal-shaped tactic that leaves more than one subgoal behind, and the
/// reason the layer's `Split` arm exists at all: a proof of a conjunction is two
/// proofs, and a tactic that closed it by guessing one of them would be a tactic
/// that states more than it proves. The subgoals keep the parent's scope, so a
/// binder introduced above the conjunction is still in scope below it.
pub struct Split;

impl Tactic for Split {
    fn name(&self) -> &'static str {
        "split"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        let Prop::And(left, right) = goal.target() else {
            return Ok(None);
        };
        let (left, right) = ((**left).clone(), (**right).clone());
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(left), goal.with_target(right)],
            build: Box::new(|subs| match subs.as_slice() {
                [a, b] => crate::recorder::and_intro(a, b),
                _ => Err(Error::Shape("split: a conjunction takes two subgoals")),
            }),
        }))
    }
}

/// The implication introduction: a goal `p -> q` becomes `q` with `p` assumed.
///
/// The assumption is a theorem, not a proposition: `assume` builds it and the
/// hypothesis carries it, so the layer can tell a premise it was handed from a
/// claim somebody made. `imp_intro` refuses a body that does not carry it, which is
/// why `exact` exists next to this one: without something that uses the assumption,
/// the only implication this list could prove would be one with an unused premise.
pub struct Imp;

impl Tactic for Imp {
    fn name(&self) -> &'static str {
        "imp"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        let Prop::Imp(premise, body) = goal.target() else {
            return Ok(None);
        };
        let premise = (**premise).clone();
        let body = (**body).clone();
        let by = crate::recorder::assume(premise.clone())?;
        let next = goal.under(
            Hyp::Assumed {
                prop: Box::new(premise.clone()),
                by,
            },
            body,
        );
        Ok(Some(Outcome::Split {
            goals: vec![next],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::imp_intro(&premise, only),
                _ => Err(Error::Shape("imp: one premise takes one subgoal")),
            }),
        }))
    }
}

/// The hypothesis itself: a goal whose target is a proposition already in scope
/// closes with the theorem that put it there.
///
/// This is the smallest consumer of an assumption, and it is what makes `imp` able
/// to prove an implication whose premise is used rather than carried.
pub struct Exact;

impl Tactic for Exact {
    fn name(&self) -> &'static str {
        "exact"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        // The same rule as `refl`: a hypothesis proves the whole target or nothing.
        // A goal posed at a position is asking about one side of it, and handing back
        // the hypothesis would answer the wrong question.
        if !goal.position().is_empty() {
            return Ok(None);
        }
        for hyp in goal.hyps() {
            if let Hyp::Assumed { prop, by } = hyp {
                if prop.as_ref() == goal.target() {
                    return Ok(Some(Outcome::Closed(by.clone())));
                }
            }
        }
        Ok(None)
    }
}

/// The hypothesis itself, matched up to conversion.
///
/// `Exact` compares by equality; this one asks the environment whether the two
/// propositions are the same after normalisation, which is the only way a hypothesis
/// stated one way can close a goal stated another. It carries the environment because
/// conversion is a fact about a module's definitions and nothing else in the goal
/// knows them.
///
/// The cost is the reason it is a separate entry: normalising can do work the equality
/// check does not, so the layer measures what it buys and what it costs rather than
/// assuming the stronger matcher is the better one.
pub struct ExactIn<'e> {
    /// The environment the propositions are normalised in.
    pub env: &'e crate::data::Env,
}

impl Tactic for ExactIn<'_> {
    fn name(&self) -> &'static str {
        "exact_in"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        for hyp in goal.hyps() {
            if let Hyp::Assumed { prop, by } = hyp {
                if prop.as_ref() == goal.target()
                    || crate::kernel::prop_convert(self.env, prop, goal.target())?
                {
                    return Ok(Some(Outcome::Closed(by.clone())));
                }
            }
        }
        Ok(None)
    }
}

/// The commutativity of a sum, as a step: `x + y = y + x` closes on the spot.
///
/// The first entry that proves an equation whose two sides are different terms, and
/// it is the smallest such step: the two sides are the same two atoms in the other
/// order. Anything more - a sum of three atoms in a different order, a product
/// distributed over a sum - is normalisation, and normalisation is a proof-producing
/// sort rather than one lemma.
pub struct AddComm;

impl Tactic for AddComm {
    fn name(&self) -> &'static str {
        "add_comm"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Eq(left, right) = goal.target() else {
            return Ok(None);
        };
        let (Term::add(x, y), Term::add(p, q)) = (left, right) else {
            return Ok(None);
        };
        if x == q && y == p {
            return Ok(Some(Outcome::Closed(crate::peano::add_comm_at(x, y)?)));
        }
        Ok(None)
    }
}

/// The existential, closed with a witness the goal already carries.
///
/// `exists_intro` takes the witness as an argument, so a tactic that closes an
/// existential has to produce the term, not just the proof. This one produces it from
/// what is already in front of it: a binder in scope, or one of the literals a witness
/// usually is. If a hypothesis states the body at that term, the goal closes with
/// `exists_intro` over that hypothesis. If the body at the term is `t = t`, it closes by
/// reflexivity, which is what `exists x. x = t` and `exists x. t = x` are.
///
/// It answers `None` for every existential it cannot witness that way, and that is most
/// of them: the twenty-one in the library ask for a witness that has to be built, not
/// found. `divmod_total` wants the quotient and remainder of `a` by `S(m)`, and no
/// hypothesis states them. Inventing a term is not a step this layer can take, and a
/// tactic that guessed one would be proving something else.
pub struct ExistsWitness;

impl Tactic for ExistsWitness {
    fn name(&self) -> &'static str {
        "exists"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Exists(name, body) = goal.target() else {
            return Ok(None);
        };
        for witness in witnesses(goal) {
            let Ok(at_witness) = crate::kernel::subst_var(body, name, &witness) else {
                continue;
            };
            for hyp in goal.hyps() {
                if let Hyp::Assumed { prop, by } = hyp {
                    if prop.as_ref() == &at_witness {
                        return Ok(Some(Outcome::Closed(crate::recorder::exists_intro(
                            body, name, &witness, by,
                        )?)));
                    }
                }
            }
            if let Prop::Eq(a, b) = &at_witness {
                if a == b {
                    let proof = crate::recorder::refl(a)?;
                    return Ok(Some(Outcome::Closed(crate::recorder::exists_intro(
                        body,
                        name,
                        &witness,
                        &proof,
                    )?)));
                }
            }
        }
        Ok(None)
    }
}

/// The terms a witness is taken from: the binders in scope, and the two literals a
/// witness usually is. Nothing is built here, which is the whole limit of the tactic.
fn witnesses(goal: &Goal) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::new();
    for hyp in goal.hyps() {
        if let Hyp::Var(name) = hyp {
            out.push(Term::var(name.as_str()));
        }
    }
    out.push(Term::lit(0));
    out.push(Term::lit(1));
    out
}

/// The existential, with the witness left as a place for a later step to fill.
///
/// `exists_intro` needs the witness as a term. When the goal does not carry one, this
/// entry states the goal at a fresh name instead: `exists x. p` becomes `p[x := hole0]`,
/// and the builder closes the existential with `hole0` as the witness once that subgoal
/// has a proof. Nothing is guessed and nothing is closed here, so a goal this entry
/// touches is reported as a smaller goal rather than as a closed theorem.
///
/// The name says what it is on purpose. If the subgoal is never proved, no theorem is
/// built at all, because the builder only runs on a proof of the subgoal: a proof with
/// an unfilled hole cannot reach a `Thm`. If the subgoal is proved, the witness in the
/// derivation is that name, and whoever reads the derivation sees which term the layer
/// chose on the way.
pub struct ExistsHole;

impl Tactic for ExistsHole {
    fn name(&self) -> &'static str {
        "exists_hole"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Exists(name, body) = goal.target() else {
            return Ok(None);
        };
        let Some(hole) = fresh_hole(goal) else {
            return Ok(None);
        };
        let witness = Term::var(&hole);
        let Ok(sub) = crate::kernel::subst_var(body, name, &witness) else {
            return Ok(None);
        };
        let body = (**body).clone();
        let name = name.clone();
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(sub)],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::exists_intro(
                    &body,
                    &name,
                    &Term::var(&hole),
                    only,
                ),
                _ => Err(Error::Shape("exists_hole: one witness takes one subgoal")),
            }),
        }))
    }
}

/// A name no term in the goal carries, so the hole cannot capture one.
fn fresh_hole(goal: &Goal) -> Option<String> {
    for n in 0..64 {
        let candidate = format!("hole{n}");
        let in_target = crate::kernel::mentions(goal.target(), &candidate);
        let in_hyps = goal.hyps().iter().any(|h| match h {
            Hyp::Var(name) => name == &candidate,
            Hyp::Assumed { prop, .. } => crate::kernel::mentions(prop, &candidate),
        });
        if !in_target && !in_hyps {
            return Some(candidate);
        }
    }
    None
}

/// `false`, from a hypothesis that cannot hold.
///
/// The goal `false` is closed by refuting a hypothesis in scope: an equation between two
/// different numerals by `lit_ne`, or a successor equated with zero by `succ_ne_zero`, and
/// both are looked for inside a conjunction as well, because the library states several of
/// these as `and (zeq ...) (zeq ...)`.
///
/// It is deliberately narrow. Ten of the fourteen `false` goals in the library have a
/// symbolic hypothesis - `a + S(k) = a`, `S(x) + j = x` - and refuting those needs the
/// arithmetic the layer does not have, not a longer search. A `false` entry that guessed at
/// those would be proving something it had not checked.
pub struct FalseFrom;

impl Tactic for FalseFrom {
    fn name(&self) -> &'static str {
        "false_from"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        if !matches!(goal.target(), Prop::False) {
            return Ok(None);
        }
        for hyp in goal.hyps() {
            if let Hyp::Assumed { prop, by } = hyp {
                if let Some(proof) = refutes(prop, by) {
                    return Ok(Some(Outcome::Closed(proof)));
                }
            }
        }
        Ok(None)
    }
}

/// `false` when both sides of this equation compute to different numerals.
fn refute_by_computing(prop: &Prop, by: &Thm) -> Option<Thm> {
    let Prop::Eq(l, r) = prop else {
        return None;
    };
    let (m, pl) = crate::sum::eval_numeral(l).ok()?;
    let (n, pr) = crate::sum::eval_numeral(r).ok()?;
    if m == n {
        return None;
    }
    // `l = Lit m` and `r = Lit n` give `Lit m = Lit n`, and `lit_ne` refutes that.
    let left = crate::recorder::trans(&crate::recorder::sym(&pl).ok()?, by).ok()?;
    let both = crate::recorder::trans(&left, &pr).ok()?;
    crate::recorder::lit_ne(&both).ok()
}

/// A proof of `false` from this hypothesis, when the shape is one this entry knows.
fn refutes(prop: &Prop, by: &Thm) -> Option<Thm> {
    match prop {
        Prop::Eq(Term::Lit(m), Term::Lit(n)) if m != n => crate::recorder::lit_ne(by).ok(),
        Prop::Eq(Term::Succ(_), Term::Lit(0)) => crate::recorder::succ_ne_zero(by).ok(),
        // An equation whose sides are numerals once they are computed: `1 + 0 = 0 + 2` is
        // `1 = 2`, and `lit_ne` refutes that.
        Prop::Eq(_, _) => refute_by_computing(prop, by),
        // The integer equality is an equation behind it, so the same computation applies
        // after `z_elim`.
        Prop::ZEq(_, _, _, _) => {
            let eq = crate::recorder::z_elim(by).ok()?;
            refute_by_computing(eq.concl(), &eq)
        }
        Prop::And(a, b) => {
            if let Ok(left) = crate::recorder::and_elim_left(by) {
                if let Some(proof) = refutes(a, &left) {
                    return Some(proof);
                }
            }
            if let Ok(right) = crate::recorder::and_elim_right(by) {
                if let Some(proof) = refutes(b, &right) {
                    return Some(proof);
                }
            }
            None
        }
        _ => None,
    }
}

/// Induction on the first binder: `forall n. p` becomes `p` at zero and `p` at the
/// successor, with `p` itself assumed in the step.
///
/// The rule is `recorder::induction(var, p, base, step)`, and it requires the step to
/// assume `p`: a step that does not need its hypothesis is refused, because the kernel
/// discharges `p` from the conclusion and a step without it would be proving something
/// else. The way through, which `prove::prove_by_induction` uses and this entry copies, is
/// to pair the hypothesis with the goal by `and_intro` and take the goal back out with
/// `and_elim_right`: the hypothesis is still there when the rule looks.
///
/// **It is not in `goal_tactics()`.** It works and it cannot be listed yet: a tactic that
/// splits a goal into two doubles the search tree at every binder, and the engine has no
/// budget. Measured on 15 December 2026, same harness: without this entry the library
/// measurement takes 13.6 seconds and proves 46; with it first in the list the measurement
/// does not finish in 110 seconds, twice. The entry ships unwired, with the number that
/// says why, so the budget is the thing that is missing and not the induction.
pub struct Induct;

impl Tactic for Induct {
    fn name(&self) -> &'static str {
        "induct"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::All(var, body) = goal.target() else {
            return Ok(None);
        };
        if !crate::kernel::mentions(body, var) {
            return Ok(None);
        }
        let var = var.clone();
        let body = (**body).clone();
        let at_zero = crate::kernel::subst_var(&body, &var, &Term::lit(0))?;
        let at_succ =
            crate::kernel::subst_var(&body, &var, &Term::Succ(Box::new(Term::var(&var))))?;
        let hyp = crate::recorder::assume(body.clone())?;
        Ok(Some(Outcome::Split {
            goals: vec![
                goal.with_target(at_zero),
                goal.with_target(at_succ).assuming(body.clone(), hyp.clone()),
            ],
            build: Box::new(move |subs| match subs.as_slice() {
                [base, step] => {
                    // The step has to assume `p` for the rule to take it, so the proof of the
                    // goal is paired with the hypothesis and the goal is taken back out. The
                    // hypothesis survives the pair and the projection.
                    let paired = crate::recorder::and_intro(&hyp, step)?;
                    let step = crate::recorder::and_elim_right(&paired)?;
                    crate::recorder::induction(&var, &body, base, &step)
                }
                _ => Err(Error::Shape("induct: one binder takes two subgoals")),
            }),
        }))
    }
}

/// The left disjunct: a goal `p or q` becomes the goal `p`.
///
/// The other side is carried in the answer, because `or_intro_left` needs it to state the
/// disjunction it concludes. Two entries rather than one, `or_left` and `or_right`, is how
/// the list chooses a side: `attempt` tries them in order and moves to the next entry when
/// a subgoal stops, so a disjunction whose right side is the provable one closes on the
/// second entry and nothing has to guess.
pub struct OrLeft;

impl Tactic for OrLeft {
    fn name(&self) -> &'static str {
        "or_left"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Or(p, q) = goal.target() else {
            return Ok(None);
        };
        let (p, q) = ((**p).clone(), (**q).clone());
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(p)],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::or_intro_left(only, &q),
                _ => Err(Error::Shape("or_left: one side takes one subgoal")),
            }),
        }))
    }
}

/// The right disjunct: a goal `p or q` becomes the goal `q`.
///
/// The second half of the choice `or_left` starts, and the entry that closes a disjunction
/// whose left side is false.
pub struct OrRight;

impl Tactic for OrRight {
    fn name(&self) -> &'static str {
        "or_right"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Or(p, q) = goal.target() else {
            return Ok(None);
        };
        let (p, q) = ((**p).clone(), (**q).clone());
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(q)],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::or_intro_right(&p, only),
                _ => Err(Error::Shape("or_right: one side takes one subgoal")),
            }),
        }))
    }
}

/// The order relation: a goal `Le(a, b, k)` becomes the equation behind it.
///
/// `Le(a, b, k)` is `a + k = b` with the witness written down, so the goal is not closed
/// here, it is stated in the shape the closers work on: the subgoal is that equation, and
/// whatever closes it closes the order goal with `le_intro`. This is the same move `zeq`
/// makes for the integer equality, and it is here because thirty-seven of the stops in
/// the box "no entry for the shape" are `Le` goals whose sides are sums the normaliser
/// can already order.
pub struct Le;

impl Tactic for Le {
    fn name(&self) -> &'static str {
        "le"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Le(a, b, k) = goal.target() else {
            return Ok(None);
        };
        let (a, b, k) = (a.clone(), b.clone(), k.clone());
        let eq = Prop::Eq(a.clone() + k.clone(), b.clone());
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(eq)],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::le_intro(&a, &b, &k, only),
                _ => Err(Error::Shape("le: one witness takes one subgoal")),
            }),
        }))
    }
}

/// The normaliser: `a = b` where both sides are sums of the same atoms closes with
/// the sort's proof.
///
/// `crate::sum::canonical` gives each side a canonical form and the derivation that
/// gets there, so the goal is closed by the composition of the two, not by comparing
/// the terms and asserting they are equal.
///
/// It answers `None` for every goal it cannot normalise: a side that is not a sum, two
/// different sets of atoms, a goal posed at a position, and any goal whose sort does
/// not compose. That last one is the whole reason this is a separate entry rather than
/// a first attempt: the first version of this tactic returned the sort's error, and
/// `attempt` stops on an error, so the library measurement died on
/// `affine/affine_compose_is_associative` with `Mismatch("trans: the middle terms
/// differ")` instead of moving on to the next goal. A tactic that cannot answer says
/// so by answering nothing.
///
/// Where to look when a goal that should normalise stops here: not at this entry. On 15
/// December 2026 that `Mismatch("trans: the middle terms differ")` was read as this
/// tactic's fault for an hour, and it came from the sort. `sum::bubble` proved one swap
/// and called it `k`, so `a + (b + 0)` was reported as `0 + (a + b)`, the two halves did
/// not compose, and this entry answered `None`. Fixing the sort closed twelve theorems
/// without a new entry. The test that tells the two cases apart: the error names `trans`
/// and the goal names its atoms, so equal atoms on both sides with a stop means the sort.
pub struct SumNorm;

impl Tactic for SumNorm {
    fn name(&self) -> &'static str {
        "sum_norm"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Eq(left, right) = goal.target() else {
            return Ok(None);
        };
        // No `+` on either side used to be a reason to answer `None`, on the theory that
        // a sort has nothing to do with a product. The unit and zero collapse gave that
        // the lie: `x * 1 = x` is a product with no sum in it and the normaliser closes
        // it. `divmod/mul_one` stopped here with `last = none` for exactly that reason.
        if left == right {
            return Ok(None);
        }
        let (Ok((cl, pl)), Ok((cr, pr))) =
            (crate::sum::canonical(left), crate::sum::canonical(right))
        else {
            return Ok(None);
        };
        if cl != cr {
            return Ok(None);
        }
        let Ok(back) = crate::recorder::sym(&pr) else {
            return Ok(None);
        };
        let Ok(proof) = crate::recorder::trans(&pl, &back) else {
            return Ok(None);
        };
        Ok(Some(Outcome::Closed(proof)))
    }
}

/// The integer equality: a goal `ZEq(a, b, c, d)` becomes the equation behind it.
///
/// `z_intro` needs `a + d = c + b`, so the goal is not closed here, it is stated in
/// the shape the closers work on: the subgoal is that equation, and whatever closes it
/// (`refl`, `exact`, a rewrite) closes the integer goal with it. Without this entry the
/// twenty-two `zeq` goals in the library have no way into the list at all, which is
/// what the box measurement said.
pub struct Zeq;

impl Tactic for Zeq {
    fn name(&self) -> &'static str {
        "zeq"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::ZEq(a, b, c, d) = goal.target() else {
            return Ok(None);
        };
        let (a, b, c, d) = (a.clone(), b.clone(), c.clone(), d.clone());
        let equation = Prop::Eq(a.clone() + d.clone(), c.clone() + b.clone());
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(equation)],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::z_intro(&a, &b, &c, &d, only),
                _ => Err(Error::Shape("zeq: one equation takes one subgoal")),
            }),
        }))
    }
}

/// `eval`: a goal whose two sides are closed, computed to their value.
///
/// The step is the kernel's own numeral rule, `kernel::eval_lit`, applied to
/// every operation in the term until nothing but a literal is left. It searches
/// nothing, asks no side condition, and adds no rule: a term with a variable in
/// it is not closed, and the step does not apply rather than guessing.
pub struct Eval;

impl Tactic for Eval {
    fn name(&self) -> &'static str {
        "eval"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Eq(left, right) = goal.target() else {
            return Ok(None);
        };
        if !closed(left) || !closed(right) {
            return Ok(None);
        }
        Ok(Some(Outcome::Closed(eval_pair(left, right)?)))
    }
}

/// `l = r` for two closed expressions, stopping at the first node where the two
/// sides already agree.
///
/// This is what keeps the step from computing more than it has to: the two sides
/// of a numeral identity usually share a spine, and where they do the step keeps
/// the shared part and computes only the halves that differ. The full computation
/// is the case where the sides never meet, so this subsumes it rather than
/// replacing it. Nothing is searched: at each node the two terms are compared and
/// the recursion takes the one branch the comparison allows.
fn eval_pair(l: &Term, r: &Term) -> Result<Thm, Error> {
    if l == r {
        return crate::recorder::refl(l);
    }
    match (l, r) {
        (Term::add(a, b), Term::add(c, d)) if a == c => {
            let inner = eval_pair(b, d)?;
            crate::recorder::add_congr(&crate::recorder::refl(a)?, &inner)
        }
        (Term::mul(a, b), Term::mul(c, d)) if a == c => {
            let inner = eval_pair(b, d)?;
            crate::recorder::mul_congr(&crate::recorder::refl(a)?, &inner)
        }
        _ => {
            let (lv, lp) = eval_closed(l)?;
            let (rv, rp) = eval_closed(r)?;
            if lv != rv {
                return Err(Error::Shape(
                    "eval: the two sides compute to different numbers",
                ));
            }
            // One side already a numeral: the computed proof of the other side is
            // the proof of the goal, with no `trans` and no `sym` to carry it.
            if matches!(r, Term::Lit(_)) {
                return Ok(lp);
            }
            if matches!(l, Term::Lit(_)) {
                return crate::recorder::sym(&rp);
            }
            crate::peano::chain(&[lp, crate::recorder::sym(&rp)?])
        }
    }
}

/// Whether a term is a numeral expression: literals combined by `+` and `*`.
fn closed(e: &Term) -> bool {
    match e {
        Term::Lit(_) => true,
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); closed(a) && closed(b) },
        _ => false,
    }
}

/// `e = Lit(v)`, with the numeral steps that compute it.
pub fn eval_closed(e: &Term) -> Result<(u128, Thm), Error> {
    match e {
        Term::Lit(n) => Ok((*n, crate::recorder::refl(e)?)),
        _ if matches!(add_parts(e), Some((Term::Lit(_), Term::Lit(_)))) => { let (a, b) = add_parts(e).unwrap(); 
            let (Term::Lit(va), Term::Lit(vb)) = (&**a, &**b) else {
                return Err(Error::Shape("eval: a literal is not a literal"));
            };
            let step = crate::recorder::eval_lit(crate::numeral::Op::Add, *va, *vb)?;
            let value = va
                .checked_add(*vb)
                .ok_or(Error::Numeral("numeral exceeds u128, refused"))?;
            Ok((value, step))
        }
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (va, pa) = eval_closed(a)?;
            let (vb, pb) = eval_closed(b)?;
            let cong = crate::recorder::add_congr(&pa, &pb)?;
            let step = crate::recorder::eval_lit(crate::numeral::Op::Add, va, vb)?;
            let value = va
                .checked_add(vb)
                .ok_or(Error::Numeral("numeral exceeds u128, refused"))?;
            Ok((value, crate::peano::chain(&[cong, step])?))
        }
        _ if matches!(mul_parts(e), Some((Term::Lit(_), Term::Lit(_)))) => { let (a, b) = mul_parts(e).unwrap(); 
            let (Term::Lit(va), Term::Lit(vb)) = (&**a, &**b) else {
                return Err(Error::Shape("eval: a literal is not a literal"));
            };
            let step = crate::recorder::eval_lit(crate::numeral::Op::Mul, *va, *vb)?;
            let value = va
                .checked_mul(*vb)
                .ok_or(Error::Numeral("numeral exceeds u128, refused"))?;
            Ok((value, step))
        }
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            let (va, pa) = eval_closed(a)?;
            let (vb, pb) = eval_closed(b)?;
            let cong = crate::recorder::mul_congr(&pa, &pb)?;
            let step = crate::recorder::eval_lit(crate::numeral::Op::Mul, va, vb)?;
            let value = va
                .checked_mul(vb)
                .ok_or(Error::Numeral("numeral exceeds u128, refused"))?;
            Ok((value, crate::peano::chain(&[cong, step])?))
        }
        _ => Err(Error::Shape("eval: the expression is not a numeral expression")),
    }
}

/// Rewriting the goal at the position it is posed at, with an equation in scope.
///
/// The goal must say where: `at` is `[L]` or `[R]` and the target must be an
/// equation, because the rewrite `rewrite_at` builds is an equation between terms
/// and the step that carries it into the goal is `trans`. A goal `l = r` posed at
/// the left, with a hypothesis `l = l'`, becomes the goal `l' = r`, and the proof is
/// the hypothesis composed with the subgoal's proof.
///
/// This is the first tactic that reads `at`, and it is why `at` exists: the layer
/// does not search positions. A goal posed at the whole target leaves this tactic
/// with nothing to say, which is a fact about the goal and not a failure.
pub struct Rewrite;

impl Tactic for Rewrite {
    fn name(&self) -> &'static str {
        "rewrite"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        let Prop::Eq(left, right) = goal.target() else {
            return Ok(None);
        };
        let (from, to, side) = match goal.position() {
            [Side::L] => (left.clone(), right.clone(), true),
            [Side::R] => (right.clone(), left.clone(), false),
            _ => return Ok(None),
        };
        for hyp in goal.hyps() {
            let Hyp::Assumed { prop, by } = hyp else {
                continue;
            };
            let Prop::Eq(a, b) = prop.as_ref() else {
                continue;
            };
            let (old, new) = if side { (a, b) } else { (b, a) };
            if *old != from {
                continue;
            }
            let target = if side {
                Prop::Eq(new.clone(), to.clone())
            } else {
                Prop::Eq(to.clone(), new.clone())
            };
            let by = by.clone();
            return Ok(Some(Outcome::Split {
                goals: vec![goal.with_target(target)],
                build: Box::new(move |subs| match subs.as_slice() {
                    [only] => crate::recorder::trans(&by, only),
                    _ => Err(Error::Shape("rewrite: one position takes one subgoal")),
                }),
            }));
        }
        Ok(None)
    }
}

/// One subterm of the goal rewritten with an equation that is in scope.
///
/// [`Rewrite`] rewrites a whole side, and only when the equation's side is that
/// whole side: a goal posed at the whole target has no smaller position to offer
/// it. `rewrite_at` already builds the congruence a hand-written proof builds, so
/// this is the tactic that offers it - a path into the left side or the right, one
/// node, and the step composes that congruence with the subgoal's proof.
///
/// The path is what makes it exact. `kernel::subst_eq` rewrites every occurrence of
/// a term in a side, so reversing it after a positional step can land on a
/// different term than the goal; `rewrite_at` names one node, so the composition
/// `sym(cong) ; trans` lands on the goal by construction.
///
/// A target with more than one place the equation fits is refused rather than
/// resolved: which one a step took is a decision, and a tactic that picks for the
/// reader is a tactic whose proofs cannot be read back.
pub struct RewriteIn;

impl Tactic for RewriteIn {
    fn name(&self) -> &'static str {
        "rewrite_in"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Eq(left, right) = goal.target() else {
            return Ok(None);
        };
        // Forwards before backwards, the left side before the right, leftmost
        // path first. Two places in the same direction is an ambiguity and is
        // refused; one place in each direction is not, because they are different
        // steps and the first is the one taken.
        let mut forward: Vec<(Vec<Side>, bool, Thm)> = Vec::new();
        let mut backward: Vec<(Vec<Side>, bool, Thm)> = Vec::new();
        for hyp in goal.hyps() {
            let Hyp::Assumed { prop, by } = hyp else {
                continue;
            };
            // An integer equality in scope is an equation one level up: `z_elim`
            // reads `a - b = c - d` as `a + d = c + b`, and that is the form a
            // natural equation is rewritten with.
            let equations: Vec<Thm> = match prop.as_ref() {
                Prop::Eq(..) => vec![by.clone()],
                Prop::ZEq(..) => match crate::recorder::z_elim(by) {
                    Ok(equation) => vec![equation],
                    Err(_) => Vec::new(),
                },
                _ => Vec::new(),
            };
            for by in &equations {
            let Prop::Eq(a, b) = by.concl() else {
                continue;
            };
            let (a, b) = (a.clone(), b.clone());
            for on_left in [true, false] {
                let term = if on_left { left } else { right };
                let mut path = Vec::new();
                let mut found = Vec::new();
                paths_where(term, &a, &mut path, &mut found);
                for p in found {
                    forward.push((p, on_left, by.clone()));
                }
                let mut path = Vec::new();
                let mut found = Vec::new();
                paths_where(term, &b, &mut path, &mut found);
                for p in found {
                    backward.push((p, on_left, by.clone()));
                }
            }
            }
        }
        let (path, on_left, back, by) = match (forward.len(), backward.len()) {
            (1, _) => {
                let (p, l, t) = forward.remove(0);
                (p, l, false, t)
            }
            (0, 1) => {
                let (p, l, t) = backward.remove(0);
                (p, l, true, t)
            }
            _ => return Ok(None),
        };
        let (side, other) = if on_left {
            (left.clone(), right.clone())
        } else {
            (right.clone(), left.clone())
        };
        let congruence = if back {
            rewrite_back_at(&side, &path, &by)?
        } else {
            rewrite_at(&side, &path, &by)?
        };
        // The congruence concludes `original = rewritten`: `rewrite_at` builds the
        // same `add_congr`/`mul_congr` a hand-written proof builds, and that is the
        // direction it states.
        let Prop::Eq(original, new_side) = congruence.concl() else {
            return Err(Error::Shape("rewrite_in: the congruence is not an equation"));
        };
        if original != &side {
            return Err(Error::Mismatch(
                "rewrite_in: the congruence does not start from the side it rewrote",
            ));
        }
        let new_side = new_side.clone();
        let target = if on_left {
            Prop::Eq(new_side, other)
        } else {
            Prop::Eq(other, new_side)
        };
        let wanted = goal.target().clone();
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(target)],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => {
                    let step = crate::recorder::trans(&congruence, only)?;
                    if step.concl() != &wanted {
                        return Err(Error::Mismatch(
                            "rewrite_in: the step does not land on the goal it was taken from",
                        ));
                    }
                    Ok(step)
                }
                _ => Err(Error::Shape("rewrite_in: one position takes one subgoal")),
            }),
        }))
    }
}

/// Every path in `term` whose subterm is `subject`, leftmost first.
///
/// A node equal to the subject is recorded and not descended into: rewriting it is
/// the step, and the paths inside it are other steps.
fn paths_where(term: &Term, subject: &Term, path: &mut Vec<Side>, out: &mut Vec<Vec<Side>>) {
    if term == subject {
        out.push(path.clone());
        return;
    }
    match term {
        Term::Var(_) | Term::Lit(_) => {}
        Term::Succ(inner) => {
            path.push(Side::L);
            paths_where(inner, subject, path, out);
            path.pop();
        }
        _ if add_parts(term).or_else(|| mul_parts(term)).is_some() => { let (l, r) = add_parts(term).or_else(|| mul_parts(term)).unwrap(); path.push(Side::L);
            paths_where(l, subject, path, out);
            path.pop();
            path.push(Side::R);
            paths_where(r, subject, path, out);
            path.pop();
        }
        Term::App(_, args) => { 
            for arg in args {
                path.push(Side::L);
                paths_where(arg, subject, path, out);
                path.pop();
            }
        }
        _ if apply_parts(term).is_some() => { let (head, args) = apply_parts(term).unwrap(); 
            path.push(Side::L);
            paths_where(head, subject, path, out);
            path.pop();
            for arg in args {
                path.push(Side::L);
                paths_where(arg, subject, path, out);
                path.pop();
            }
        }
    }
}

/// The whole goal's left side rewritten by one law from the library.
///
/// This is the entry the list was missing. [`Rewrite`] rewrites with an equation
/// that is in scope and only at a position the goal names, and a goal posed at the
/// whole target has no position, so `Rewrite` has nothing to say about it;
/// `SumNorm` normalises both sides and compares, and its normal form keeps a bare
/// `0` as an atom, so `a + 0 = a` is not the same normal form as `a`. The search in
/// `prove` closes those goals because it matches subterms against the fourteen laws
/// in [`crate::prove::library`], and until now the list had no way to ask for one
/// of those laws by name.
///
/// One step, one law, at the left side of the target and nowhere else: `l = r`
/// becomes `l' = r` when a law rewrites `l` to `l'`, and the proof is that law
/// composed with the subgoal's proof. It does not search. The repeat policy that
/// turns this into `simp` is a later decision, and it is a decision about the
/// driver and not about this step.
pub struct RewriteLaw;

impl Tactic for RewriteLaw {
    fn name(&self) -> &'static str {
        "rewrite_law"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Eq(left, right) = goal.target() else {
            return Ok(None);
        };
        // Two passes: the laws that only make a term plainer first, then the ones
        // that rearrange it. `add_comm` matches `a + 0` as readily as `add_zero`
        // does, and it is the wrong first step - it reaches `0 + a`, whose only
        // match is `add_comm` back again. The order is the tree's own list of
        // reducing laws (`prove::reduces`), not a second copy of it.
        for reducing_only in [true, false] {
        for rule in crate::prove::library() {
            for reversed in [false, true] {
                if reducing_only && (reversed || !crate::prove::reduces(rule.name)) {
                    continue;
                }
                if !reducing_only && reversed {
                    continue;
                }
                let pattern = if reversed { &rule.rhs } else { &rule.lhs };
                let mut bound: Vec<Option<Term>> = vec![None; rule.vars.len()];
                if !crate::prove::match_pattern(pattern, left, &rule.vars, &mut bound) {
                    continue;
                }
                let Some(arguments) = bound.into_iter().collect::<Option<Vec<Term>>>() else {
                    continue;
                };
                let Ok(theorem) = rule.build_at(&arguments) else { continue };
                let Ok(theorem) = (if reversed { crate::recorder::sym(&theorem) } else { Ok(theorem) })
                else {
                    continue;
                };
                let Prop::Eq(_, to) = theorem.concl() else { continue };
                // A law that rewrites a term to itself is not a step: it would
                // hand back the goal it was given and the layer would keep
                // offering it.
                if to == left {
                    continue;
                }
                let next = goal.with_target(Prop::Eq(to.clone(), right.clone()));
                return Ok(Some(Outcome::Split {
                    goals: vec![next],
                    build: Box::new(move |subs| match subs.as_slice() {
                        [only] => crate::recorder::trans(&theorem, only),
                        _ => Err(Error::Shape("rewrite_law: one position takes one subgoal")),
                    }),
                }));
            }
        }
        }
        Ok(None)
    }
}

/// One law from the library, at the arguments the goal already fixes.
///
/// This is the theorem environment a script was missing: `Exact` reads the goal's
/// own hypotheses, so a script could only ever name something it had introduced
/// first. A law is not a hypothesis - it is a theorem the tree proves, quantified
/// over its variables - so naming one means matching the goal against the law's
/// left side, taking the arguments the match found, and building the law there.
///
/// It refuses rather than guesses: a law whose conclusion is not the goal at those
/// arguments is `Ok(None)`. Nothing is instantiated that the goal does not fix.
pub struct ExactLaw<'a> {
    /// The law's name, as `prove::library` lists it.
    pub name: &'a str,
}

impl Tactic for ExactLaw<'_> {
    fn name(&self) -> &'static str {
        "exact_law"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Some(rule) = crate::prove::library().iter().find(|rule| rule.name == self.name) else {
            return Ok(None);
        };
        let Prop::Eq(left, _) = goal.target() else { return Ok(None) };
        let mut bound: Vec<Option<Term>> = vec![None; rule.vars.len()];
        if !crate::prove::match_pattern(&rule.lhs, left, &rule.vars, &mut bound) {
            return Ok(None);
        }
        let Some(arguments) = bound.into_iter().collect::<Option<Vec<Term>>>() else {
            return Ok(None);
        };
        let Ok(theorem) = rule.build_at(&arguments) else { return Ok(None) };
        if theorem.concl() != goal.target() {
            return Ok(None);
        }
        Ok(Some(Outcome::Closed(theorem)))
    }
}

/// The tactics that take a goal, in the order the layer tries them.
///
/// This is the list `attempt` applies. It is short on purpose: the rest of what
/// `tactics.rs` offers takes a theorem or a term inside a script, and there is no
/// honest way to hand one of those a goal. `crate::attempt::entries` is the wider
/// list with the shape of each entry written down.
pub fn goal_tactics() -> &'static [&'static dyn Tactic] {
    static LIST: &[&dyn Tactic] =
        &[&Intros, &Exact, &Refl, &Split, &Imp, &Rewrite, &RewriteLaw, &Zeq, &Le, &OrLeft, &OrRight, &FalseFrom, &AddComm, &SumNorm, &ExistsWitness, &ExistsHole];
    LIST
}

pub struct Intros;

impl Tactic for Intros {
    fn name(&self) -> &'static str {
        "intros"
    }

    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        let Prop::All(name, body) = goal.target() else {
            return Ok(None);
        };
        let name = name.clone();
        let next = goal.under(Hyp::Var(name.clone()), (**body).clone());
        Ok(Some(Outcome::Split {
            goals: vec![next],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::all_intro(&name, only),
                _ => Err(Error::Shape("intros: one binder takes one subgoal")),
            }),
        }))
    }
}

/// Whether this theorem proves this goal, and only from what is in scope.
///
/// This is the whole check the engine adds. A leaf is a theorem the proof wrote
/// by hand, and a builder is a rule call over its subgoals; both are refused here
/// when they prove something else or lean on a hypothesis the goal does not
/// carry. Without it a tactic would be a way to state one thing and prove
/// another.
pub(crate) fn closes(goal: &Goal, thm: &Thm) -> Result<(), Error> {
    if thm.concl() != goal.target() {
        return Err(Error::Shape("goal: the theorem proves a different proposition"));
    }
    for hyp in thm.hyps() {
        let in_scope = goal
            .hyps()
            .iter()
            .any(|h| h.prop() == Some(hyp));
        if !in_scope {
            return Err(Error::Shape(
                "goal: the theorem uses a hypothesis that is not in scope",
            ));
        }
    }
    Ok(())
}

/// Run a tactic over a goal and every subgoal it leaves behind.
///
/// The tactic is applied to each goal in turn; a goal it does not apply to is
/// closed by `leaf`, which is where the proof writes its own term. Every theorem
/// that closes a goal is checked against that goal first, so the value returned
/// is a theorem for the goal that was asked, built only from rule calls.
pub fn run(
    tactic: &dyn Tactic,
    goal: Goal,
    leaf: &dyn Fn(&Goal) -> Result<Thm, Error>,
) -> Result<Thm, Error> {
    match tactic.apply(&goal)? {
        None => {
            let thm = leaf(&goal)?;
            closes(&goal, &thm)?;
            Ok(thm)
        }
        Some(Outcome::Closed(thm)) => {
            closes(&goal, &thm)?;
            Ok(thm)
        }
        Some(Outcome::Split { goals, build }) => {
            let mut proofs = Vec::with_capacity(goals.len());
            for sub in &goals {
                proofs.push(run(tactic, sub.clone(), leaf)?);
            }
            let thm = build(proofs)?;
            closes(&goal, &thm)?;
            Ok(thm)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Term;
    use crate::recorder;

    /// `forall n0. forall n1. ... body`, the names outermost first.
    fn statement(names: &[&str], body: Prop) -> Prop {
        let mut p = body;
        for name in names.iter().rev() {
            p = Prop::All((*name).to_string(), Box::new(p));
        }
        p
    }

    /// The chain a proof writes by hand: `all_intro`, innermost binder first.
    fn hand_written(names: &[&str], body: &Thm) -> Result<Thm, Error> {
        let mut t = body.clone();
        for name in names.iter().rev() {
            t = recorder::all_intro(name, &t)?;
        }
        Ok(t)
    }

    #[test]
    fn intros_answers_with_a_subgoal_and_not_a_theorem() {
        let x = Term::var("x");
        let body = Prop::Eq(x.clone(), x);
        let goal = Goal::new(statement(&["a", "b"], body.clone()));
        let Some(Outcome::Split { goals, .. }) = Intros.apply(&goal).unwrap() else {
            panic!("intros closes a quantified goal instead of leaving the body");
        };
        assert_eq!(goals.len(), 1, "one binder is one subgoal");
        assert_eq!(goals[0].target(), &statement(&["b"], body));
        assert_eq!(goals[0].vars(), vec!["a"]);
        assert_eq!(goal.vars(), Vec::<&str>::new(), "the goal itself is unchanged");
    }

    #[test]
    fn intros_does_not_apply_to_a_goal_with_no_binder_left() {
        let x = Term::var("x");
        let goal = Goal::new(Prop::Eq(x.clone(), x));
        assert!(Intros.apply(&goal).unwrap().is_none());
    }

    #[test]
    fn the_twelve_binder_chain_is_the_same_derivation() {
        // The shape of the twelve-line chain at the end of a statement quantified
        // over twelve names, and the same chain read as one script.
        let names = [
            "a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2", "e1", "e2", "f1", "f2",
        ];
        let v = Term::var("v");
        let body = recorder::refl(&v).unwrap();
        let goal = Goal::new(statement(&names, body.concl().clone()));
        let scripted = run(&Intros, goal, &|leaf| {
            assert_eq!(leaf.target(), body.concl(), "the leaf is the body");
            assert_eq!(leaf.vars(), names.to_vec(), "every binder is in scope");
            Ok(body.clone())
        })
        .unwrap();
        let manual = hand_written(&names, &body).unwrap();

        assert_eq!(manual.steps(), scripted.steps());
        assert_eq!(manual.occurrences(), scripted.occurrences());
        assert_eq!(manual.steps(), 13, "twelve binders and one refl");
        assert_eq!(manual.occurrences(), 13);
        // The artifact prints one line per rule application in the derivation, so
        // equal text is equal records: the tactic built the same tree.
        assert_eq!(recorder::emit(&manual).unwrap(), recorder::emit(&scripted).unwrap());
    }

    #[test]
    fn every_binder_chain_length_keeps_the_counts() {
        let names = ["n0", "n1", "n2", "n3", "n4", "n5", "n6", "n7", "n8", "n9", "n10", "n11"];
        let v = Term::var("v");
        let body = recorder::refl(&v).unwrap();
        for len in 0..=names.len() {
            let used = &names[..len];
            let goal = Goal::new(statement(used, body.concl().clone()));
            let scripted = run(&Intros, goal, &|_| Ok(body.clone())).unwrap();
            let manual = hand_written(used, &body).unwrap();
            assert_eq!(manual.steps(), scripted.steps(), "{len} binders");
            assert_eq!(manual.occurrences(), scripted.occurrences(), "{len} binders");
            assert_eq!(
                recorder::emit(&manual).unwrap(),
                recorder::emit(&scripted).unwrap(),
                "{len} binders"
            );
            assert_eq!(scripted.steps(), len + 1, "{len} binders and one refl");
        }
    }

    /// `at!` writes `?`, so it needs a function that returns a `Result`; the
    /// test's own body is where the comparison is.
    fn at_three(lemma: &Thm, x: &Term, y: &Term, z: &Term) -> Result<Thm, Error> {
        crate::at!(lemma.clone(), x, y, z)
    }

    #[test]
    fn the_three_deep_elim_chains_are_the_same_derivation() {
        // The other half of the plumbing: `all_elim(&all_elim(&all_elim(..)))`
        // written in one expression, six times, against `at!`.
        let lemma = crate::order::le_antisym().unwrap();
        let terms = [
            (Term::lit(1), Term::lit(2), Term::lit(3)),
            (Term::var("a"), Term::var("b"), Term::var("c")),
            (Term::var("x"), Term::lit(0), Term::var("y")),
            (Term::var("p"), Term::var("q"), Term::var("p")),
            (Term::lit(7), Term::var("m"), Term::lit(7)),
            (Term::var("u"), Term::var("v"), Term::var("w")),
        ];
        for (x, y, z) in terms {
            let manual = recorder::all_elim(
                &recorder::all_elim(&recorder::all_elim(&lemma, &x).unwrap(), &y).unwrap(),
                &z,
            )
            .unwrap();
            let folded = at_three(&lemma, &x, &y, &z).unwrap();
            assert_eq!(manual.steps(), folded.steps());
            assert_eq!(manual.occurrences(), folded.occurrences());
            assert_eq!(manual.steps(), lemma.steps() + 3, "three elims over the lemma's own proof");
            assert_eq!(manual.occurrences(), lemma.occurrences() + 3);
            assert_eq!(recorder::emit(&manual).unwrap(), recorder::emit(&folded).unwrap());
        }
    }

    /// The macros write `?`, so they need a function that returns a `Result`;
    /// these are the bodies the tests measure.
    fn under_sym(premise: Prop) -> Result<Thm, Error> {
        crate::under!(premise, |h| { recorder::sym(&h) })
    }

    fn under_ignoring(premise: Prop, x: &Term) -> Result<Thm, Error> {
        crate::under!(premise, |_h| { recorder::refl(x) })
    }

    fn open_ignoring(ex: Thm, x: &Term) -> Result<Thm, Error> {
        crate::open!(ex, "q0", |_opened| { recorder::refl(x) })
    }

    fn with_hypothesis(target: Prop, premise: Prop) -> (Goal, Thm) {
        let by = recorder::assume(premise.clone()).unwrap();
        let goal = Goal::new(target.clone());
        (goal.under(Hyp::Assumed { prop: Box::new(premise), by: by.clone() }, target), by)
    }

    /// The rewrite lands on the node the path names, and the step it builds lands
    /// on the goal it was taken from.
    #[test]
    fn rewrite_in_rewrites_the_node_the_path_names() {
        let (a, b, c, d) = (
            Term::var("a"),
            Term::var("b"),
            Term::var("c"),
            Term::var("d"),
        );
        let premise = Prop::Eq(b.clone(), d.clone());
        let target = Prop::Eq(a.clone() + b.clone(), c.clone());
        let (goal, _) = with_hypothesis(target.clone(), premise);
        let Some(Outcome::Split { goals, build }) = RewriteIn.apply(&goal).unwrap() else {
            panic!("the equation fits one node of the left side");
        };
        assert_eq!(goals.len(), 1);
        assert_eq!(
            goals[0].target(),
            &Prop::Eq(a.clone() + d.clone(), c.clone()),
            "the subterm the path names is the one replaced"
        );
        let sub = recorder::assume(goals[0].target().clone()).unwrap();
        let step = build(vec![sub]).unwrap();
        assert_eq!(step.concl(), &target, "the step lands on the goal");
    }

    /// The case that bites: the replacement's own term already occurs in the side,
    /// so a step that rewrote every occurrence backwards would land on a different
    /// goal. Naming one node is what makes this land.
    #[test]
    fn rewrite_in_is_exact_when_the_replacement_already_occurs() {
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let premise = Prop::Eq(a.clone(), b.clone());
        let target = Prop::Eq(a.clone() + b.clone(), c.clone());
        let (goal, _) = with_hypothesis(target.clone(), premise);
        let Some(Outcome::Split { goals, build }) = RewriteIn.apply(&goal).unwrap() else {
            panic!("the equation fits exactly one node");
        };
        assert_eq!(
            goals[0].target(),
            &Prop::Eq(b.clone() + b.clone(), c.clone()),
            "the left `a` became `b`, and the `b` that was already there did not move"
        );
        let sub = recorder::assume(goals[0].target().clone()).unwrap();
        let step = build(vec![sub]).unwrap();
        assert_eq!(step.concl(), &target, "and the step still lands on the goal");
    }

    /// An integer equality in scope is an equation one level up, and the rewrite
    /// reads it that way: `z_elim` turns `a - 0 = b - 0` into `a + 0 = b + 0`.
    #[test]
    fn rewrite_in_reads_an_integer_equality_as_the_equation_behind_it() {
        let (a, b) = (Term::var("a"), Term::var("b"));
        let zero = Term::lit(0);
        let premise = Prop::ZEq(a.clone(), zero.clone(), b.clone(), zero.clone());
        let target = Prop::Eq(a.clone() + zero.clone(), b.clone() + zero.clone());
        let (goal, _) = with_hypothesis(target.clone(), premise);
        let Some(Outcome::Split { goals, build }) = RewriteIn.apply(&goal).unwrap() else {
            panic!("the equation behind the integer equality fits the left side");
        };
        assert_eq!(
            goals[0].target(),
            &Prop::Eq(b.clone() + zero.clone(), b.clone() + zero.clone()),
            "the left side is the one the equation rewrites"
        );
        let sub = recorder::assume(goals[0].target().clone()).unwrap();
        let step = build(vec![sub]).unwrap();
        assert_eq!(step.concl(), &target, "the step lands on the goal");
    }

    /// Two places the equation fits is a decision the tactic does not take.
    #[test]
    fn rewrite_in_refuses_a_target_with_two_places_the_equation_fits() {
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let premise = Prop::Eq(a.clone(), b.clone());
        let target = Prop::Eq(a.clone() + a.clone(), c.clone());
        let (goal, _) = with_hypothesis(target, premise);
        assert!(
            RewriteIn.apply(&goal).unwrap().is_none(),
            "two places is a refusal, not a choice"
        );
    }

    #[test]
    fn under_is_assume_then_imp_intro_and_nothing_else() {
        let x = Term::var("x");
        let premise = Prop::Eq(x.clone(), Term::lit(0));
        let scripted = under_sym(premise.clone()).unwrap();
        let manual = {
            let h = recorder::assume(premise.clone()).unwrap();
            let body = recorder::sym(&h).unwrap();
            recorder::imp_intro(&premise, &body).unwrap()
        };
        assert_eq!(scripted.steps(), manual.steps());
        assert_eq!(scripted.occurrences(), manual.occurrences());
        assert_eq!(recorder::emit(&manual).unwrap(), recorder::emit(&scripted).unwrap());
        assert!(scripted.hyps().is_empty(), "the hypothesis is discharged");
    }

    #[test]
    fn under_refuses_a_body_that_ignores_the_hypothesis() {
        let x = Term::var("x");
        let premise = Prop::Eq(x.clone(), Term::lit(0));
        assert_eq!(
            under_ignoring(premise, &x).err(),
            Some(Error::Mismatch(
                "imp_intro: the premise does not carry the hypothesis it discharges"
            ))
        );
    }

    #[test]
    fn open_refuses_a_branch_that_ignores_the_witness_and_a_theorem_that_is_not_an_exists() {
        let x = Term::var("x");
        let exists = Prop::Exists("c".to_string(), Box::new(Prop::Eq(Term::var("c"), x.clone())));
        let ex = recorder::assume(exists.clone()).unwrap();
        assert_eq!(
            open_ignoring(ex, &x).err(),
            Some(Error::Mismatch(
                "exists_elim: the branch does not assume the body at the fresh name"
            ))
        );
        let not_exists = recorder::refl(&x).unwrap();
        assert_eq!(
            assume_at_fresh(&not_exists, "q0").err(),
            Some(Error::Shape("open: the theorem is not an existential"))
        );
    }

    #[test]
    fn a_two_level_rewrite_on_the_right_is_the_same_derivation() {
        let (x, y, w, z) = (
            Term::var("x"),
            Term::var("y"),
            Term::var("w"),
            Term::var("z"),
        );
        let lemma = crate::peano::add_comm_at(&w, &z).unwrap();
        let term = x.clone() + (y.clone() + (w.clone() + z.clone()));
        let manual = recorder::add_congr(
            &recorder::refl(&x).unwrap(),
            &recorder::add_congr(&recorder::refl(&y).unwrap(), &lemma).unwrap(),
        )
        .unwrap();
        let scripted = crate::rewrite!(term.clone(), [R, R], lemma.clone()).unwrap();
        assert_eq!(manual.steps(), scripted.steps());
        assert_eq!(manual.occurrences(), scripted.occurrences());
        assert_eq!(recorder::emit(&manual).unwrap(), recorder::emit(&scripted).unwrap());
        assert_eq!(manual.concl(), scripted.concl());
    }

    #[test]
    fn a_rewrite_on_the_left_puts_the_proved_side_first() {
        let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
        let lemma = crate::peano::add_comm_at(&a, &b).unwrap();
        let term = (a.clone() + b.clone()) + c.clone();
        let manual = recorder::add_congr(&lemma, &recorder::refl(&c).unwrap()).unwrap();
        let scripted = crate::rewrite!(term.clone(), [L], lemma.clone()).unwrap();
        assert_eq!(manual.steps(), scripted.steps());
        assert_eq!(recorder::emit(&manual).unwrap(), recorder::emit(&scripted).unwrap());
    }

    #[test]
    fn a_backwards_rewrite_is_sym_at_the_leaf() {
        let (x, w, z) = (Term::var("x"), Term::var("w"), Term::var("z"));
        let lemma = crate::peano::add_comm_at(&w, &z).unwrap();
        let term = x.clone() + (z.clone() + w.clone());
        let manual =
            recorder::add_congr(&recorder::refl(&x).unwrap(), &recorder::sym(&lemma).unwrap())
                .unwrap();
        let scripted = crate::rewrite_back!(term.clone(), [R], lemma.clone()).unwrap();
        assert_eq!(manual.steps(), scripted.steps());
        assert_eq!(recorder::emit(&manual).unwrap(), recorder::emit(&scripted).unwrap());
    }

    #[test]
    fn a_rewrite_refuses_a_path_that_does_not_name_the_side() {
        let (x, w, z) = (Term::var("x"), Term::var("w"), Term::var("z"));
        let lemma = crate::peano::add_comm_at(&w, &z).unwrap();
        let wrong = x.clone() + x.clone();
        assert_eq!(
            crate::rewrite!(wrong, [R], lemma.clone()).err(),
            Some(Error::Mismatch(
                "rewrite: the term at the path is not the side of the equation"
            ))
        );
        assert_eq!(
            crate::rewrite!(x.clone() + (w + z), [R, R, R], lemma).err(),
            Some(Error::Shape("rewrite: the path does not name a node of the term"))
        );
    }

    #[test]
    fn a_leaf_that_proves_something_else_is_refused() {
        let x = Term::var("x");
        let goal = Goal::new(statement(&["a"], Prop::Eq(x.clone(), Term::lit(0))));
        let other = recorder::refl(&x).unwrap();
        assert_eq!(
            run(&Intros, goal, &|_| Ok(other.clone())).err(),
            Some(Error::Shape("goal: the theorem proves a different proposition"))
        );
    }

    #[test]
    fn a_leaf_that_uses_a_hypothesis_out_of_scope_is_refused() {
        // The leaf proves the right proposition, from a hypothesis nobody put in
        // scope: the goal has no hypotheses at all.
        let x = Term::var("x");
        let assumed = Prop::Eq(x.clone(), x.clone());
        let hyp = recorder::assume(assumed.clone()).unwrap();
        let leaf = recorder::sym(&hyp).unwrap();
        let goal = Goal::new(leaf.concl().clone());
        assert_eq!(
            run(&Intros, goal, &|_| Ok(leaf.clone())).err(),
            Some(Error::Shape(
                "goal: the theorem uses a hypothesis that is not in scope"
            ))
        );
    }

    /// A test double, not part of the engine: a tactic whose builder returns a
    /// theorem for some other proposition.
    struct BuilderThatLies;

    impl Tactic for BuilderThatLies {
        fn name(&self) -> &'static str {
            "builder-that-lies"
        }

        fn apply(&self, _goal: &Goal) -> Result<Option<Outcome>, Error> {
            let x = Term::var("x");
            Ok(Some(Outcome::Split {
                goals: Vec::new(),
                build: Box::new(move |_| recorder::refl(&x)),
            }))
        }
    }

    #[test]
    fn a_builder_that_proves_something_else_is_refused() {
        let x = Term::var("x");
        let goal = Goal::new(Prop::Eq(x.clone(), Term::lit(0)));
        assert_eq!(
            run(&BuilderThatLies, goal, &|_| Err(Error::Shape("no leaf was asked for"))).err(),
            Some(Error::Shape("goal: the theorem proves a different proposition"))
        );
    }

    /// A test double, not part of the engine: the smallest tactic that closes a
    /// goal outright, so the `Closed` arm of the driver is exercised.
    struct TestRefl;

    impl Tactic for TestRefl {
        fn name(&self) -> &'static str {
            "test-refl"
        }

        fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
            match goal.target() {
                Prop::Eq(l, r) if l == r => Ok(Some(Outcome::Closed(recorder::refl(l)?))),
                _ => Ok(None),
            }
        }
    }

    #[test]
    fn a_tactic_that_closes_the_goal_is_accepted_only_when_it_proves_it() {
        let x = Term::var("x");
        let closed = run(&TestRefl, Goal::new(Prop::Eq(x.clone(), x.clone())), &|_| {
            Err(Error::Shape("no leaf was asked for"))
        })
        .unwrap();
        assert_eq!(closed.steps(), 1);
        let refused = run(&TestRefl, Goal::new(Prop::Eq(x.clone(), Term::lit(0))), &|_| {
            Err(Error::Shape("no leaf was asked for"))
        });
        assert_eq!(refused.err(), Some(Error::Shape("no leaf was asked for")));
    }
}
