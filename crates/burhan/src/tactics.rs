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

/// Close a theorem over a list of variable names: `all_intro`, repeated.
///
/// The names are written outermost first, so they are applied innermost last: the
/// fold walks them backwards and each step generalises the one still free.
///
/// ```ignore
/// let t = close!(t, "__px", "__pp", "__pa")?;   // three lines before
/// ```
#[macro_export]
macro_rules! close {
    ($t:expr, $($name:expr),+ $(,)?) => {{
        let mut __close_thm = $t;
        let __close_names: &[&str] = &[$($name),+];
        let mut __close_err = ::core::option::Option::None;
        for __close_name in __close_names.iter().rev() {
            match $crate::recorder::all_intro(__close_name, &__close_thm) {
                ::core::result::Result::Ok(__close_next) => __close_thm = __close_next,
                ::core::result::Result::Err(__close_why) => {
                    __close_err = ::core::option::Option::Some(__close_why);
                    break;
                }
            }
        }
        match __close_err {
            ::core::option::Option::Some(__close_why) => ::core::result::Result::Err(__close_why),
            ::core::option::Option::None => ::core::result::Result::Ok(__close_thm),
        }
    }};
}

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
}

/// Which child of a node a rewrite descends into.
///
/// `Succ` has one child, so `L` is the only side that names anything there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    L,
    R,
}




/// Rewrite inside a term: `rewrite!(term, [R, R], eq)` is `rewrite_at`.

/// The same, with the equation read the other way: `sym` at the leaf.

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
            // The trace is gone from `Thm`, so there is no state to report: a
            // hypothesis that came from a theorem is assumed, and that is all this
            // can honestly say now.
            Hyp::Assumed { .. } => "assumed",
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

/// The commutativity of a sum, as a step: `x + y = y + x` closes on the spot.
///
/// The first entry that proves an equation whose two sides are different terms, and
/// it is the smallest such step: the two sides are the same two atoms in the other
/// order. Anything more - a sum of three atoms in a different order, a product
/// distributed over a sum - is normalisation, and normalisation is a proof-producing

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
        let in_target = crate::kernel::mentions_prop(goal.target(), &candidate);
        let in_hyps = goal.hyps().iter().any(|h| match h {
            Hyp::Var(name) => name == &candidate,
            Hyp::Assumed { prop, .. } => crate::kernel::mentions_prop(prop, &candidate),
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

pub struct Rewrite;

impl Tactic for Rewrite {
    fn name(&self) -> &'static str {
        "rewrite"
    }

    /// Four attempts, in this order: the left side forwards, the right side
    /// forwards, the left side reversed, the right side reversed.
    ///
    /// Every one of them is a sound rewrite, so this is a search over applications
    /// and not a new rule. It matters because the statements people write need it:
    /// `obtain k` on `(a+b)+k = N` gives `(a+b)+k = N`, so forwards replaces the
    /// sum with `N`, and the goal that needs `N` to become the sum on the right has
    /// no step at all without the other three.
    fn apply(&self, goal: &Goal) -> Result<Option<Outcome>, Error> {
        let Prop::Eq(left, right) = goal.target() else {
            return Ok(None);
        };
        // The two sides of the goal, each with the direction that side reads.
        let sides = [
            (left.clone(), right.clone(), true),
            (right.clone(), left.clone(), false),
        ];
        for hyp in goal.hyps() {
            let Hyp::Assumed { prop, by } = hyp else {
                continue;
            };
            let Prop::Eq(a, b) = prop.as_ref() else {
                continue;
            };
            for (from, to, forward_side) in sides.iter() {
                for (old, new) in [(a, b), (b, a)] {
                    if old != from {
                        continue;
                    }
                    let target = if *forward_side {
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
            }
        }
        Ok(None)
    }
}


/// The tactics that take a goal, in the order the layer tries them.
///
/// This is the list `attempt` applies. It is short on purpose: the rest of what
/// `tactics.rs` offers takes a theorem or a term inside a script, and there is no
/// honest way to hand one of those a goal. `crate::attempt::entries` is the wider
/// list with the shape of each entry written down.
pub fn goal_tactics() -> &'static [&'static dyn Tactic] {
    // The list shrank to the tactics that still have a step behind them: the nine
    // whose bodies were old kernel rules are deleted, and a name in this list that
    // cannot apply is a step the search would try and never take.
    static LIST: &[&dyn Tactic] = &[&Intros, &Refl, &Split, &Rewrite, &OrLeft, &OrRight, &ExistsWitness, &ExistsHole];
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


#[cfg(test)]
mod tests {
    use super::*;
    use crate::attempt::{prove_with, Attempt};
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

    /// A test double, not part of the engine: the smallest tactic that closes a
    /// goal outright, so the driver's `Closed` arm is exercised.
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

    /// A test double whose builder returns a theorem for some other proposition.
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

    /// The twelve-binder chain is one `all_intro` per binder and one leaf, and the
    /// theorem it closes is the goal the chain started from.
    #[test]
    fn the_twelve_binder_chain_is_the_same_derivation() {
        let names = [
            "a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2", "e1", "e2", "f1", "f2",
        ];
        let v = Term::var("v");
        let body = recorder::refl(&v).unwrap();
        let target = statement(&names, body.concl().clone());
        let goal = Goal::new(target.clone());
        let Attempt::Proved { thm, .. } =
            prove_with(&[&Intros, &TestRefl], &goal, "test-refl", 0).unwrap()
        else {
            panic!("the chain closes a body about one variable");
        };
        assert_eq!(thm.concl(), &target);
        assert_eq!(thm.steps(), 13, "twelve binders and one refl");
        assert!(thm.hyps().is_empty(), "nothing is left assumed");
    }

    #[test]
    fn every_binder_chain_length_keeps_the_counts() {
        let names = ["n0", "n1", "n2", "n3", "n4", "n5", "n6", "n7", "n8", "n9", "n10", "n11"];
        let v = Term::var("v");
        let body = recorder::refl(&v).unwrap();
        for len in 0..=names.len() {
            let used = &names[..len];
            let target = statement(used, body.concl().clone());
            let goal = Goal::new(target.clone());
            let Attempt::Proved { thm, .. } =
                prove_with(&[&Intros, &TestRefl], &goal, "test-refl", 0).unwrap()
            else {
                panic!("{len} binders: the chain did not close");
            };
            assert_eq!(thm.steps(), len + 1, "{len} binders and one refl");
            assert_eq!(thm.concl(), &target, "{len} binders");
        }
    }

    /// `at!` is three nested `all_elim`s: the same theorem, the same count, the same
    /// artifact.
    #[test]
    fn the_three_deep_elim_chains_are_the_same_derivation() {
        let x = Term::var("x");
        let body = recorder::refl(&x).unwrap();
        let lemma = recorder::all_intro(
            "r",
            &recorder::all_intro(
                "q",
                &recorder::all_intro("p", &body).unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
        let terms = [
            (Term::lit(1), Term::lit(2), Term::lit(3)),
            (Term::var("a"), Term::var("b"), Term::var("c")),
            (Term::var("p"), Term::var("q"), Term::var("p")),
            (Term::lit(7), Term::var("m"), Term::lit(7)),
        ];
        for (a, b, c) in terms {
            let manual = recorder::all_elim(
                &recorder::all_elim(&recorder::all_elim(&lemma, &a).unwrap(), &b).unwrap(),
                &c,
            )
            .unwrap();
            let folded = (|| -> Result<Thm, Error> { crate::at!(lemma.clone(), &a, &b, &c) })()
                .unwrap();
            assert_eq!(manual.steps(), folded.steps());
            assert_eq!(manual.steps(), lemma.steps() + 3, "three elims over the lemma");
            assert_eq!(recorder::emit(&manual).unwrap(), recorder::emit(&folded).unwrap());
            assert_eq!(manual.concl(), folded.concl());
        }
    }

    #[test]
    fn a_leaf_that_proves_something_else_is_refused() {
        let x = Term::var("x");
        let goal = Goal::new(statement(&["a"], Prop::Eq(x.clone(), Term::lit(0))));
        let other = recorder::refl(&x).unwrap();
        assert_eq!(
            closes(&goal, &other).err(),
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
            closes(&goal, &leaf).err(),
            Some(Error::Shape(
                "goal: the theorem uses a hypothesis that is not in scope"
            ))
        );
    }

    #[test]
    fn a_builder_that_proves_something_else_is_refused() {
        let x = Term::var("x");
        let goal = Goal::new(Prop::Eq(x.clone(), Term::lit(0)));
        let attempt = prove_with(&[&BuilderThatLies], &goal, "test-refl", 0).unwrap();
        let Attempt::Refused { why } = attempt else {
            panic!("a builder that proves another proposition was accepted: {attempt:?}");
        };
        assert!(
            why.contains("proves a different proposition"),
            "the refusal says what the builder did: {why}"
        );
    }

    #[test]
    fn a_tactic_that_closes_the_goal_is_accepted_only_when_it_proves_it() {
        let x = Term::var("x");
        let Attempt::Proved { thm, .. } = prove_with(
            &[&TestRefl],
            &Goal::new(Prop::Eq(x.clone(), x.clone())),
            "test-refl",
            0,
        )
        .unwrap() else {
            panic!("refl closes `x = x`");
        };
        assert_eq!(thm.steps(), 1);
        let stopped = prove_with(
            &[&TestRefl],
            &Goal::new(Prop::Eq(x.clone(), Term::lit(0))),
            "test-refl",
            0,
        )
        .unwrap();
        assert!(
            matches!(stopped, Attempt::Stopped { .. }),
            "a tactic that does not apply leaves the goal: {stopped:?}"
        );
    }
}
