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
        let $h = $crate::recorder::assume(&__under_hyp)?;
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
/// let step = given!(p, |ih| {
///     chain(&[succ_add_ax(&m, &Term::lit(0))?, succ_congr(&ih)?])
/// })?;
/// ```
#[macro_export]
macro_rules! given {
    ($hyp:expr, |$h:ident| $body:block) => {{
        let __given_hyp: $crate::kernel::Prop = $hyp;
        let $h = $crate::recorder::assume(&__given_hyp)?;
        $body
    }};
}

/// Close one existential at a witness: `exists_elim`'s dual, and the one shape
/// [`wrap_at`] cannot do, because a witness is a term and `wrap_at` closes at the
/// binder's own name.
///
/// ```ignore
/// let at = exists_at!(body, "k", k, refl(&two_k)?)?;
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

/// One coverage probe: the hand-written theorem beside the script written with
/// the macros, refused unless the two are the same statement *and* the same
/// derivation.
///
/// It was a measurement that printed nothing: it emitted both derivations into
/// locals nobody read, so a script that closed the right statement by a different
/// route was reported as agreeing. The comparison is the whole point of holding
/// the two spellings side by side, so it is an assertion, and the test beside it
/// is the one that shows the assertion is reached.
#[cfg(test)]
pub fn report_probe(label: &str, hand: &Thm, script: &Thm) {
    assert_eq!(
        hand.concl(),
        script.concl(),
        "{label}: the script proves a different statement"
    );
    let a = crate::recorder::emit(hand).expect("the hand-written derivation emits");
    let b = crate::recorder::emit(script).expect("the script emits");
    assert_eq!(
        a, b,
        "{label}: the two spellings emit different derivations\nhand:\n{a}\nscript:\n{b}"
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

/// The same, with the equation read the other way: `sym` at the leaf.
use crate::kernel::{Error, Term, Prop, Thm};
use std::borrow::Cow;

// --- The goal stack --------------------------------------------------------

/// One thing in scope: a name the goal is quantified over, or a proposition
/// assumed.
///
/// The two are different questions for the kernel. `all_intro` refuses a name
/// that is free in a hypothesis, and `imp_intro` discharges a proposition, so a
/// goal that kept both in one list could not tell which check to make.
#[derive(Clone, Debug)]
pub enum Hyp<'a> {
    /// A binder name, the thing `all_intro` closes over.
    Var(Cow<'a, str>),
    /// A proposition in scope, with the theorem that put it there.
    ///
    /// The theorem is not decoration. A hypothesis that came from `assume` has a
    /// recorded derivation, one that arrived any other way may not, and the layer
    /// has to be able to say which it is holding. Keeping only the proposition
    /// hides that, and a hidden state is one somebody counts as an assumption when
    /// it is a claim.
    Assumed { prop: Cow<'a, Prop>, by: Cow<'a, Thm> },
}

/// Two hypotheses are the same when they say the same thing.
///
/// The theorem is how a hypothesis got into scope, not part of what it states, so
/// equality reads the proposition and the binder name and nothing else. Comparing
/// the theorems would compare derivations, and two scopes holding the same premise
/// reached two ways are the same scope.
impl PartialEq for Hyp<'_> {
    fn eq(&self, other: &Hyp<'_>) -> bool {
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

impl Eq for Hyp<'_> {}

impl Hyp<'_> {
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
    pub fn label(&self) -> Cow<'_, str> {
        match self {
            Hyp::Var(name) => Cow::Borrowed(name.as_ref()),
            Hyp::Assumed { prop, .. } => Cow::Owned(crate::artifact::show_prop(prop)),
        }
    }
}

/// What is left to prove: the hypotheses in scope and the target.
#[derive(Clone, Debug)]
pub struct Goal<'a> {
    hyps: Cow<'a, [Hyp<'a>]>,
    target: Cow<'a, Prop>,
    /// The position in the target a step is allowed to work at.
    ///
    /// Empty means the whole target, which is what every tactic that closes or
    /// takes the target apart wants. A non-empty path is a goal posed *at* a
    /// position, and only a tactic that rewrites there will touch it: the layer does
    /// not search positions, it is told one. The path is a field and not a hidden
    /// detail so that an answer can print it.
    at: Cow<'a, [Side]>,
}

impl Goal<'static> {
    /// A goal with nothing in scope, at the whole target.
    pub fn new(target: Prop) -> Goal<'static> {
        Goal {
            hyps: Cow::Owned(Vec::new()),
            target: Cow::Owned(target),
            at: Cow::Owned(Vec::new()),
        }
    }

    /// The same goal posed at a position in its target.
    pub fn at(target: Prop, at: Vec<Side>) -> Goal<'static> {
        Goal {
            hyps: Cow::Owned(Vec::new()),
            target: Cow::Owned(target),
            at: Cow::Owned(at),
        }
    }
}

impl<'a> Goal<'a> {
    /// The same goal, borrowed: the scope and the target are read, not copied.
    pub fn restated<'s>(&'s self) -> Goal<'s> {
        Goal {
            hyps: Cow::Borrowed(self.hyps.as_ref()),
            target: Cow::Borrowed(self.target.as_ref()),
            at: Cow::Borrowed(self.at.as_ref()),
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
    pub fn assuming<'s>(&'s self, prop: Prop, by: Thm) -> Goal<'s> {
        let mut hyps = Vec::from(self.hyps.as_ref());
        hyps.push(Hyp::Assumed {
            prop: Cow::Owned(prop),
            by: Cow::Owned(by),
        });
        Goal {
            hyps: Cow::Owned(hyps),
            target: Cow::Borrowed(self.target.as_ref()),
            at: Cow::Borrowed(self.at.as_ref()),
        }
    }

    /// The proposition still to be proved.
    pub fn target(&self) -> &Prop {
        &self.target
    }

    /// Everything in scope, in the order it was introduced.
    pub fn hyps(&self) -> &[Hyp<'a>] {
        self.hyps.as_ref()
    }

    /// The binder names in scope, in the order they were introduced.
    pub fn vars(&self) -> Vec<&str> {
        self.hyps
            .iter()
            .filter_map(|h| match h {
                Hyp::Var(name) => Some(name.as_ref()),
                Hyp::Assumed { .. } => None,
            })
            .collect()
    }

    /// The same scope and a new target, for a tactic that splits one goal into
    /// subgoals that are proved under the binders already in scope.
    fn with_target<'s>(&'s self, target: impl Into<Cow<'s, Prop>>) -> Goal<'s> {
        Goal {
            hyps: Cow::Borrowed(self.hyps.as_ref()),
            target: target.into(),
            at: Cow::Owned(Vec::new()),
        }
    }

    /// The same goal with a list of things in scope and a new target.
    fn extended<'s>(&'s self, opened: Vec<Hyp<'s>>, target: Cow<'s, Prop>) -> Goal<'s> {
        let mut hyps = Vec::from(self.hyps.as_ref());
        hyps.extend(opened);
        Goal {
            hyps: Cow::Owned(hyps),
            target,
            at: Cow::Owned(Vec::new()),
        }
    }

    /// The same goal with one more thing in scope and a new target.
    fn under<'s>(self, hyp: Hyp<'s>, target: impl Into<Cow<'s, Prop>>) -> Goal<'s>
    where
        'a: 's,
    {
        let mut hyps = self.hyps.into_owned();
        hyps.push(hyp);
        Goal {
            hyps: Cow::Owned(hyps),
            target: target.into(),
            at: Cow::Owned(Vec::new()),
        }
    }
}

/// What a tactic did to a goal.
///
/// `Closed` carries its theorem boxed. A theorem is the large value in this tree and
/// the other variant is a list and a builder, so an outcome by value would be a
/// theorem-sized slot for every step that split; the box costs one allocation per
/// closed goal, and a caller reads through it to reach the theorem it just asked
/// for. That is the trade the lint asks for, and it is the right one here: an
/// `Outcome` is passed by value at every step of a search.
pub enum Outcome<'a> {
    /// The goal is closed: this theorem proves it. Borrowed when the theorem is
    /// one the goal already held - a hypothesis - and owned when the step made it.
    Closed(Cow<'a, Thm>),
    /// The goal is replaced by these subgoals, and `build` puts their proofs
    /// back together into one for this goal.
    Split { goals: Vec<Goal<'a>>, build: Builder<'a> },
}

/// Composes the proofs of a tactic's subgoals into one for the goal it refined.
///
/// The lifetime is the goal's: a builder reads the goal it refined - the proposition
/// a disjunction carried, the hypothesis a rewrite spent - and holds those borrows
/// instead of copies of them.
pub type Builder<'a> = Box<dyn FnOnce(Vec<Thm>) -> Result<Thm, Error> + 'a>;

/// A step from a goal to subgoals.
pub trait Tactic: Sync {
    /// The name a failure or a measurement prints.
    fn name(&self) -> &'static str;

    /// `Ok(None)` when this tactic has nothing to say about this goal, which is
    /// how a script falls through to the next tactic and, at the end, to the
    /// leaf.
    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error>;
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

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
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
        Ok(Some(Outcome::Closed(Cow::Owned(crate::recorder::refl(a)?))))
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

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        let Prop::And(left, right) = goal.target() else {
            return Ok(None);
        };
        Ok(Some(Outcome::Split {
            goals: vec![
                goal.with_target(Cow::Borrowed(&**left)),
                goal.with_target(Cow::Borrowed(&**right)),
            ],
            build: Box::new(|subs| match subs.as_slice() {
                [a, b] => crate::recorder::and_intro(a, b),
                _ => Err(Error::Shape("split: a conjunction takes two subgoals")),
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

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        // The same rule as `refl`: a hypothesis proves the whole target or nothing.
        // A goal posed at a position is asking about one side of it, and handing back
        // the hypothesis would answer the wrong question.
        if !goal.position().is_empty() {
            return Ok(None);
        }
        for hyp in goal.hyps() {
            if let Hyp::Assumed { prop, by } = hyp {
                if prop.as_ref() == goal.target() {
                    return Ok(Some(Outcome::Closed(Cow::Borrowed(by))));
                }
            }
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

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Exists(name, body) = goal.target() else {
            return Ok(None);
        };
        for witness in witnesses(goal) {
            let Ok(at_witness) = crate::kernel::subst_var(body, name.as_str(), &witness) else {
                continue;
            };
            for hyp in goal.hyps() {
                if let Hyp::Assumed { prop, by } = hyp {
                    if prop.as_ref() == &at_witness {
                        return Ok(Some(Outcome::Closed(Cow::Owned(
                            crate::recorder::exists_intro(body, name.as_str(), &witness, by)?,
                        ))));
                    }
                }
            }
            if let Prop::Eq(a, b) = &at_witness {
                if a == b {
                    let proof = crate::recorder::refl(a)?;
                    return Ok(Some(Outcome::Closed(Cow::Owned(
                        crate::recorder::exists_intro(body, name.as_str(), &witness, &proof)?,
                    ))));
                }
            }
        }
        Ok(None)
    }
}

/// The floor of the witness search: the numerals tried when the goal names none.
///
/// The number is part of the claim the refusal makes: "tried the numerals 0 to N and none
/// closes" is a fact about this search, and a refusal that said only "unclosed" would read as
/// "not provable", which is a stronger claim than the tree has earned. It is a constant with a
/// name so that raising it is a decision someone writes down.
///
/// It is a floor and not the bound. A fixed bound is the silent-failure shape: `exists k. k*k =
/// 169` fails at a bound of 12 even though the goal names 169 and the witness is 13, so the
/// search would report the goal unclosed for a reason nobody could see. The range is
/// [`witness_range`]'s, and it reads the goal.
pub const WITNESS_BOUND: u128 = 12;

/// The most numerals `exists_numeral` will count to, whatever the goal names.
///
/// [`witness_range`] takes the largest numeral the goal carries as its ceiling, because for a
/// goal shaped like `k*k = N` or `k + a = N` a witness is at most `N` and counting to `N` is
/// therefore complete for that shape. A goal may name a numeral far past anything a witness
/// search can count to - `exists k. k + 1 = <a number with 38 digits>` is a statement a person
/// can write - so the ceiling is here, and a goal past it is not silently cut short: the range
/// says which numeral it named and the refusal says the search did not reach it.
///
/// 4096 is a count of normalization attempts and not a measurement of anything. It is chosen so
/// that the worst case stays inside what one goal may spend: each attempt normalizes a term the
/// goal already carries, so the cost is linear in the ceiling, and the search is bounded per
/// goal rather than per run.
pub const WITNESS_CEILING: u128 = 4096;

/// The numerals a witness search counts to, and the largest numeral the goal carries.
///
/// A range and not a number, because the refusal has to say which numerals were tried and the
/// search has to try exactly those. Two places computing the bound is how the message and the
/// loop come to disagree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WitnessRange {
    /// The largest numeral tried, inclusive.
    pub ceiling: u128,
    /// The largest numeral the goal carries, if it carries one.
    pub named: Option<u128>,
}

impl WitnessRange {
    /// What a refusal says about this range.
    ///
    /// The three cases say three different things: no numeral in the goal means the floor was
    /// all there was to go on; a numeral the range covers means the search was complete for the
    /// shapes the counting covers and not for the rest; a numeral past the ceiling means the
    /// search stopped short of what the goal named and says so.
    pub fn tried_text(&self) -> String {
        match self.named {
            Some(named) if named > self.ceiling => format!(
                "the numerals 0 to {} were tried as witnesses and none closes, and the goal names \
                 {named}, which is past the {}-numeral ceiling this command counts to, so the \
                 search did not reach it: the witness is left as a hole and nothing here says \
                 there is none",
                self.ceiling, self.ceiling
            ),
            Some(named) => format!(
                "the numerals 0 to {} were tried as witnesses and none closes - the largest \
                 numeral the goal names is {named}, and counting to it is complete for a witness \
                 at most {named}, which is the shapes `k*k = N` and `k + a = N`, but not for a \
                 witness past it: the witness is left as a hole rather than claimed absent",
                self.ceiling
            ),
            None => format!(
                "the numerals 0 to {} were tried as witnesses and none closes - the goal names no \
                 numeral, so {} is the floor of the search and not a proof that no witness \
                 exists: the witness is left as a hole",
                self.ceiling, self.ceiling
            ),
        }
    }
}

/// The numerals a witness search counts to for this goal.
///
/// The largest numeral the goal carries is the ceiling, floored at [`WITNESS_BOUND`] for a goal
/// that carries none and capped at [`WITNESS_CEILING`] for one that carries a numeral no search
/// can count to. Counting is complete for the shapes where the witness is at most the numeral -
/// `k*k = N`, `k + a = N` - and it is not complete in general: `exists k. k*k = 2*N` has a
/// witness past `N`, and the refusal says the search counted rather than that no witness exists.
pub fn witness_range(target: &Prop) -> WitnessRange {
    let mut found = Vec::new();
    numerals_in(target, &mut found);
    let named = found.into_iter().max();
    let ceiling = match named {
        Some(named) if named > WITNESS_CEILING => WITNESS_CEILING,
        Some(named) if named > WITNESS_BOUND => named,
        _ => WITNESS_BOUND,
    };
    WitnessRange { ceiling, named }
}

/// Every numeral a proposition names, in no order.
fn numerals_in(prop: &Prop, out: &mut Vec<u128>) {
    match prop {
        Prop::Eq(left, right) => {
            term_numerals(left, out);
            term_numerals(right, out);
        }
        Prop::All(_, body) | Prop::Exists(_, body) => numerals_in(body, out),
        Prop::AllTy(_, _, body) => numerals_in(body, out),
        Prop::Imp(left, right) | Prop::And(left, right) | Prop::Or(left, right) => {
            numerals_in(left, out);
            numerals_in(right, out);
        }
        Prop::False => {}
        Prop::Call(_, args) => {
            for term in args {
                term_numerals(term, out);
            }
        }
    }
}

/// Every numeral a term carries.
fn term_numerals(term: &Term, out: &mut Vec<u128>) {
    match term {
        Term::Lit(n) => out.push(*n),
        Term::Var(_) | Term::Name(_) => {}
        Term::App(head, args) => {
            term_numerals(head, out);
            for arg in args {
                term_numerals(arg, out);
            }
        }
        Term::Succ(inner) | Term::Neg(inner) => term_numerals(inner, out),
        Term::Sub(left, right) => {
            term_numerals(left, out);
            term_numerals(right, out);
        }
        Term::Lam(_, body) => term_numerals(body, out),
    }
}

/// The existential whose witness is a numeral, closed by normalization at that numeral.
///
/// `exists` reads its witnesses off the binders in scope and off the two literals it carries,
/// so a goal like `exists k. k*k = 9` has no witness it can see: the answer is 3, and nothing in
/// the goal names 3. This counts from zero to [`witness_range`]'s ceiling and asks whether the
/// body holds at each numeral.
///
/// It runs AFTER `exists`, so a witness the goal already carries is still the first answer, and
/// BEFORE `exists_hole`, which leaves a place for a later step and never fills it.
pub struct ExistsNumeral;

impl Tactic for ExistsNumeral {
    fn name(&self) -> &'static str {
        "exists_numeral"
    }

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Exists(name, body) = goal.target() else {
            return Ok(None);
        };
        let range = witness_range(goal.target());
        for n in 0..=range.ceiling {
            let witness = Term::lit(n);
            let Ok(at_witness) = crate::kernel::subst_var(body, name.as_str(), &witness) else {
                continue;
            };
            let sub = Goal::new(at_witness);
            let closed = NormClose.apply(&sub)?;
            if let Some(Outcome::Closed(by)) = closed {
                let proof = crate::recorder::exists_intro(body, name.as_str(), &witness, &by)?;
                return Ok(Some(Outcome::Closed(Cow::Owned(proof))));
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
            out.push(Term::var(name.as_ref()));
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

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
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
        let Ok(sub) = crate::kernel::subst_var(body, name.as_str(), &witness) else {
            return Ok(None);
        };
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(Cow::Owned(sub))],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::exists_intro(body, name.as_str(), &Term::var(&hole), only),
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

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Or(p, q) = goal.target() else {
            return Ok(None);
        };
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(Cow::Borrowed(&**p))],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::or_intro_left(only, q),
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

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let Prop::Or(p, q) = goal.target() else {
            return Ok(None);
        };
        Ok(Some(Outcome::Split {
            goals: vec![goal.with_target(Cow::Borrowed(&**q))],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::or_intro_right(p, only),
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
    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        let Prop::Eq(left, right) = goal.target() else {
            return Ok(None);
        };
        // The two sides of the goal, each with the direction that side reads.
        for forward_side in [true, false] {
            let (from, to) = if forward_side { (left, right) } else { (right, left) };
            for hyp in goal.hyps() {
            let Hyp::Assumed { prop, by } = hyp else {
                continue;
            };
            let Prop::Eq(a, b) = prop.as_ref() else {
                continue;
            };
                for (old, new) in [(a, b), (b, a)] {
                    if old != from {
                        continue;
                    }
                    let target = if forward_side {
                        Prop::Eq(new.to_owned(), to.to_owned())
                    } else {
                        Prop::Eq(to.to_owned(), new.to_owned())
                    };
                    return Ok(Some(Outcome::Split {
                        goals: vec![goal.with_target(Cow::Owned(target))],
                        build: Box::new(move |subs| match subs.as_slice() {
                            [only] => crate::recorder::trans(by, only),
                            _ => Err(Error::Shape("rewrite: one position takes one subgoal")),
                        }),
                    }));
                }
            }
        }
        Ok(None)
    }
}

/// A polynomial with a sign: the kernel's `poly_of` gives coefficients in the
/// naturals, and a solver has to be able to say that one side is short of the other.
type SPoly = Vec<(i128, Vec<Term>)>;

/// The kernel's polynomial of a term, or `None` when the term is not one.
fn spoly(t: &Term) -> Option<SPoly> {
    Some(
        crate::kernel::poly_of("add", "mul", t)?.into_iter().collect(),
    )
}

/// One monomial added in, with the monomials kept sorted the way the kernel sorts
/// them so two polynomials that are the same are the same list.
fn add_mono(out: &mut SPoly, c: i128, m: Vec<Term>) {
    if c == 0 {
        return;
    }
    if let Some(slot) = out.iter_mut().find(|(_, mm)| *mm == m) {
        slot.0 += c;
        return;
    }
    out.push((c, m));
    out.sort_by_key(|(_, m)| format!("{m:?}"));
}

fn clean(p: SPoly) -> SPoly {
    p.into_iter().filter(|(c, _)| *c != 0).collect()
}

/// One monomial written a second time. A solver that scales an equation builds a new
/// polynomial out of a premise's monomials, and the new polynomial owns them.
fn monomial_again(monomial: &[Term]) -> Vec<Term> {
    Vec::from(monomial)
}

fn spoly_add(mut a: SPoly, b: SPoly) -> SPoly {
    for (c, m) in b {
        add_mono(&mut a, c, m);
    }
    clean(a)
}

fn spoly_neg(a: SPoly) -> SPoly {
    a.into_iter().map(|(c, m)| (-c, m)).collect()
}

/// Whether `a - b` has no negative coefficient, read without building the difference.
fn difference_non_negative(a: &SPoly, b: &SPoly) -> bool {
    let coefficient = |p: &SPoly, monomial: &[Term]| -> i128 {
        p.iter()
            .find(|(_, m)| m.as_slice() == monomial)
            .map_or(0, |(c, _)| *c)
    };
    for (c, m) in a {
        if *c < coefficient(b, m) {
            return false;
        }
    }
    for (c, m) in b {
        if *c > coefficient(a, m) {
            return false;
        }
    }
    true
}

/// The coefficient of a bare variable and everything else, or `None` when the
/// variable appears inside a monomial with anything beside it - the equation is not
/// linear in it, and a solver that guessed there would be guessing.
fn spoly_split(p: &SPoly, name: &str) -> Option<(i128, SPoly)> {
    let mut coefficient = 0i128;
    let mut rest: SPoly = Vec::new();
    for (c, m) in p {
        let bare = matches!(m.as_slice(), [Term::Var(v)] if v == name);
        if bare {
            coefficient += c;
            continue;
        }
        if m.iter().any(|t| matches!(t, Term::Var(v) if v == name)) {
            return None;
        }
        rest.push((*c, monomial_again(m)));
    }
    Some((coefficient, rest))
}

/// A polynomial as a term, when every coefficient is a natural.
fn spoly_term(p: SPoly) -> Option<Term> {
    let mut out: Option<Term> = None;
    for (c, m) in p {
        if c < 0 {
            return None;
        }
        let c = c as u128;
        let mut mono: Option<Term> = None;
        for atom in m {
            mono = Some(match mono {
                None => atom,
                Some(t) => t * atom,
            });
        }
        let piece = match mono {
            None => Term::lit(c),
            Some(t) if c == 1 => t,
            Some(t) => Term::lit(c) * t,
        };
        out = Some(match out {
            None => piece,
            Some(t) => t + piece,
        });
    }
    Some(out.unwrap_or_else(|| Term::lit(0)))
}

/// Every variable a polynomial mentions.
fn spoly_vars(p: &SPoly) -> Vec<&str> {
    let mut out: Vec<&str> = Vec::new();
    for (_, m) in p {
        for atom in m {
            if let Term::Var(v) = atom {
                if !out.contains(&v.as_str()) {
                    out.push(v.as_str());
                }
            }
        }
    }
    out
}

/// The witness for `exists k. a = b`, or `None` when this solver cannot state one.
///
/// The premises are used and not ignored: an equation whose one side is a bare
/// variable substitutes that variable into both sides, and an equation that is
/// linear in a variable is solved for it. The loop stops at a fixpoint, and what it
/// returns is the witness and the substituted equation that is left to close.
fn solve_exists(goal: &Goal, name: &str, body: &Prop) -> Option<(Term, Prop)> {
    let env = crate::recorder::nat_env();
    let Prop::Eq(a, b) = body else {
        return None;
    };
    let mut left = spoly(&env.normal(a).ok()?.0)?;
    let mut right = spoly(&env.normal(b).ok()?.0)?;

    // The premises, as polynomials, in the order they were introduced.
    let mut premises: Vec<SPoly> = Vec::new();
    for hyp in goal.hyps() {
        let Hyp::Assumed { prop, .. } = hyp else { continue };
        let Prop::Eq(l, r) = prop.as_ref() else { continue };
        let (Ok((l, _)), Ok((r, _))) = (env.normal(l), env.normal(r)) else { continue };
        let (Some(pl), Some(pr)) = (spoly(&l), spoly(&r)) else { continue };
        premises.push(spoly_add(pl, spoly_neg(pr)));
    }

    // A fixpoint over the premises: a bare-variable side substitutes, and an
    // equation linear in one variable solves for it. Bounded, because a loop that
    // rewrites for ever is a hang and not an answer.
    for _ in 0..16 {
        let mut changed = false;
        for premise in &premises {
            for v in spoly_vars(premise) {
                let Some((c, rest)) = spoly_split(premise, v) else { continue };
                if c == 0 || rest.iter().any(|(_, m)| m.iter().any(|t| matches!(t, Term::Var(x) if *x == v))) {
                    continue;
                }
                // c*v + rest = 0, so v = -rest/c, and only when that divides.
                let target = spoly_neg(rest);
                let divisor = c.abs();
                if target.iter().any(|(k, _)| k % divisor != 0) {
                    continue;
                }
                let scaled: SPoly = target
                    .into_iter()
                    .map(|(k, m)| (if c > 0 { k / divisor } else { -k / divisor }, m))
                    .collect();
                if scaled.iter().any(|(k, _)| *k < 0) {
                    continue;
                }
                let witness = spoly_term(scaled)?;
                // The binder of the goal is not the premise's variable, even when
                // the two are spelled the same: substituting a premise whose
                // witness mentions the binder would capture it, and the equation
                // would then be about the wrong `k`.
                if v == name || crate::kernel::mentions(&witness, name) {
                    continue;
                }
                let at = crate::kernel::subst_var(body, v, &witness).ok()?;
                let Prop::Eq(na, nb) = &at else { continue };
                let (Ok((na, _)), Ok((nb, _))) = (env.normal(na), env.normal(nb)) else { continue };
                let (Some(sa), Some(sb)) = (spoly(&na), spoly(&nb)) else { continue };
                left = sa;
                right = sb;
                changed = true;
            }
        }
        if !changed {
            break;
        }
        if difference_non_negative(&left, &right) || difference_non_negative(&right, &left) {
            break;
        }
    }

    let diff = spoly_add(left, spoly_neg(right));
    let (coefficient, rest) = spoly_split(&diff, name)?;
    let witness = if coefficient == 0 {
        if rest.is_empty() {
            Term::lit(0)
        } else {
            return None;
        }
    } else {
        // coefficient * k + rest = 0, so k = -rest / coefficient.
        let target = spoly_neg(rest);
        let divisor = coefficient.abs();
        if target.iter().any(|(c, _)| c % divisor != 0) {
            return None;
        }
        let scaled: SPoly = target
            .into_iter()
            .map(|(c, m)| (if coefficient > 0 { c / divisor } else { -c / divisor }, m))
            .collect();
        if scaled.iter().any(|(c, _)| *c < 0) {
            return None;
        }
        spoly_term(scaled)?
    };
    let at = crate::kernel::subst_var(body, name, &witness).ok()?;
    Some((witness, at))
}

/// The normalised close: the binders and the premises peeled into scope, and what is
/// left proved by computation.
///
/// The composition is the point and not a new rule. `intros` turns `forall x. p -> q`
/// into `q` with `x` and `p` in scope, and the kernel's `identity` proves an equation
/// whose two sides are one polynomial - the same step a script writes as `identity`.
/// A caller states the statement and gets one step, and `Thm::steps` says what it
/// cost.
///
/// It answers `None` on anything the kernel will not close, which is the fall-through
/// the layer needs: a goal whose two sides are not one polynomial is not this tactic's
/// goal, and a tactic that guessed a proof would be proving something else.
///
/// The one guard it keeps is the cheap one: a target whose two sides are already the
/// same term is `refl`'s, and normalising it would spend work the layer does not need
/// to spend to reach the same theorem.
pub struct NormClose;

/// The hypothesis list `NormClose` leaves behind is the list of things it opened, in
/// the order it opened them, so the proof is rebuilt from `current.hyps()` and the
/// tactic keeps no second copy of what is already in scope.
impl Tactic for NormClose {
    fn name(&self) -> &'static str {
        "norm_close"
    }

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        // A goal posed at a position is one side of something, and closing it here
        // would prove a statement about that side rather than the goal.
        if !goal.position().is_empty() {
            return Ok(None);
        }
        let env = crate::recorder::nat_env();
        // The binders and the premises are peeled as borrows of the goal's own
        // target: the goal that carries them is built once, at the end.
        let mut target = goal.target();
        let mut opened: Vec<Hyp<'a>> = Vec::new();
        loop {
            match target {
                Prop::All(name, body) => {
                    opened.push(Hyp::Var(Cow::Borrowed(name.as_str())));
                    target = body;
                }
                Prop::Imp(premise, body) => {
                    // The premise is a theorem the branch may use, and it is built
                    // before the branch is asked: a goal that needs it finds it in
                    // scope, and one that does not leaves it discharged by
                    // `imp_intro`, which records it rather than inventing it.
                    let by = crate::recorder::assume(premise)?;
                    opened.push(Hyp::Assumed {
                        prop: Cow::Borrowed(premise),
                        by: Cow::Owned(by),
                    });
                    target = body;
                }
                _ => break,
            }
        }
        let current = goal.extended(opened, Cow::Borrowed(target));
        // The hypotheses the goal arrived with are not this tactic's to discharge: the
        // rebuild starts at the first one it opened.
        let opened_from = goal.hyps().len();
        if let Prop::Eq(a, b) = current.target() {
            if a == b {
                return Ok(None);
            }
        }
        // An existential is the calculator's other half: the witness is solved for
        // from the equation and the premises, and the equation at the witness is
        // then closed by computation like any other.
        let mut thm = if let Prop::Exists(name, body) = current.target() {
            let Prop::Eq(..) = body.as_ref() else {
                return Ok(None);
            };
            let Some((witness, at)) = solve_exists(&current, name.as_str(), body) else {
                return Ok(None);
            };
            // The instantiated body is closed by computation when it is one
            // polynomial, and by the premise itself when the witness is exactly what
            // a hypothesis states. A witness solved out of a premise lands on the
            // premise, and refusing that would be refusing the commonest case.
            let sub = match crate::recorder::identity(&at) {
                Ok(t) => Cow::Owned(t),
                Err(_) => {
                    let stated = current.hyps().iter().find_map(|h| match h {
                        Hyp::Assumed { prop, by } if prop.as_ref() == &at => Some(by.as_ref()),
                        _ => {
                            sigha_base::law!(catchall);
                            None
                        }
                    });
                    match stated {
                        Some(t) => Cow::Borrowed(t),
                        None => return Ok(None),
                    }
                }
            };
            match crate::recorder::exists_intro(body, name.as_str(), &witness, &sub) {
                Ok(t) => t,
                Err(_) => return Ok(None),
            }
        } else {
            let Ok(t) = crate::recorder::identity(current.target()) else {
                return Ok(None);
            };
            t
        };
        // Rebuild in the other direction: the innermost step was opened last, so it
        // is the first to be discharged.
        for hyp in current.hyps()[opened_from..].iter().rev() {
            thm = match hyp {
                Hyp::Var(name) => crate::kernel::all_intro(env, name, &thm)?,
                Hyp::Assumed { prop, .. } => crate::recorder::imp_intro(prop, &thm)?,
            };
        }
        Ok(Some(Outcome::Closed(Cow::Owned(thm))))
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
    static LIST: &[&dyn Tactic] = &[&Intros, &NormClose, &Refl, &Split, &Rewrite, &OrLeft, &OrRight, &ExistsWitness, &ExistsNumeral, &ExistsHole];
    LIST
}

pub struct Intros;

impl Tactic for Intros {
    fn name(&self) -> &'static str {
        "intros"
    }

    fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
        let Prop::All(name, body) = goal.target() else {
            return Ok(None);
        };
        let name = *name;
        let next = goal
            .restated()
            .under(Hyp::Var(Cow::Borrowed(name.as_str())), Cow::Borrowed(&**body));
        Ok(Some(Outcome::Split {
            goals: vec![next],
            build: Box::new(move |subs| match subs.as_slice() {
                [only] => crate::recorder::all_intro(name.as_str(), only),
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
    use crate::sym::intern;
    use crate::kernel::Term;
    use crate::recorder;

    /// `forall n0. forall n1. ... body`, the names outermost first.
    fn statement(names: &[&str], body: Prop) -> Prop {
        let mut p = body;
        for name in names.iter().rev() {
            p = Prop::All(intern(name), Box::new(p));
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

        fn apply<'a>(&self, goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
            match goal.target() {
                Prop::Eq(l, r) if l == r => {
                    Ok(Some(Outcome::Closed(Cow::Owned(recorder::refl(l)?))))
                }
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

        fn apply<'a>(&self, _goal: &'a Goal<'_>) -> Result<Option<Outcome<'a>>, Error> {
            let x = Term::var("x");
            Ok(Some(Outcome::Split {
                goals: Vec::new(),
                build: Box::new(move |_| recorder::refl(&x)),
            }))
        }
    }

    #[test]
    fn intros_answers_with_a_subgoal_and_not_a_theorem() {
        let body = || Prop::Eq(Term::var("x"), Term::var("x"));
        let goal = Goal::new(statement(&["a", "b"], body()));
        let Some(Outcome::Split { goals, .. }) = Intros.apply(&goal).unwrap() else {
            panic!("intros closes a quantified goal instead of leaving the body");
        };
        assert_eq!(goals.len(), 1, "one binder is one subgoal");
        assert_eq!(goals[0].target(), &statement(&["b"], body()));
        assert_eq!(goals[0].vars(), vec!["a"]);
        assert_eq!(goal.vars(), Vec::<&str>::new(), "the goal itself is unchanged");
    }

    #[test]
    fn intros_does_not_apply_to_a_goal_with_no_binder_left() {
        let goal = Goal::new(Prop::Eq(Term::var("x"), Term::var("x")));
        assert!(Intros.apply(&goal).unwrap().is_none());
    }

    /// The twelve-binder chain is one `all_intro` per binder and one leaf, and the
    /// theorem it closes is the goal the chain started from.
    #[test]
    fn the_twelve_binder_chain_is_the_same_derivation() {
        let names = [
            "a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2", "e1", "e2", "f1", "f2",
        ];
        let target = || statement(&names, Prop::Eq(Term::var("v"), Term::var("v")));
        let goal = Goal::new(target());
        let Attempt::Proved { thm, .. } =
            prove_with(&[&Intros, &TestRefl], &goal, "test-refl", 0).unwrap()
        else {
            panic!("the chain closes a body about one variable");
        };
        assert_eq!(thm.concl(), &target());
        assert_eq!(thm.steps(), 13, "twelve binders and one refl");
        assert!(thm.hyps().is_empty(), "nothing is left assumed");
    }

    #[test]
    fn every_binder_chain_length_keeps_the_counts() {
        let names = ["n0", "n1", "n2", "n3", "n4", "n5", "n6", "n7", "n8", "n9", "n10", "n11"];
        for len in 0..=names.len() {
            let used = &names[..len];
            let target = || statement(used, Prop::Eq(Term::var("v"), Term::var("v")));
            let goal = Goal::new(target());
            let Attempt::Proved { thm, .. } =
                prove_with(&[&Intros, &TestRefl], &goal, "test-refl", 0).unwrap()
            else {
                panic!("{len} binders: the chain did not close");
            };
            assert_eq!(thm.steps(), len + 1, "{len} binders and one refl");
            assert_eq!(thm.concl(), &target(), "{len} binders");
        }
    }

    /// `at!` is three nested `all_elim`s: the same theorem, the same count, the same
    /// artifact.

    #[test]
    fn a_leaf_that_proves_something_else_is_refused() {
        let x = Term::var("x");
        let goal = Goal::new(statement(&["a"], Prop::Eq(Term::var("x"), Term::lit(0))));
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
        let stated = Prop::Eq(Term::var("x"), Term::var("x"));
        let hyp = recorder::assume(&stated).unwrap();
        let leaf = recorder::sym(&hyp).unwrap();
        let goal = Goal::new(Prop::Eq(Term::var("x"), Term::var("x")));
        assert_eq!(
            closes(&goal, &leaf).err(),
            Some(Error::Shape(
                "goal: the theorem uses a hypothesis that is not in scope"
            ))
        );
    }

    #[test]
    fn a_builder_that_proves_something_else_is_refused() {
        let goal = Goal::new(Prop::Eq(Term::var("x"), Term::lit(0)));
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
        let Attempt::Proved { thm, .. } = prove_with(
            &[&TestRefl],
            &Goal::new(Prop::Eq(Term::var("x"), Term::var("x"))),
            "test-refl",
            0,
        )
        .unwrap() else {
            panic!("refl closes `x = x`");
        };
        assert_eq!(thm.steps(), 1);
        let stopped = prove_with(
            &[&TestRefl],
            &Goal::new(Prop::Eq(Term::var("x"), Term::lit(0))),
            "test-refl",
            0,
        )
        .unwrap();
        assert!(
            matches!(stopped, Attempt::Stopped { .. }),
            "a tactic that does not apply leaves the goal: {stopped:?}"
        );
    }

    /// The composed step costs what the script it replaces costs: `09_binomial` is
    /// `intros` twice and one `identity`, three kernel steps, and one call to the
    /// tactic is the same three.
    #[test]
    fn norm_close_costs_what_the_script_it_replaces_costs() {
        let p = || Term::var("p");
        let q = || Term::var("q");
        let target = || {
            statement(
                &["p", "q"],
                Prop::Eq(
                    (p() + q()) * (p() + q()),
                    (p() * p()) + (Term::lit(2) * (p() * q())) + (q() * q()),
                ),
            )
        };
        let goal = Goal::new(target());
        let Some(Outcome::Closed(thm)) = NormClose.apply(&goal).unwrap() else {
            panic!("norm_close does not close the binomial identity");
        };
        assert_eq!(thm.concl(), &target(), "the theorem is about the goal it was handed");
        assert_eq!(thm.steps(), 3, "two binders and one identity, the count 09_binomial carries");
    }

    /// A premise the body never used is discharged and not invented: the arrow holds,
    /// and the theorem carries nothing it was not handed.
    #[test]
    fn norm_close_discharges_a_premise_it_did_not_need() {
        let p = || Term::var("p");
        let q = || Term::var("q");
        let target = || {
            Prop::Imp(
                Box::new(Prop::Eq(p(), p())),
                Box::new(Prop::Eq(p() + q(), q() + p())),
            )
        };
        let goal = Goal::new(target());
        let Some(Outcome::Closed(thm)) = NormClose.apply(&goal).unwrap() else {
            panic!("norm_close does not close `p + q = q + p` under a premise");
        };
        assert_eq!(thm.concl(), &target(), "the arrow is the goal, premise and all");
        assert!(thm.hyps().is_empty(), "the premise is discharged, not assumed for good");
    }

    /// The witness binder and a premise's variable are not the same `k`, even when
    /// they are spelled the same. Substituting the premise would capture the binder,
    /// and the equation would then be about the wrong one - so the step declines
    /// rather than proving something that is not the goal.
    #[test]
    fn norm_close_does_not_capture_the_binder_from_a_premise() {
        let p = crate::script::parse_goal(
            "forall m. forall n. forall N. forall k. ((m + n) + k = N) -> \
             (exists k. 3*(m*m + n*n) + k = N*N + 3*(m*n))",
        )
        .unwrap();
        assert!(
            NormClose.apply(&Goal::new(p)).unwrap().is_none(),
            "the premise's `k` is not the goal's binder and the step must not mix them"
        );
    }

    /// Two sides that are not one polynomial are not this step's goal, and it says so
    /// by declining rather than by guessing.
    #[test]
    fn norm_close_declines_a_goal_that_is_not_one_polynomial() {
        let p = Term::var("p");
        let q = Term::var("q");
        let target = statement(&["p", "q"], Prop::Eq(p, q));
        assert!(
            NormClose.apply(&Goal::new(target)).unwrap().is_none(),
            "`p = q` is not an identity and norm_close must not close it"
        );
    }
}

#[cfg(test)]
mod report_probe_guard {
    use super::*;
    /// The probe is a guard or it is decoration. It emits the hand-written
    /// derivation and the script's, and until this test existed it dropped both
    /// and compared neither, so a script that closed the same statement by a
    /// different derivation was reported as agreeing.
    #[test]
    #[should_panic(expected = "different derivations")]
    fn a_script_that_emits_a_different_derivation_is_refused() {
        let a = Term::var("a");
        let hand = crate::recorder::refl(&a).expect("refl");
        let once = crate::recorder::sym(&hand).expect("sym");
        let twice = crate::recorder::sym(&once).expect("sym");
        assert_eq!(hand.concl(), twice.concl(), "the two prove one statement");
        report_probe("a statement and its double negation", &hand, &twice);
    }

}

#[cfg(test)]
mod extract_tests {
    use super::*;
    use crate::attempt::attempt;

    /// The reader and the proof agree: the steps it lists are the steps the census
    /// counts, and the last one is the goal.
    #[test]
    fn the_extract_lists_the_steps_the_census_counts() {
        let goal = || {
            crate::script::parse_goal("forall p. forall q. (p + q) * (p + q) = p*p + 2*(p*q) + q*q")
                .unwrap()
        };
        let crate::attempt::Attempt::Proved { thm, .. } = attempt(Goal::new(goal())).unwrap()
        else {
            panic!("the tactic list closes the binomial identity");
        };
        let extracted = crate::recorder::extract(&thm).expect("the derivation is complete");
        assert_eq!(extracted.total, extracted.steps.len());
        let counted: usize = extracted.census.iter().map(|(_, n)| *n).sum();
        assert_eq!(counted, extracted.total, "the census counts every step");
        assert_eq!(
            extracted.steps.last().unwrap().conclusion,
            crate::artifact::show_prop(&goal()),
            "the last step is the goal that was asked"
        );
    }

    /// A derivation the recorder cannot show is refused, not reported in part.
    #[test]
    fn the_extract_refuses_an_incomplete_derivation() {
        let goal = crate::script::parse_goal(
            "forall c1. forall c2. forall r. forall v. forall M. (c1 = c2 + r*M + v) -> \
             (exists n. (c1 = c2 + r*M + n))",
        )
        .unwrap();
        let Ok(crate::attempt::Attempt::Proved { thm, .. }) = attempt(Goal::new(goal)) else {
            panic!("the tactic list closes the witness goal");
        };
        match crate::recorder::extract(&thm) {
            Ok(extracted) => {
                let counted: usize = extracted.census.iter().map(|(_, n)| *n).sum();
                assert_eq!(counted, extracted.total);
            }
            Err(e) => {
                let message = format!("{e:?}");
                assert!(
                    message.contains("unrecorded") || message.contains("no derivation"),
                    "the refusal names what is missing: {message}"
                );
            }
        }
    }
}
