//! Phase A source syntax: public AST, parser, source spans, and diagnostics.
//!
//! This module deliberately does not elaborate terms or construct theorems.
//! It accepts the surface grammar and returns syntax only.

use std::borrow::Cow;
use std::fmt;

pub const FORMAT_VERSION: u16 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub column: usize,
}

impl Span {
    fn point(start: usize, line: usize, column: usize) -> Span {
        Span { start, end: start, line, column }
    }

    fn to(self, end: usize) -> Span {
        Span { start: self.start, end, line: self.line, column: self.column }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    /// A diagnostic's text: written at the point it is raised, so a fixed message
    /// borrows the literal it was written as and only a formatted one is built.
    pub message: Cow<'static, str>,
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.span.line, self.span.column, self.message)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub version: u16,
    pub declarations: Vec<Declaration>,
}

/// The encoder is `#[cfg(test)]` on purpose: nothing in the library calls it, and it
/// was removed once already for being a function nothing called. What it is for is the
/// tests that pin the parser and the writer to the same grammar - a field the parser
/// reads and the writer forgets is a failing test. The moment a real caller needs it,
/// the gate comes off; until then it is a test fixture that lives beside what it tests.
#[cfg(test)]
impl Module {
    /// Serialize the syntax tree to its canonical versioned source form.
    ///
    /// This preserves source syntax, not source locations or proof validity. Every
    /// field the parser reads is written back, so a field added to the grammar and
    /// forgotten here is a failing test rather than a silently dropped line.
    pub fn encode(&self) -> Result<String, Diagnostic> {
        if self.version != FORMAT_VERSION {
            return Err(Diagnostic {
                span: Span::point(0, 1, 1),
                message: Cow::Owned(format!(
                    "cannot encode source version {}; this build writes version {}",
                    self.version, FORMAT_VERSION
                )),
            });
        }
        let mut out = format!("burhan {}\n", self.version);
        for (index, declaration) in self.declarations.iter().enumerate() {
            if index > 0 {
                out.push('\n');
            }
            out.push_str(&encode_declaration(declaration)?);
            out.push('\n');
        }
        Ok(out)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclarationKind {
    Theorem,
    Example,
    Definition,
    /// A declared inductive type: constructors and their arguments, no proof.
    Inductive,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub names: Vec<String>,
    pub type_name: Option<String>,
    pub span: Span,
}

/// One constructor of an `inductive` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constructor {
    pub name: String,
    /// The argument types, written as one arrow chain ending in the type itself.
    pub ty: Term,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    pub kind: DeclarationKind,
    pub name: Option<String>,
    pub binders: Vec<Binder>,
    pub type_expr: Option<Term>,
    /// The constructors, for an `inductive` declaration; empty otherwise.
    pub ctors: Vec<Constructor>,
    pub proof: Proof,
    pub span: Span,
}

/// One arm of a `match`: a constructor, the names it binds, and the body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchCase {
    pub ctor: String,
    pub binders: Vec<String>,
    pub body: Term,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    NatLit(u128),
    Ident(String),
    /// `-a`, and the second half of `a - b`, which is `Add(a, Neg(b))`.
    ///
    /// The sign is a term and not a numeral: `-3` is `Neg(3)` and `3` is still a
    /// numeral, so `Lit` never carries a sign. The kernel's `Term` has the same
    /// node, and `poly_of` is what makes the sign mean something to a proof.
    Neg(Box<Term>),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    /// `a ^ b`. A power is a relation in the kernel - `Pow(a, b, c)` is
    /// `a ^ b = c` - so a `Pow` is only meaningful on one side of an `=`, and the
    /// prover refuses it anywhere else.
    Pow(Box<Term>, Box<Term>),
    /// `S(a)`, the successor. The kernel has no function symbol for it, so this
    /// is the only way a source file writes one.
    Succ(Box<Term>),
    Eq(Box<Term>, Box<Term>),
    Arrow(Box<Term>, Box<Term>),
    And(Box<Term>, Box<Term>),
    /// `a <= b (witness k)`: the existential `exists k. a + k = b`. The witness
    /// is the term that introduces it where a proof proves one, and it is read
    /// with the inequality rather than dropped.
    Le(Box<Term>, Box<Term>, Box<Term>),
    /// `p \/ q`: the kernel's `Or`.
    Or(Box<Term>, Box<Term>),
    /// `exists x. p`: the kernel's `Exists`, which `exists_intro` and
    /// `exists_elim` are the two directions of.
    Exists(String, Box<Term>),
    /// `forall x. p`: the kernel's `All`, which `all_intro` and `all_elim` are the
    /// two directions of.
    ///
    /// The goal line has always accepted a leading `forall` (`script.rs` strips the
    /// prefixes before the parser sees them), but a proposition in a TERM position
    /// could not carry one, so a universally quantified premise could not be
    /// written: `(forall m. m = m) -> False` refused with `missing )`. This is the
    /// same body syntax a definition's body already uses.
    All(String, Box<Term>),
    /// `a - b = c - d`: the kernel's `ZEq(a, b, c, d)`, which is `a + d = c + b`.
    /// The pair is display: the equation between naturals is the whole meaning,
    /// and `z_intro`/`z_elim` are its two directions.
    ZEq(Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    /// `\\x. b`: a binder, the layer's node.
    ///
    /// The surface has one sort of term and no function type, so a binder is
    /// written where a term is written and read as the kernel's `Lam`. It is the
    /// node a quotient's eliminator has to be given, and nothing else in the
    /// surface builds one: no rule of the twenty-four reads it.
    Lam(String, Box<Term>),
    /// `match x with | c(a, b) => ...`: the one case form. It eliminates a value
    /// of a declared inductive type, and the elaborator turns it into a
    /// `data::Fn`, which is where the recursion is checked by construction.
    Match(Box<Term>, Vec<MatchCase>),
    /// `f(a, b)`: a name applied to arguments.
    ///
    /// The parser does not know what a name means. `f` may be a definition the
    /// file wrote, and it may be nothing at all; the elaborator is what tells
    /// them apart, because the meaning of a name is a fact about the file and
    /// not about its syntax.
    App(Box<Term>, Vec<Term>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    Term(Term),
    Tactics(Vec<Tactic>),
    /// No proof: an `inductive` declaration states constructors, and the checker
    /// that reads them is the data environment, not a tactic script.
    None,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tactic {
    /// `intro` and `intro <name>`: the kernel's `all_intro` at the goal's binder,
    /// at a name the script chooses or at the one the statement gave.
    Intro(Option<String>),
    /// `intros`: `intro` until the goal has no binder left to open.
    Intros,
    /// `rfl`: close a goal whose two sides are the same term, by reflexivity.
    Rfl,
    /// `left`: prove a disjunction goal by its left side.
    Left,
    /// `right`: prove a disjunction goal by its right side.
    Right,
    /// `assumption`: close the goal with a hypothesis that is already it.
    Assumption,
    /// `identity`: close a goal whose two sides are one polynomial in the
    /// environment's `add` and `mul`. The kernel's own computational rule, and
    /// the one the migrated theorems are written with.
    Identity,
    /// `succ_congr`: close `S a = S b` from a hypothesis `a = b`.
    ///
    /// The kernel has carried the rule - it is the sole member of `ARITHMETIC` -
    /// and no script could reach it: `S x = S y` from `x = y` is not a polynomial
    /// identity, so `identity` cannot take it, and no other word put the successor
    /// on. The first proof that needed it is the bridge from a box premise
    /// `S(u) + a = S(k)` to the covering's `S(u) <= S(S(k))`, which is `S(u) + S(a)
    /// = S(S(k))`: `norm` turns the goal's left side into `S(S(u) + a)` and this
    /// step takes the successor of the hypothesis.
    SuccCongr,
    /// `quot_sound <relation>`: the layer's first rule, `quot(a) = quot(b)` from
    /// `r(a, b)`.
    ///
    /// It refuses unless the environment switched the layer on, and no entry in
    /// the library does: a script that writes this word in the tree's environment
    /// is told the layer is off, by name.
    QuotSound(String),
    /// `quot_lift <relation>`: the layer's second rule, `lift(f, x) = lift(f, y)`
    /// at the two classes from the respect statement for `f`.
    QuotLift(String),
    /// `quot_lift_compute`: the layer's third rule, `lift(f, quot(a)) = f(a)`.
    ///
    /// The computation rule: without it a proof can say two lifts are equal and
    /// never what a lift is.
    QuotLiftCompute,
    /// `no_confusion`: close a `False` goal from a hypothesis that is an equation
    /// between two different constructors, reducing both sides first.
    ///
    /// The step the refutations needed: `false_elim` spends a `False` and nothing
    /// made one, so `8 = 9 -> False` could be stated and not closed. The sides are
    /// reduced before the heads are read, because `2 ^ 0 = 2` is not two
    /// constructor terms until `2 ^ 0` is one.
    ///
    /// `SAME-CONSTRUCTOR` IS THE WORD `peel` AND NOT A REFUSAL. `nat_no_confusion`
    /// reads a numeral as a successor chain - `constructor_head` unfolds `lit n` one
    /// level per read, so `S(x) = 3` has two `S` heads - and the same rule that makes
    /// `False` from two different heads makes `x = 2` from two equal ones. The tactic
    /// only closes a goal when the rule reached `False`, so it refuses there and names
    /// the same-constructor reading in the message. That message is a direction: the
    /// hypothesis is a peel, and `peel` puts `x = 2` in the frame. Read as a refusal
    /// it cost a night of chasing a kernel that was doing the right thing.
    NoConfusion(Option<crate::kernel::Prop>),
    /// `peel` and `peel (<statement>)`: the other half of `no_confusion`, as a word
    /// that keeps what it derives.
    ///
    /// `no_confusion` reads an equation between constructor terms and makes a `False`.
    /// The same rule also reads `S(a) = S(b)` and concludes `a = b`, and that half was
    /// in the kernel with no word to ask for it: the step above finds it, cannot name
    /// it, and refuses. `peel` is the word. It peels every level it can - `S(S(a)) =
    /// S(S(b))` is `a = b` in one step - and puts the equation it reaches in the frame.
    ///
    /// It refuses the two shapes that are not an injection: an equation whose sides are
    /// not both constructor terms (`a + b = b + a` is true and is not two constructors,
    /// and a rule that read the shapes would conclude a falsehood from it), and an
    /// equation the rule turns into `False` (`S(a) = 0` is a contradiction, and
    /// `no_confusion` is the word for that).
    Peel(Option<crate::kernel::Prop>),
    /// `divmod a k`: the kernel rule at two numerals.
    DivMod(Term, Term),
    /// `le_intro a b k`: the kernel rule at two sides and a witness.
    LeIntro(Term, Term, Term),
    /// `le_elim x`: the order's eliminator at a fresh variable.
    LeElim(String),
    /// `trans`: close an equation goal by chaining two hypotheses, in either
    /// orientation.
    ///
    /// The combinator `rewrite` cannot stand in for: rewriting spends a
    /// hypothesis on the goal's terms, and this joins two hypotheses at a middle
    /// term neither of them mentions in the goal.
    Trans,
    /// `rewrite`: rewrite the goal with the last hypothesis, which is an equation.
    Rewrite,
    /// `rewrite <a> = <b>`: the same step with the hypothesis written down.
    ///
    /// A frame's hypotheses carry no names in this interpreter, so the step names
    /// one by the equation it states - `rewrite n = q*(k0 + 1) + r` - and the
    /// hypothesis the frame holds for that equation is the one spent. An index
    /// would count from the newest and break when a hypothesis is added in front
    /// of it; the tree's rule is that a script says what it does.
    RewriteOn(Term, Term),
    /// `rewrite left <a> = <b>` and `rewrite right <a> = <b>`: the same step, on one
    /// side of the goal.
    ///
    /// It picks a side and adds no power. Without it a goal that carries the part on
    /// both sides has no way to say which occurrence is meant: the step takes the
    /// left side first, and once it has put the other side of the hypothesis there,
    /// the next step matches that and undoes it. Two consecutive steps that undo each
    /// other look like a rewrite that is not converging, and the assembled bound
    /// needed `D` inside `6*(D*D)` on the right while the left carried it too.
    RewriteOnSide(bool, Term, Term),
    /// `subst`: substitute in EVERY occurrence at once, from the last hypothesis,
    /// which is an equation.
    ///
    /// `rewrite` is not this step. It reaches one occurrence per side per step, and
    /// its polynomial fallback tries the reverse orientation first, so two
    /// consecutive steps can undo each other: substituting `a := b + j` across a goal
    /// that mentions `a` three times does not converge, and the two sides end up one
    /// term apart. Measured on `b + j = a -> 3*(a*a + b*b) <= 3*(a*a) + 3*(a*b)`:
    /// four rewrites, no closure.
    ///
    /// This is substitution of equals and nothing wider. Every occurrence of the
    /// equation's left side becomes its right side, on both sides of the goal, in the
    /// forward direction only - the reverse orientation is never tried, which is what
    /// keeps a step from spending itself backwards.
    Subst,
    /// `subst <a> = <b>`: the same step with the equation written down, the way
    /// `rewrite <a> = <b>` names its hypothesis.
    SubstOn(Term, Term),
    /// `subst_in <a> = <b>`: the equation spent on the frame and on the goal at
    /// once - every occurrence of `a` in every hypothesis and in the goal becomes
    /// `b`, in one step.
    ///
    /// `subst` reaches the goal only, so a script that decides a variable from a
    /// hypothesis has to spend the value twice: once with `rewrite_in` per
    /// occurrence, and once on the goal. Measured on `circle_radius_five`, where
    /// each refuted leaf paid four `rewrite_in` steps: this step is that leaf in
    /// one line. The direction is the one the frame states; the reverse is checked
    /// only to say which side is which, and the step never runs backwards.
    SubstIn(Term, Term),
    /// `exists <witness>`: an `Exists` goal, proved by its body at that term.
    ///
    /// The step is `exists_intro` and nothing more: the witness is written in the
    /// step, the goal after it is the body with the bound name replaced, and no
    /// term is guessed. A script that cannot say which term makes the claim true
    /// cannot make the claim.
    Exists(Term),
    /// `obtain <fresh>`: open the last hypothesis, which is an existential, and
    /// carry on under its body at a fresh name.
    ///
    /// The step is `exists_elim`, and it is the only way an assumption like
    /// `a + b <= N` can be used at all: an inequality is an existential, so
    /// without this the assumption is a hypothesis nothing can reach into.
    ///
    /// ONE EXISTENTIAL PER STEP, AND ONLY THE LAST: a frame that has just been
    /// opened is headed by an equation, so a second `obtain` refuses with `the last
    /// hypothesis is not an existential` even when an unopened existential sits
    /// below it. A statement with two existential premises is written with the
    /// introductions interleaved - `intro`, `obtain`, `intro`, `obtain` - and not
    /// with `intros` first, which opens every premise and leaves the second
    /// existential unreachable.
    Obtain(String),
    /// `obtain <fresh> first`: open the first hypothesis in the frame, which must
    /// be an existential, not the last.
    ///
    /// `obtain` alone takes the last hypothesis, which is where `intros` leaves the
    /// premise it opened. A statement with two existential premises - transitivity
    /// of `<=` is the one that asked - leaves the first one behind the second, and
    /// without this word it can never be opened: a script cannot state its own
    /// order, and a goal's premise order is the statement's, not the prover's.
    ///
    /// THE WORD READS A POSITION AND NOT A SEARCH: it wants the first hypothesis
    /// itself to be the existential, and a frame whose first hypothesis is an arrow
    /// refuses with `the first hypothesis is not an existential`. A statement with
    /// two existential premises and an arrow in front of them is reached by
    /// interleaving the introductions instead - `intro`, `obtain`, `intro`,
    /// `obtain` - which is the only order the two words give: `intros` opens every
    /// premise at once and leaves nothing for the second `obtain` to take.
    ObtainFirst(String),
    /// `exact_law <name>`: close the goal by citing a library entry.
    ///
    /// The entry's statement has to be the goal at a substitution of the entry's own
    /// binders, exactly and not approximately: the substitution is read off the goal
    /// and the instance the kernel builds is compared to the goal again, so a
    /// citation that would land on a different statement refuses with both statements
    /// in the error rather than closing something else. This is the word that makes
    /// the library usable at all - without it every proof re-derived what the entry
    /// beside it already proves, and no script could spend a law.
    Cite(String),
    /// `cite <name>`: put a library entry's statement into the frame as the newest
    /// hypothesis.
    ///
    /// `exact_law` spends an entry on the goal and closes it; this spends an entry
    /// on the *frame*, so the steps after it can do what `intros` lets them do with
    /// a premise: `all_elim` instantiates it, `cases` splits it, `obtain` opens it.
    /// The entry has to be a law - a theorem with nothing assumed - and it is run
    /// through the same interpreter, so what goes into the frame is a statement the
    /// kernel already proved. The step costs one rule and no binder, the same count
    /// `exact_law` costs, because the entry keeps its own number where it lives.
    CiteInto(String),
    /// `have <name> : <statement>` with a script under it: prove the statement
    /// with that script and put it in the frame under the name.
    ///
    /// `cite` spends a library entry on the frame; this spends a proof written
    /// where it is used. The nested script is read as its own list of steps and run
    /// against the statement as its goal, with nothing assumed, and the statement
    /// it proves goes into the frame as the newest hypothesis - so the steps after
    /// it can `all_elim` it, `cases` it, or `imp_elim` against it, which is what a
    /// premise the goal needs but no entry states has always lacked.
    Have { name: String, statement: crate::kernel::Prop, steps: Vec<Tactic> },
    /// `false_elim`: close the goal from a hypothesis that is `false`.
    ///
    /// One of the seven rules the checker applies that the language had no word
    /// for. The step is the rule and nothing more: it needs `false` among the
    /// hypotheses and it does not look for a witness, because there is none.
    FalseElim,
    /// `imp_elim`: close the goal from a hypothesis that is an arrow into it and a
    /// hypothesis that states the arrow's premise.
    ///
    /// The second of the seven, and linear like the first: it closes the goal
    /// rather than opening a second one. The arrow is the one whose consequent is
    /// the goal, and the premise has to be a hypothesis already, because the step
    /// has no way to prove one.
    ///
    /// `imp_elim` spends the newest arrow into the goal, and `imp_elim (<statement>)`
    /// spends the one that IS that statement: two arrows into the same goal differ
    /// only by their premises, and the frame is positional, so the newest is a guess.
    ///
    /// THE GUESS IS WHAT FAILS, AND IT FAILS AS A MISSING PREMISE: with
    /// `d = S(0) -> False` and `d = S(S(0)) -> False` both in the frame and
    /// `d = S(0)` proved, the bare word takes the newest arrow, looks for its
    /// premise, and refuses with `no hypothesis states the arrow's premise` even
    /// though the other arrow's premise is right there. Either write the statement,
    /// or order the premises in the entry so the arrow the branch means is the last
    /// one introduced.
    ImpElim(Option<crate::kernel::Prop>),
    /// `all_elim <term>`: instantiate the newest hypothesis that is a universal at
    /// that term, and keep the instance as the newest hypothesis.
    ///
    /// The step is the kernel's `all_elim` and nothing else: the hypothesis is
    /// assumed, applied at the term the script wrote, and the instance is handed to
    /// the steps that follow with the universal discharged underneath, so the
    /// theorem the script builds assumes the universal and not the instance. No
    /// term is guessed and no hypothesis is picked by shape beyond "the newest one
    /// that is a `forall`" - a frame's hypotheses carry no names, and that is the
    /// one place a universal arrives: `induction` builds `all m. m < n -> p m` and
    /// puts it in the frame, and without this word nothing could spend it.
    /// `all_elim <term>` spends the newest universal in the frame, and
    /// `all_elim (<statement>) <term>` spends the one that is that statement: the
    /// frame is positional, and a branch that assumed two universals has no other
    /// way to say which one it means. Same handle `carry` takes.
    AllElim(Term, Option<crate::kernel::Prop>),
    /// `elim`: close the goal from the one hypothesis that reaches it.
    ///
    /// The two words above are halves of one operation. `all_elim` peels a `forall`
    /// into the frame and `imp_elim` spends an arrow whose consequent is the goal; a
    /// hypothesis `forall x. A x -> B x` needs both, in that order, and neither word
    /// does the pair - which is why a proof writes them one after the other and the
    /// frame carries the instance between them. This word peels the hypothesis down
    /// to the goal in one step: every binder instantiated, every premise taken from
    /// the frame, the result compared to the goal. It is the same walk `exact_law`
    /// does with a library entry, on a hypothesis instead of an entry.
    ///
    /// It is directed by the GOAL and not by position. It spends the newest
    /// hypothesis that reaches the goal, and `elim (<statement>)` spends the one that
    /// IS that statement: the frame is positional and carries no names, so the same
    /// handle `carry` and `imp_elim` take is the one here. A word that took the newest
    /// hypothesis and peeled it whether or not it landed would be `all_elim` with a
    /// search hidden inside it, and a step whose subject is decided by the frame's
    /// order is the failure `all_elim` already has.
    ///
    /// What it does NOT do: it does not choose a term the goal leaves free. A law
    /// whose premise mentions a binder the goal never names needs that term written,
    /// and `elim` refuses rather than guessing one - `all_elim <term>` is the word for
    /// that case, and it is why both words stay.
    Elim(Vec<Term>, Option<crate::kernel::Prop>),
    /// `norm`: rewrite the goal and the frame with the definitions the kernel
    /// already has, once each, and stop.
    ///
    /// It adds no rule and it decides nothing: every equation it uses is a
    /// definitional one the kernel accepts by `identity` - `S(a) + 0 = S(a)`,
    /// `pow(2, 3) = 8` - so the step is only choosing where to apply a definition
    /// that is already true. A rewrite that would need a hypothesis rather than a
    /// definition is not done here, and neither is one under a binder: a
    /// hypothesis that is not an equation is left alone, and so is a goal that is
    /// not an equation.
    ///
    /// What it does to the frame: an equation whose sides reduce differently is
    /// added again in reduced form. The original stays, because the frame is what
    /// the steps before it built and this step does not get to take one away; the
    /// reduced form is what `assumption`, `rewrite` and `trans` can then reach.
    ///
    /// What it does to the goal: an equation goal is replaced by its reduced form,
    /// and the proof of the reduced goal is carried back to the goal the script
    /// stated by `subst_eq` along the two definitional equations, so the theorem
    /// this step hands up is a proof of the goal that was there before it.
    Norm,
    /// `symmetry`: every equation hypothesis gets its reverse beside it, so the
    /// one-directional `rewrite` can spend an equation whichever way it was
    /// written.
    ///
    /// No rule is added. The kernel's `sym` proves each reversed copy and the step
    /// only chooses where to apply it, so the trusted count does not move. It is
    /// deliberately not a two-way `rewrite`: a rewrite that could fire in either
    /// direction would make step counts ambiguous, and the reversal is visible in
    /// the frame instead.
    /// `symmetry (<statement>)`: reverse only the equation that IS that statement.
    ///
    /// The bare step reverses every equation in the frame, which is a frame the steps
    /// below then have to read past; the named one reverses the single equation the
    /// proof is about. Same handle `carry`, `no_confusion` and `imp_elim` take.
    Symmetry(Option<crate::kernel::Prop>),
    /// `and_left` and `and_right`: open the newest hypothesis that is a conjunction
    /// and put that conjunct in the frame.
    ///
    /// Written with a statement, the hypothesis opened is the newest conjunction
    /// that IS that statement: the frame is positional and has no names, so a
    /// statement is the handle the surface uses, the way `assumption` finds a
    /// hypothesis by the goal and `rewrite_in` finds one by its equation. The word
    /// alone keeps the step it always was.
    ///
    /// The rules are `and_elim_left` and `and_elim_right`, which the kernel has had
    /// all along and no word reached: a script could build a conjunction with
    /// `and_intro` and could not take one apart, so a proof that arrived at a
    /// conjunction was stuck. Nothing is added here - the step spends a trusted rule
    /// and the conjunct goes into the frame beside the conjunction, the way `cite`
    /// puts a law there.
    AndLeft(Option<crate::kernel::Prop>),
    /// `and_right`: the right half of the same step - the second conjunct of the
    /// newest conjunction hypothesis goes into the frame, where `and_left` puts the
    /// first.
    AndRight(Option<crate::kernel::Prop>),
    /// `rewrite_in <a> = <b>`: rewrite a HYPOTHESIS with an equation from the frame.
    ///
    /// `rewrite` touches the goal, and a proof whose equation is a premise cannot
    /// use it: after `intros` the goal is what the premise implies, so there is no
    /// equation in the goal to rewrite. This step takes the equation, finds the
    /// newest hypothesis that contains one of its sides as an exact subterm, and
    /// puts the rewritten hypothesis in the frame beside the original.
    ///
    /// The substitution is `subst_eq` applied to a hypothesis instead of the goal,
    /// so no rule is added and the trusted count does not move. The occurrence has
    /// to be exact - the same discipline `rewrite` follows on a product - so an
    /// equation about `a + something` does not rewrite the factor `a`.
    RewriteIn(Term, Term),
    /// `lt_dec <a> <b>`: put `a < b \/ not (a < b)` into the frame as the newest
    /// hypothesis.
    ///
    /// The one place the surface can decide an order. `a < b` is
    /// `exists k. a + S k = b`, and the kernel's `nat_lt_dec` hands back the
    /// disjunction as a theorem, so this step is `cite` with a law the kernel
    /// proves rather than one the library states. Everything after it is the
    /// ordinary machinery: `or_elim` splits it, `obtain` opens the branch that
    /// holds a witness, and the other branch is the negation, an arrow into
    /// `false`.
    ///
    /// It decides `lt` and nothing wider. There is no `classical` here: the
    /// statement is a theorem of the naturals, so the step cannot conclude
    /// anything a proof of the naturals could not, and it is not a decision on any
    /// other order in the environment.
    LtDec(Term, Term),
    /// `and_intro`: a conjunction goal becomes two goals, left first.
    ///
    /// The first word that needs a second goal. `intros` and `exists` change the
    /// goal and the script carries on with the new one; this one has to remember
    /// the right conjunct, and the interpreter's stack is what remembers it. Both
    /// branches see the same hypotheses, so this word cannot show a hypothesis
    /// leak - `or_elim` is the one that can.
    AndIntro,
    /// `or_elim`: the goal is proved once from each side of a disjunction
    /// hypothesis, and each branch sees only its own side.
    ///
    /// The word where a hypothesis leak would show: the left branch assumes `p` and
    /// the right branch assumes `q`, and a right branch that could still see `p`
    /// would close a goal it has no right to close. The branch hypotheses travel in
    /// the frame's split for exactly that reason.
    OrElim(Option<String>),
    /// `carry`: keep the first hypothesis in the proof without using it.
    ///
    /// A step that assumes a hypothesis and never spends it cannot discharge it:
    /// `imp_intro` wants the premise to hold it. In Rust the idiom is `and_intro`
    /// then `and_elim_right`; this is that idiom as a step, for the branches a
    /// case split produces where one constructor's hypothesis is not needed.
    ///
    /// Written with a statement, the hypothesis kept is the one that IS that
    /// statement. The frame is positional, so inside a branch that assumed several
    /// things the first hypothesis is not necessarily the one the branch owes - and
    /// `exists_elim` refuses a branch that does not assume the body at the fresh
    /// variable, so a branch that does not need the body has no other way to say so.
    Carry(Option<crate::kernel::Prop>),
    /// `cases`: split a universal goal into its two constructors, `p 0` and
    /// `all n. p n -> p (S n)`, and close them with `induction_on`.
    ///
    /// The step the case principle needs and the strong rule cannot supply: it
    /// decides which constructor a variable stands for, so the two subgoals are
    /// the two constructors and nothing is assumed about either.
    ///
    /// A goal that is not universal is a hypothesis's step instead: the last
    /// hypothesis, if it is a disjunction, gives its two sides, and if it is a
    /// conjunction, gives its two halves as two hypotheses. Those are `or_elim`
    /// and the two eliminations, and the word is the way a script reaches them
    /// without a name - the hypotheses carry none.
    Cases,
    /// `cases <name>`: the same constructor split, with the variable written down.
    ///
    /// The shape the word without a name could not reach: a script that has taken
    /// its binder apart has a variable free in the goal, the goal is no longer a
    /// universal, and there is nothing left to split. The two subgoals are the same
    /// two - `p 0` and `all n. p n -> p (S n)` - and the step reads the universal
    /// back at the variable with `all_elim`, which is what the frame's goal is.
    ///
    /// THE FRAME DOES NOT SURVIVE A SECOND SPLIT OF THE SAME VARIABLE. Measured
    /// twice, and the first measurement was read too narrowly: three `cases d` on a
    /// goal in `d` left one hypothesis in the frame, and `cases t` on a variable
    /// that is NOT in the goal kept all seven the first time and left ZERO the
    /// second, on the same variable in the remaining branch. So the condition is
    /// not whether the variable is free in the goal; it is that the word has
    /// already been spent on it once. What the branches keep is measured and not
    /// explained, and a script that leans on it is leaning on a measurement: two
    /// ways out, and the choice is the script's - introduce the premise the branch
    /// needs after the split, or use `split`, whose own entry states that it
    /// presents the same two branches with the frame substituted.
    ///
    /// `split` IS THE MEASURED WAY OUT AND NOT A SUGGESTION: the same script that
    /// lost its frame to a second `cases t` keeps all eight hypotheses through two
    /// `split t` and closes the branch that needed a negative premise from the
    /// frame. When a branch has to reach a hypothesis that was there before the
    /// split, the word is `split`.
    CasesOn(String),
    /// `split <var>`: the constructor split that puts the constructor INTO the
    /// goal, for a variable that is free in it.
    ///
    /// `cases <var>` cannot: it reads the variable back as a universal and states
    /// the successor branch as `all n. property -> property[S n]`, so the
    /// constructor never reaches the goal and the script has to peel a quantified
    /// implication before it can say anything about `S n`. This word presents the
    /// two branches at the constructors - the goal at `0` and at `S v` - with the
    /// frame's hypotheses substituted the same way, and builds the theorem through
    /// `induction_on` behind the scenes. It changes no existing measurement,
    /// because `cases` keeps its own path.
    SplitOn(String),
    /// `reduce`: put the last equation in constructor form, in place.
    ///
    /// The surface can prove `2 + k = S(S(k))` and then not use it: `assumption`
    /// does not convert `add(2, k)` to `S(S k)`, `rewrite_in` leaves the frame
    /// with a hypothesis `no_confusion` does not pick up, and `trans` will not
    /// chain through the conversion. The word every "this premise contradicts
    /// zero" case needs is the smallest one: normalise both sides of the last
    /// hypothesis to the normal form `identity` already decides with, and put the
    /// result back in the frame, so `no_confusion` reads it as the constructor
    /// clash it is. It changes no existing word, and an entry that does not use it
    /// measures exactly as before.
    ReduceHyp(Option<crate::kernel::Prop>),
    /// `induction`: a universal goal is proved by STRONG induction on its variable.
    ///
    /// Four things a caller needs and none of them is in the word's name:
    ///
    /// IT PRODUCES THE STRONG FORM AND NOTHING ELSE. The goal it leaves is
    /// `(all m. m < n -> P m) -> P n`, built because the surface grammar cannot write a
    /// `forall` in the premise position; the hypothesis is put at every smaller number
    /// among the frame's hypotheses, so a script can read it with `assumption`, and a
    /// proof that never reads it still carries it.
    ///
    /// THERE IS NO BASE CASE. `induction` does not split the goal into `n = 0` and
    /// `n -> S n`; after it, `n` is still symbolic and the only new thing is the arrow.
    /// A script that writes a zero case is writing steps against a goal that does not
    /// exist, and what it will actually see is the `Le`/witness hypothesis at `n` and
    /// not at `0`. Measured: on
    /// `forall p. forall n. PrimeNat(p) -> Le(p, n) -> Dvd(p, prod(1, n))`, `intro p`
    /// then `induction` then `intros` leaves the goal `exists q. mul(p, q) = prod(1, n)`
    /// with `n` free.
    ///
    /// ONE `intro` MUST COME FIRST, NOT `intros`. The variable inducted on is the goal's
    /// OUTERMOST `forall` and nothing else, so every binder before it has to be moved
    /// into the frame one at a time: `intro p` then `induction` runs, and `intros` then
    /// `induction` refuses with "the goal is not a universal, so there is no variable to
    /// induct on", because `intros` consumed the `forall n` as well.
    ///
    /// THE INDUCTION VARIABLE IS REACHED WITH `all_elim` BEFORE ANY `obtain` OR `cases`.
    /// The strong hypothesis is a `forall`, and `obtain` and `cases` read the NEWEST
    /// hypothesis; a script that obtains a witness first is reading something else and
    /// gets the wrong body - measured as a `Le` witness `p + j = n` where the base case
    /// was expected, and as "the frame holds no arrow at all" from a later `imp_elim`.
    Induction,
    /// `induction on <name>`: the same strong induction, on a variable that is already in
    /// the frame instead of the goal's outermost `forall`.
    ///
    /// The kernel's rule takes the variable's name and its body as arguments
    /// (`kernel::induction_on(env, name, p, base, step)`), so a variable in the frame is
    /// no harder than a bound one: the body is the goal as it stands. Without this word a
    /// script has to write a `have` of the general statement, induct inside it, and
    /// `all_elim` back - five extra steps for a body closed over the frame, and not even
    /// that when the body mentions the frame's other variables, because the `have`
    /// re-generalises them and the induction no longer lands on the body.
    InductionOn(String),
    /// `mitm <bound>` and `mitm gf <p>`: prove an existence by searching for its witness
    /// from both ends at once.
    ///
    /// The goal has to be an `exists` chain over an equation. `mitm::solve` enumerates the
    /// variables that appear on one side of the equation only, enumerates the other side's
    /// own variables against a table of the first half's values, and returns a tuple; the
    /// step puts that tuple into the goal with `exists_intro` and closes the equation it
    /// leaves with `identity`. The rules are the two the surface already had - this word
    /// adds none.
    ///
    /// The space is written in the step and never defaulted: `mitm 12` is the naturals up
    /// to twelve. A `mitm` with no bound is refused by the parser, because a search whose
    /// space is not in the text is a search whose answer is about a space the reader
    /// cannot see. The engine also searches a field of `p` elements, and no rule here
    /// decides an equation in one - `identity` reads `add` and `mul` over the naturals -
    /// so `mitm gf <p>` is refused by name rather than left to fail at the last step.
    ///
    /// A search that finds nothing is a refusal with the number of points it visited, and
    /// not a step that passes: `mitm` proves existence, so "no witness in this space" is
    /// not "no witness" and cannot close anything.
    Mitm(u128),
}


/// The deepest a term may nest, measured rather than chosen.
///
/// On the 2 MiB stack a test thread gets, a nested `add` chain of 125 parses and
/// one of 126 aborts the process with `fatal runtime error: stack overflow`; the
/// same three shapes - `add`, `S`, and the two alternating - all die at 126, and
/// on the 8 MiB main thread they die at 507. The deepest term anywhere in the
/// library is fifteen levels of parentheses, so this is six times the deepest one
/// that exists and a quarter below the one that dies.
///
/// It is a bound on the stack the tests run on, not on what the kernel could in
/// principle read: if the test stack is raised this can be raised with it, but it
/// has to be measured again, not guessed.
const MAX_TERM_DEPTH: usize = 100;

#[derive(Clone, Copy, Debug)]
struct Cursor<'a> {
    text: &'a str,
    pos: usize,
    line: usize,
    column: usize,
    /// How many terms are open around this one: the recursion this parser does,
    /// counted so it can stop before the stack does.
    depth: usize,
}

impl<'a> Cursor<'a> {
    fn new(text: &'a str) -> Cursor<'a> {
        Cursor { text, pos: 0, line: 1, column: 1, depth: 0 }
    }

    fn peek(&self) -> Option<char> {
        self.text[self.pos..].chars().next()
    }

    fn start(&self) -> Span {
        Span::point(self.pos, self.line, self.column)
    }

    fn advance(&mut self) {
        if let Some(c) = self.peek() {
            self.pos += c.len_utf8();
            if c == '\n' {
                self.line += 1;
                self.column = 1;
            } else {
                self.column += 1;
            }
        }
    }

    fn skip_space(&mut self) {
        while let Some(c) = self.peek() {
            if c.is_whitespace() {
                self.advance();
            } else {
                break;
            }
        }
    }

    fn ident(&mut self) -> Result<(String, Span), Diagnostic> {
        self.skip_space();
        let start = self.start();
        let first = match self.peek() {
            Some(c) if c.is_alphabetic() || c == '_' => c,
            Some(_) => return Err(self.error("expected an identifier")),
            None => return Err(self.error("expected an identifier, found end of input")),
        };
        self.advance();
        while let Some(c) = self.peek() {
            if c.is_alphanumeric() || c == '_' || c == '\'' {
                self.advance();
            } else {
                break;
            }
        }
        let value = &self.text[start.start..self.pos];
        let _ = first;
        Ok((value.to_string(), start.to(self.pos)))
    }

    fn keyword(&mut self, word: &str) -> bool {
        self.skip_space();
        if self.text[self.pos..].starts_with(word) {
            let after = self.pos + word.len();
            let next = self.text[after..].chars().next();
            if next.is_none_or(|c| !c.is_alphanumeric() && c != '_') {
                let mut copy = *self;
                for _ in 0..word.chars().count() {
                    copy.advance();
                }
                *self = copy;
                return true;
            }
        }
        false
    }

    fn error(&self, message: impl Into<Cow<'static, str>>) -> Diagnostic {
        Diagnostic { span: self.start(), message: message.into() }
    }
}

#[cfg(test)]
fn encode_declaration(declaration: &Declaration) -> Result<String, Diagnostic> {
    let mut out = match (&declaration.kind, declaration.name.as_deref()) {
        (DeclarationKind::Theorem, Some(name)) => format!("theorem {name}"),
        (DeclarationKind::Example, None) => "example".to_string(),
        (DeclarationKind::Definition, Some(name)) => format!("def {name}"),
        (DeclarationKind::Inductive, Some(name)) => format!("inductive {name}"),
        (DeclarationKind::Example, Some(_)) => {
            return Err(Diagnostic {
                span: declaration.span,
                message: "an example cannot introduce a declaration name".into(),
            })
        }
        (_, None) => {
            return Err(Diagnostic {
                span: declaration.span,
                message: "a theorem, definition or inductive needs a declaration name".into(),
            })
        }
    };
    for binder in &declaration.binders {
        if binder.names.is_empty() {
            return Err(Diagnostic {
                span: binder.span,
                message: "a binder needs at least one name".into(),
            });
        }
        out.push_str(" (");
        out.push_str(&binder.names.join(" "));
        if let Some(type_name) = &binder.type_name {
            out.push_str(" : ");
            out.push_str(type_name);
        }
        out.push(')');
    }
    if let Some(type_expr) = &declaration.type_expr {
        out.push_str(" : ");
        out.push_str(&encode_term(type_expr));
    } else if declaration.kind != DeclarationKind::Definition {
        return Err(Diagnostic {
            span: declaration.span,
            message: "theorem and example declarations need a result type".into(),
        });
    }
    if declaration.kind == DeclarationKind::Inductive {
        out.push_str(" where");
        for ctor in &declaration.ctors {
            out.push_str(&format!("\n  | {} : {}", ctor.name, encode_term(&ctor.ty)));
        }
        return Ok(out);
    }
    out.push_str(" := ");
    match &declaration.proof {
        Proof::None => {
            return Err(Diagnostic {
                span: declaration.span,
                message: "only an inductive declaration has no proof".into(),
            })
        }
        Proof::Term(term) => out.push_str(&encode_term(term)),
        Proof::Tactics(tactics) => {
            if tactics.is_empty() {
                return Err(Diagnostic {
                    span: declaration.span,
                    message: "a tactic proof cannot be empty".into(),
                });
            }
            out.push_str("by\n");
            for tactic in tactics {
                out.push_str("  ");
                out.push_str(&encode_tactic(tactic));
                out.push('\n');
            }
            out.pop();
        }
    }
    Ok(out)
}

#[cfg(test)]
fn encode_term(term: &Term) -> String {
    match term {
        Term::NatLit(value) => value.to_string(),
        Term::Ident(name) => name.clone(),
        // `a - b` is `Add(a, Neg(b))` and it prints back as `a - b`: the surface
        // has the subtraction and the kernel has the sign, and this is the one
        // place the two spellings meet.
        Term::Add(left, right) => match right.as_ref() {
            Term::Neg(inner) => format!("({} - {})", encode_term(left), encode_term(inner)),
            _ => format!("({} + {})", encode_term(left), encode_term(right)),
        },
        Term::Neg(inner) => format!("(-{})", encode_term(inner)),
        Term::Lam(name, body) => format!("(\\{name}. {})", encode_term(body)),
        Term::Mul(left, right) => format!("({} * {})", encode_term(left), encode_term(right)),
        Term::Pow(left, right) => format!("({} ^ {})", encode_term(left), encode_term(right)),
        Term::Succ(inner) => format!("S({})", encode_term(inner)),
        Term::Eq(left, right) => format!("({} = {})", encode_term(left), encode_term(right)),
        Term::Arrow(left, right) => format!("({} -> {})", encode_term(left), encode_term(right)),
        Term::And(left, right) => format!("({} /\\ {})", encode_term(left), encode_term(right)),
        Term::Or(left, right) => format!("({} \\/ {})", encode_term(left), encode_term(right)),
        Term::Exists(name, body) => format!("exists {name}. {}", encode_term(body)),
        Term::All(name, body) => format!("forall {name}. {}", encode_term(body)),
        Term::App(head, args) => format!(
            "{}({})",
            encode_term(head),
            args.iter().map(encode_term).collect::<Vec<_>>().join(", ")
        ),
        Term::Le(left, right, witness) => format!(
            "({} <= {} (witness {}))",
            encode_term(left),
            encode_term(right),
            encode_term(witness)
        ),
        Term::ZEq(a, b, c, d) => format!(
            "({} - {} = {} - {})",
            encode_term(a),
            encode_term(b),
            encode_term(c),
            encode_term(d)
        ),
        Term::Match(scrutinee, cases) => {
            let mut out = format!("match {} with", encode_term(scrutinee));
            for case in cases {
                out.push_str(&format!("\n  | {}", case.ctor));
                if !case.binders.is_empty() {
                    out.push_str(&format!("({})", case.binders.join(", ")));
                }
                out.push_str(&format!(" => {}", encode_term(&case.body)));
            }
            out
        }
    }
}

#[cfg(test)]
fn encode_tactic(tactic: &Tactic) -> String {
    match tactic {
        Tactic::Intro(Some(name)) => format!("intro {name}"),
        Tactic::Intro(None) => "intro".into(),
        Tactic::Intros => "intros".into(),
        Tactic::Rfl => "rfl".into(),
        Tactic::Left => "left".into(),
        Tactic::Right => "right".into(),
        Tactic::Assumption => "assumption".into(),
        Tactic::Identity => "identity".into(),
        Tactic::SuccCongr => "succ_congr".into(),
        Tactic::QuotSound(rel) => format!("quot_sound {rel}"),
        Tactic::QuotLift(rel) => format!("quot_lift {rel}"),
        Tactic::QuotLiftCompute => "quot_lift_compute".into(),
        Tactic::Rewrite => "rewrite".into(),
        Tactic::RewriteOn(a, b) => format!("rewrite {} = {}", encode_term(a), encode_term(b)),
        Tactic::RewriteOnSide(left, a, b) => format!(
            "rewrite {} {} = {}",
            if *left { "left" } else { "right" },
            encode_term(a),
            encode_term(b)
        ),
        Tactic::Subst => "subst".into(),
        Tactic::SubstOn(a, b) => format!("subst {} = {}", encode_term(a), encode_term(b)),
        Tactic::SubstIn(a, b) => format!("subst_in {} = {}", encode_term(a), encode_term(b)),
        Tactic::Exists(witness) => format!("exists {}", encode_term(witness)),
        Tactic::Obtain(fresh) => format!("obtain {fresh}"),
        Tactic::ObtainFirst(fresh) => format!("obtain {fresh} first"),
        Tactic::Cite(name) => format!("exact_law {name}"),
        Tactic::CiteInto(name) => format!("cite {name}"),
        Tactic::Have { name, statement, steps } => {
            let mut out = format!("have {name} : {}", crate::show::show(statement));
            for step in steps {
                out.push('\n');
                out.push_str("  ");
                out.push_str(&encode_tactic(step));
            }
            out
        }
        Tactic::FalseElim => "false_elim".into(),
        Tactic::ImpElim(statement) => match statement {
            None => "imp_elim".into(),
            Some(statement) => format!("imp_elim {}", crate::show::show(statement)),
        },
        Tactic::AllElim(term, statement) => match statement {
            None => format!("all_elim {}", encode_term(term)),
            Some(statement) => format!(
                "all_elim ({}) {}",
                crate::show::show(statement),
                encode_term(term)
            ),
        },
        Tactic::Elim(terms, statement) => {
            let mut out = match statement {
                None => "elim".to_string(),
                Some(statement) => format!("elim ({})", crate::show::show(statement)),
            };
            for term in terms {
                out.push(' ');
                out.push_str(&encode_term(term));
            }
            out
        }
        Tactic::LtDec(a, b) => format!("lt_dec {} {}", encode_term(a), encode_term(b)),
        Tactic::RewriteIn(a, b) => format!("rewrite_in {} = {}", encode_term(a), encode_term(b)),
        Tactic::Norm => "norm".to_string(),
        Tactic::Symmetry(statement) => match statement {
            None => "symmetry".to_string(),
            Some(statement) => format!("symmetry {}", crate::show::show(statement)),
        },
        Tactic::AndLeft(statement) => match statement {
            None => "and_left".to_string(),
            Some(statement) => format!("and_left {}", crate::show::show(statement)),
        },
        Tactic::AndRight(statement) => match statement {
            None => "and_right".to_string(),
            Some(statement) => format!("and_right {}", crate::show::show(statement)),
        },
        Tactic::LeIntro(a, b, k) => format!("le_intro {a:?} {b:?} {k:?}"),
        Tactic::LeElim(fresh) => format!("le_elim {fresh}"),
        Tactic::AndIntro => "and_intro".into(),
        Tactic::OrElim(None) => "or_elim".into(),
        Tactic::OrElim(Some(name)) => format!("or_elim {name}"),
        Tactic::DivMod(a, k) => format!("divmod {a:?} {k:?}"),
        Tactic::NoConfusion(statement) => match statement {
            None => "no_confusion".into(),
            Some(statement) => format!("no_confusion {}", crate::show::show(statement)),
        },
        Tactic::Peel(statement) => match statement {
            None => "peel".into(),
            Some(statement) => format!("peel {}", crate::show::show(statement)),
        },
        Tactic::Trans => "trans".into(),
        Tactic::Carry(statement) => match statement {
            None => "carry".into(),
            Some(statement) => format!("carry {}", crate::show::show(statement)),
        },
        Tactic::Cases => "cases".into(),
        Tactic::CasesOn(name) => format!("cases {name}"),
        Tactic::SplitOn(name) => format!("split {name}"),
        Tactic::ReduceHyp(statement) => match statement {
            None => "reduce".into(),
            Some(statement) => format!("reduce {}", crate::show::show(statement)),
        },
        Tactic::Induction => "induction".into(),
        Tactic::InductionOn(name) => format!("induction on {name}"),
        Tactic::Mitm(bound) => format!("mitm {bound}"),
    }
}

pub fn parse(text: &str) -> Result<Module, Diagnostic> {
    let mut c = Cursor::new(text);
    c.skip_space();
    let header_start = c.start();
    let header_end = text[c.pos..].find('\n').map_or(text.len(), |offset| c.pos + offset);
    let header = text[c.pos..header_end].trim();
    let mut fields = header.split_whitespace();
    if fields.next() != Some("burhan") {
        return Err(Diagnostic {
            span: header_start.to(header_end),
            message: "expected version header `burhan 1`".into(),
        });
    }
    let version = fields
        .next()
        .and_then(|value| value.parse::<u16>().ok())
        .ok_or_else(|| Diagnostic {
            span: header_start.to(header_end),
            message: "source header needs a numeric format version".into(),
        })?;
    if fields.next().is_some() {
        return Err(Diagnostic {
            span: header_start.to(header_end),
            message: "unexpected content after source format version".into(),
        });
    }
    if version != FORMAT_VERSION {
        return Err(Diagnostic {
            span: header_start.to(header_end),
            message: Cow::Owned(format!(
                "unsupported source format version {}; this build supports {}",
                version, FORMAT_VERSION
            )),
        });
    }
    while c.pos < header_end {
        c.advance();
    }
    if c.peek() == Some('\n') {
        c.advance();
    }
    let mut declarations = Vec::new();
    while c.peek().is_some() {
        c.skip_space();
        if c.peek().is_none() {
            break;
        }
        declarations.push(parse_declaration(&mut c)?);
        c.skip_space();
    }
    Ok(Module { version, declarations })
}

/// Parse one term on its own: a goal with nothing around it.
///
/// A term's grammar is the grammar a declaration's type uses, and this entry
/// reads exactly that, with the requirement that nothing follows it. The one
/// caller is `script`, whose goal line is a term and has no declaration around
/// it - so the grammar is this module's and the reading is the same one a
/// theorem's statement goes through.
pub fn parse_term_text(text: &str) -> Result<Term, Diagnostic> {
    let mut c = Cursor::new(text);
    let term = parse_term(&mut c)?;
    c.skip_space();
    if c.peek().is_some() {
        return Err(c.error("unexpected content after the term"));
    }
    let depth = term_depth(&term);
    if depth > TERM_DEPTH_LIMIT {
        return Err(c.error(format!(
            "the term nests {depth} levels deep and the limit is {TERM_DEPTH_LIMIT}"
        )));
    }
    Ok(term)
}

/// The depth of a term the parser built, counted on an explicit stack.
///
/// A recursive count would overflow on exactly the terms this exists to refuse, so the
/// walk keeps its own stack and the process's stack is never touched.
pub fn term_depth(t: &Term) -> usize {
    let mut deepest = 0usize;
    let mut stack: Vec<(&Term, usize)> = vec![(t, 1)];
    while let Some((cur, d)) = stack.pop() {
        if d > deepest {
            deepest = d;
        }
        match cur {
            Term::Add(a, b)
            | Term::Mul(a, b)
            | Term::Pow(a, b)
            | Term::Eq(a, b)
            | Term::Arrow(a, b)
            | Term::And(a, b)
            | Term::Or(a, b) => {
                stack.push((a, d + 1));
                stack.push((b, d + 1));
            }
            Term::Le(a, b, w) => {
                stack.push((a, d + 1));
                stack.push((b, d + 1));
                stack.push((w, d + 1));
            }
            Term::Neg(inner) | Term::Succ(inner) => stack.push((inner, d + 1)),
            Term::Exists(_, body) | Term::All(_, body) => stack.push((body, d + 1)),
            Term::ZEq(a, b, c2, d2) => {
                for x in [a, b, c2, d2] {
                    stack.push((x, d + 1));
                }
            }
            Term::App(f, args) => {
                stack.push((f, d + 1));
                for a in args {
                    stack.push((a, d + 1));
                }
            }
            Term::Lam(_, body) => stack.push((body, d + 1)),
            Term::Match(scrutinee, cases) => {
                stack.push((scrutinee, d + 1));
                for case in cases {
                    stack.push((&case.body, d + 1));
                }
            }
            Term::NatLit(_) | Term::Ident(_) => {}
        }
    }
    deepest
}

/// The bound on how deep a term the parser built may be.
///
/// The source's own nesting is bounded where it is read; this is the other direction,
/// and it is the one that aborted. A flat `a1 + a2 + ... + an` is built into a
/// left-nested `Add(Add(Add(...)))` in a loop, so the TREE is `n` deep while the source
/// has no nesting at all - 2380 terms at the fourth power of fourteen variables - and
/// every walk over it (`show`, `prop_size`, `expand`) recurses once per level. At 2380
/// the process ran out of stack instead of refusing: `(a1 + ... + a14)^4` on one side
/// and its expansion on the other died with `thread 'main' has overflowed its stack`,
/// while the same goal at twelve variables (1365 terms) refused.
///
/// 512 is measured, not chosen: the deepest goal in the library is 268, in
/// `exterior_3gen_associative`, so the bound leaves every entry alone with room to
/// spare, and it is the `DEPTH_FUEL` the reducer already carries rather than a second
/// ceiling for the same tree.
pub const TERM_DEPTH_LIMIT: usize = 512;

/// Parse a block of steps: one tactic per line, the way `:= by` writes them.
///
/// The grammar is `parse_tactics` and nothing here adds to it, so a script's
/// steps and a module's steps are one list read by one reader: a word that is
/// not a tactic of this build is refused here, in the same words.
///
/// `outer` is the scope the steps are written in: the names the statement above
/// them bound. A step names a hypothesis by writing it, and a hypothesis about
/// `f` written under `forall f.` writes `f` - which is a variable there, and a
/// call by a name nowhere declared anywhere else. The reader is given the scope
/// rather than guessing it, so a name that is bound above reads as a variable
/// and a name that is bound nowhere is still the refusal it always was.
pub fn parse_steps(text: &str, outer: &[String]) -> Result<Vec<Tactic>, Diagnostic> {
    let mut c = Cursor::new(text);
    parse_tactics(&mut c, outer)
}

fn parse_declaration(c: &mut Cursor<'_>) -> Result<Declaration, Diagnostic> {
    let start = c.start();
    c.skip_space();
    let kind = if c.keyword("theorem") {
        DeclarationKind::Theorem
    } else if c.keyword("example") {
        DeclarationKind::Example
    } else if c.keyword("def") {
        DeclarationKind::Definition
    } else if c.keyword("inductive") {
        DeclarationKind::Inductive
    } else {
        return Err(c.error("expected `theorem`, `example`, `inductive`, or `def`"));
    };

    let name = if kind == DeclarationKind::Example {
        None
    } else {
        Some(c.ident()?.0)
    };

    let mut binders = Vec::new();
    c.skip_space();
    while c.peek() == Some('(') {
        binders.push(parse_binder(c)?);
        c.skip_space();
    }

    c.skip_space();
    let type_expr = if c.keyword(":") {
        Some(parse_term(c)?)
    } else if kind == DeclarationKind::Definition {
        None
    } else {
        return Err(c.error("theorem declarations need a result type after `:`"));
    };

    c.skip_space();
    if kind == DeclarationKind::Inductive {
        let mut ctors = Vec::new();
        if c.keyword("where") {
            ctors = parse_constructors(c)?;
        }
        let end = c.pos;
        return Ok(Declaration {
            kind,
            name,
            binders,
            type_expr,
            ctors,
            proof: Proof::None,
            span: start.to(end),
        });
    }
    if kind == DeclarationKind::Definition {
        if !c.keyword(":=") {
            return Err(c.error("expected `:=` in definition"));
        }
    } else if !c.keyword(":=") {
        return Err(c.error("expected `:=` in declaration"));
    }

    c.skip_space();
    let proof = if c.keyword("by") {
        c.skip_space();
        // The declaration's own binders are the scope its proof is written in,
        // the same way a script's `goal:` binders are the scope of its steps.
        let scope: Vec<String> =
            binders.iter().flat_map(|b| b.names.iter().cloned()).collect();
        let tactics = parse_tactics(c, &scope)?;
        if tactics.is_empty() {
            return Err(c.error("a tactic proof needs at least one tactic"));
        }
        Proof::Tactics(tactics)
    } else {
        Proof::Term(parse_term(c)?)
    };

    let end = c.pos;
    Ok(Declaration { kind, name, binders, type_expr, ctors: Vec::new(), proof, span: start.to(end) })
}

/// The constructors of an `inductive` declaration: `| name : type`, repeated.
///
/// No `|` at all is an empty type, which is a type with no values and an
/// elimination principle with no cases; it is written, not refused.
fn parse_constructors(c: &mut Cursor<'_>) -> Result<Vec<Constructor>, Diagnostic> {
    let mut out = Vec::new();
    loop {
        c.skip_space();
        if c.peek() != Some('|') {
            break;
        }
        let start = c.start();
        c.advance();
        c.skip_space();
        let (name, _) = c.ident()?;
        c.skip_space();
        if !c.keyword(":") {
            return Err(c.error("a constructor needs `:` and the types of its arguments"));
        }
        let ty = parse_term(c)?;
        out.push(Constructor { name, ty, span: start.to(c.pos) });
    }
    Ok(out)
}

fn parse_binder(c: &mut Cursor<'_>) -> Result<Binder, Diagnostic> {
    c.skip_space();
    let start = c.start();
    if c.peek() != Some('(') {
        return Err(c.error("expected binder"));
    }
    c.advance();
    c.skip_space();
    let mut names = Vec::new();
    while let Some(ch) = c.peek() {
        if ch == ':' || ch == ')' {
            break;
        }
        names.push(c.ident()?.0);
        c.skip_space();
    }
    let type_name = if c.peek() == Some(':') {
        c.advance();
        c.skip_space();
        let (name, _) = c.ident()?;
        Some(name)
    } else {
        None
    };
    c.skip_space();
    if c.peek() != Some(')') {
        return Err(c.error("missing `)` after binder"));
    }
    c.advance();
    Ok(Binder { names, type_name, span: start.to(c.pos) })
}

fn parse_term(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    c.skip_space();
    if c.depth >= MAX_TERM_DEPTH {
        return Err(c.error(
            "the term nests deeper than 100 levels, and a term that deep is refused \
             before it is built: the parser's own recursion is what would hold it",
        ));
    }
    c.depth += 1;
    let out = parse_arrow(c);
    c.depth -= 1;
    out
}

fn parse_arrow(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let left = parse_and(c)?;
    c.skip_space();
    if c.peek() == Some('-') && c.text[c.pos..].starts_with("->") {
        c.advance();
        c.advance();
        let right = parse_arrow(c)?;
        return Ok(Term::Arrow(Box::new(left), Box::new(right)));
    }
    Ok(left)
}

fn parse_and(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let left = parse_or(c)?;
    c.skip_space();
    if c.text[c.pos..].starts_with("/\\") {
        c.advance();
        c.advance();
        let right = parse_and(c)?;
        return Ok(Term::And(Box::new(left), Box::new(right)));
    }
    Ok(left)
}

fn parse_or(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let left = parse_eq(c)?;
    c.skip_space();
    if c.text[c.pos..].starts_with("\\/") {
        c.advance();
        c.advance();
        let right = parse_or(c)?;
        return Ok(Term::Or(Box::new(left), Box::new(right)));
    }
    Ok(left)
}

fn parse_eq(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    // `forall x. p` and `exists x. p`: the binder is written before its body, and
    // the body runs to the end of the expression the binder is written in - the
    // parenthesis around it, or the end of the goal. Both are read with
    // `parse_arrow`, the loosest level here, so a `/\`, a `\/` and a `->` written
    // after the binder are inside it: `exists x. a = x /\ b = x` binds `x` in both
    // halves. `exists` was read with `parse_or`, which is the `\/` level, so its
    // body stopped at the first `/\` (and at the first `->`) and the name it bound
    // escaped: `exists x. A /\ B` read as `(exists x. A) /\ B`.
    let save = c.pos;
    if c.keyword("forall") {
        c.skip_space();
        let (name, _) = c.ident()?;
        c.skip_space();
        if c.peek() != Some('.') {
            return Err(c.error("a binder is closed with `.`: write `forall x. p`"));
        }
        c.advance();
        let body = parse_arrow(c)?;
        return Ok(Term::All(name, Box::new(body)));
    }
    c.pos = save;
    if c.keyword("exists") {
        c.skip_space();
        let (name, _) = c.ident()?;
        c.skip_space();
        if c.peek() != Some('.') {
            return Err(c.error("a binder is closed with `.`: write `exists x. p`"));
        }
        c.advance();
        let body = parse_arrow(c)?;
        return Ok(Term::Exists(name, Box::new(body)));
    }
    c.pos = save;
    let left = parse_sum(c)?;
    c.skip_space();
    // `a - b = c - d` is one relation and keeps its reading: the library's
    // statements are written that way and the kernel reads them as `a + d = c + b`.
    // It is tried first, and put back untouched when the text is not that shape.
    if c.peek() == Some('-') && !c.text[c.pos..].starts_with("->") {
        let save = (c.pos, c.line, c.column);
        c.advance();
        if let Some((second, third, fourth)) = parse_zeq_rest(c) {
            return Ok(Term::ZEq(
                Box::new(left),
                Box::new(second),
                Box::new(third),
                Box::new(fourth),
            ));
        }
        c.pos = save.0;
        c.line = save.1;
        c.column = save.2;
    }
    // Every other `-` is a subtraction: `a - b` is `add(a, Neg(b))`, which is the
    // one reading the printer's `a - b` has back. It binds like `+`, so
    // `a - b + c` is `(a - b) + c`.
    let left = parse_sum_tail(c, left)?;
    c.skip_space();
    if c.peek() == Some('=') {
        c.advance();
        let right = parse_sum(c)?;
        let right = parse_sum_tail(c, right)?;
        return Ok(Term::Eq(Box::new(left), Box::new(right)));
    }
    if c.text[c.pos..].starts_with("<=") {
        c.advance();
        c.advance();
        let right = parse_sum(c)?;
        let right = parse_sum_tail(c, right)?;
        c.skip_space();
        if c.peek() != Some('(') {
            return Err(c.error(
                "an inequality needs its witness: write `a <= b (witness k)`, \
                 because the kernel's `a <= b` is the existential `exists k. a + k = b`",
            ));
        }
        c.advance();
        if !c.keyword("witness") {
            return Err(c.error("expected `witness` and the term that makes the inequality true"));
        }
        let witness = parse_term(c)?;
        c.skip_space();
        if c.peek() != Some(')') {
            return Err(c.error("missing `)` after the witness"));
        }
        c.advance();
        return Ok(Term::Le(Box::new(left), Box::new(right), Box::new(witness)));
    }
    Ok(left)
}

fn parse_sum(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let mut left = parse_product(c)?;
    loop {
        c.skip_space();
        if c.peek() == Some('+') {
            c.advance();
            left = Term::Add(Box::new(left), Box::new(parse_product(c)?));
        } else {
            break;
        }
    }
    Ok(left)
}

/// The `+`/`-` tail of a sum, read from a left side that is already parsed.
///
/// `a - b` is the sum with a negated summand, because the kernel has a sign and
/// no subtraction, and `-` binds like `+`: `a - b + c` is `(a - b) + c`. A `-`
/// that starts `->` is the arrow and is left for `parse_arrow`.
fn parse_sum_tail(c: &mut Cursor<'_>, left: Term) -> Result<Term, Diagnostic> {
    let mut left = left;
    loop {
        c.skip_space();
        if c.peek() == Some('+') {
            c.advance();
            left = Term::Add(Box::new(left), Box::new(parse_product(c)?));
        } else if c.peek() == Some('-') && !c.text[c.pos + 1..].starts_with('>') {
            c.advance();
            left = Term::Add(Box::new(left), Box::new(Term::Neg(Box::new(parse_product(c)?))));
        } else {
            break;
        }
    }
    Ok(left)
}

/// The rest of `a - b = c - d`, after the first `-` has been read.
///
/// `None` means the text is not that shape and the cursor is back where it was:
/// the caller then reads the `-` as a subtraction.
///
/// The shape is FOUR TERMS and not four sums. `-` binds like `+`, so `c - d + e`
/// is `(c - d) + e` and not `c - (d + e)`: reading the fourth side with
/// `parse_sum` swallowed the `+ e` into `d` and turned a true equation into
/// `a + (d + e) = c + b`, which is a different one. That is how
/// `a*(a - b) - b*(-b) = a*a - a*b + b*b` was refused while it is true, and the
/// polynomial the refusal printed was the expansion of the equation the parser
/// built rather than of the one that was written. The second side has the same
/// hole from the other end - `a - b + c = d - e` is `(a - b) + c = d - e` - so it
/// is read as a product too, and a `+` or `-` left over after the fourth side
/// means the text is a sum and the caller's subtraction is the reading.
fn parse_zeq_rest(c: &mut Cursor<'_>) -> Option<(Term, Term, Term)> {
    let save = (c.pos, c.line, c.column);
    let attempt = (|| -> Result<(Term, Term, Term), Diagnostic> {
        let second = parse_product(c)?;
        c.skip_space();
        if c.peek() != Some('=') {
            return Err(c.error("one difference is a subtraction, not this equality"));
        }
        c.advance();
        let third = parse_sum(c)?;
        c.skip_space();
        if c.peek() != Some('-') || c.text[c.pos..].starts_with("->") {
            return Err(c.error("one difference is a subtraction, not this equality"));
        }
        c.advance();
        let fourth = parse_product(c)?;
        c.skip_space();
        if c.peek() == Some('+') || (c.peek() == Some('-') && !c.text[c.pos..].starts_with("->")) {
            return Err(c.error("one difference is a subtraction, not this equality"));
        }
        Ok((second, third, fourth))
    })();
    match attempt {
        Ok(z) => Some(z),
        Err(_) => {
            c.pos = save.0;
            c.line = save.1;
            c.column = save.2;
            None
        }
    }
}

fn parse_product(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let mut left = parse_power(c)?;
    loop {
        c.skip_space();
        if c.peek() == Some('*') {
            c.advance();
            left = Term::Mul(Box::new(left), Box::new(parse_power(c)?));
        } else {
            break;
        }
    }
    Ok(left)
}

/// `a ^ b`, right associative, tighter than `*`.
fn parse_power(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let base = parse_atom(c)?;
    c.skip_space();
    if c.peek() == Some('^') {
        c.advance();
        let exponent = parse_power(c)?;
        return Ok(Term::Pow(Box::new(base), Box::new(exponent)));
    }
    Ok(base)
}

fn parse_atom(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    c.skip_space();
    // A leading `-` negates the atom it precedes: `-a` is `Neg(a)`, and `-3` is
    // `Neg(3)` rather than a numeral with a sign.
    if c.peek() == Some('-') && !c.text[c.pos + 1..].starts_with('>') {
        c.advance();
        return Ok(Term::Neg(Box::new(parse_atom(c)?)));
    }
    if c.keyword("match") {
        return parse_match(c);
    }
    // `\\x. body`: a binder binds one name, and its body is a whole term, so it
    // reaches as far as the parenthesis around it.
    if c.peek() == Some('\\') {
        c.advance();
        let (name, _) = c.ident()?;
        c.skip_space();
        if c.peek() != Some('.') {
            return Err(c.error("a binder is written `\\x. <term>`"));
        }
        c.advance();
        let body = parse_term(c)?;
        return Ok(Term::Lam(name, Box::new(body)));
    }
    match c.peek() {
        Some('(') => {
            c.advance();
            let term = parse_term(c)?;
            c.skip_space();
            if c.peek() != Some(')') {
                return Err(c.error("missing `)`"));
            }
            c.advance();
            Ok(term)
        }
        Some(ch) if ch.is_ascii_digit() => {
            let start = c.pos;
            while let Some(ch) = c.peek() {
                if !ch.is_ascii_digit() { break }
                c.advance();
            }
            let text = &c.text[start..c.pos];
            let value = text.parse::<u128>()
                .map_err(|_| c.error("numeral is larger than u128"))?;
            Ok(Term::NatLit(value))
        }
        Some(_) => {
            let (name, _) = c.ident()?;
            // `S(...)` is the successor; any other name is a variable.
            if name == "S" && c.peek() == Some('(') {
                c.advance();
                let inner = parse_term(c)?;
                c.skip_space();
                if c.peek() != Some(')') {
                    return Err(c.error("missing `)` after `S(`"));
                }
                c.advance();
                return Ok(Term::Succ(Box::new(inner)));
            }
            // `f(a, b)`: the same application syntax a definition file writes,
            // so a body in a source file and a row in `defs` read the same.
            if c.peek() == Some('(') {
                c.advance();
                let mut args = Vec::new();
                c.skip_space();
                if c.peek() == Some(')') {
                    c.advance();
                    return Ok(Term::App(Box::new(Term::Ident(name)), args));
                }
                loop {
                    args.push(parse_term(c)?);
                    c.skip_space();
                    match c.peek() {
                        Some(',') => c.advance(),
                        Some(')') => {
                            c.advance();
                            break;
                        }
                        _ => {
                            return Err(c.error(format!(
                                "expected `,` or `)` in the arguments of `{name}`"
                            )))
                        }
                    }
                }
                return Ok(Term::App(Box::new(Term::Ident(name)), args));
            }
            Ok(Term::Ident(name))
        }
        None => Err(c.error("expected a term")),
    }
}

/// `match x with | c(a, b) => body | d => body`.
///
/// The subject is a term, every case names a constructor and the names it binds,
/// and the arms run until there is no `|`. Nothing here knows which constructors
/// exist: that is the environment's question, and `data::Env::define` is what
/// asks it.
fn parse_match(c: &mut Cursor<'_>) -> Result<Term, Diagnostic> {
    let scrutinee = parse_sum(c)?;
    if !c.keyword("with") {
        return Err(c.error("expected `with` after the subject of a `match`"));
    }
    let mut cases = Vec::new();
    loop {
        c.skip_space();
        if c.peek() != Some('|') {
            break;
        }
        let start = c.start();
        c.advance();
        let (ctor, _) = c.ident()?;
        let mut binders = Vec::new();
        c.skip_space();
        if c.peek() == Some('(') {
            c.advance();
            loop {
                c.skip_space();
                if c.peek() == Some(')') {
                    c.advance();
                    break;
                }
                binders.push(c.ident()?.0);
                c.skip_space();
                if c.peek() == Some(',') {
                    c.advance();
                }
            }
        }
        if !c.keyword("=>") {
            return Err(c.error("expected `=>` after the constructor of a case"));
        }
        let body = parse_term(c)?;
        cases.push(MatchCase { ctor, binders, body, span: start.to(c.pos) });
    }
    if cases.is_empty() {
        return Err(c.error("a `match` needs at least one case"));
    }
    Ok(Term::Match(Box::new(scrutinee), cases))
}

/// The statement a step names, if it names one: the rest of the line, read by the
/// goal reader the script's own `goal:` line goes through, so a statement written
/// on a step states exactly what a script can state.
///
/// `None` when the line ends after the word, which is the step without a statement
/// and the form every script written so far uses.
fn statement_here(
    c: &mut Cursor<'_>,
    outer: &[String],
) -> Result<Option<crate::kernel::Prop>, Diagnostic> {
    // Not `skip_space`: that crosses a newline, and the next line is the next step.
    let line_end = c.text[c.pos..].find('\n').map(|i| c.pos + i).unwrap_or(c.text.len());
    let text = c.text[c.pos..line_end].trim().to_string();
    if text.is_empty() {
        return Ok(None);
    }
    let statement =
        crate::script::parse_goal_in(&text, outer).map_err(|e| c.error(format!("{e}")))?;
    while c.pos < line_end {
        c.advance();
    }
    Ok(Some(statement))
}

/// The index of the `)` that closes the `(` at the front of `text`.
fn matching_paren(text: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (index, ch) in text.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(index);
                }
            }
            _ => {}
        }
    }
    None
}

/// `<statement> <term>` where the statement is the parenthesized proposition at the
/// front of the line, or a plain `<term>` when there is none.
///
/// The statement is read by the same reader `carry` uses, and only when what follows
/// the closing paren is a term: `(a + b)` at the front of the line is a term, not a
/// statement, and it falls through to the term reader.
fn statement_then_term(
    c: &mut Cursor<'_>,
    outer: &[String],
) -> Result<(Option<crate::kernel::Prop>, Term), Diagnostic> {
    // Not `skip_space`: that crosses a newline, and the next line is the next step.
    let line_end = c.text[c.pos..].find('\n').map(|i| c.pos + i).unwrap_or(c.text.len());
    let line = &c.text[c.pos..line_end];
    let trimmed = line.trim_start();
    if trimmed.starts_with('(') {
        if let Some(close) = matching_paren(trimmed) {
            let head = &trimmed[..=close];
            let tail = trimmed[close + 1..].trim_start();
            if !tail.is_empty() {
                if let Ok(statement) = crate::script::parse_goal_in(head, outer) {
                    let target = c.pos + (line.len() - trimmed.len()) + close + 1;
                    while c.pos < target {
                        c.advance();
                    }
                    let term = parse_term(c)?;
                    return Ok((Some(statement), term));
                }
            }
        }
    }
    let term = parse_term(c)?;
    Ok((None, term))
}

fn parse_tactics(c: &mut Cursor<'_>, outer: &[String]) -> Result<Vec<Tactic>, Diagnostic> {
    let mut tactics = Vec::new();
    c.skip_space();
    while c.peek().is_some() {
        if c.peek() == Some(')') {
            break;
        }
        if c.column == 1
            && (c.text[c.pos..].starts_with("theorem ")
                || c.text[c.pos..].starts_with("example ")
                || c.text[c.pos..].starts_with("def ")) {
            break;
        }
        let line_start = c.line;
        let (name, _) = c.ident()?;
        // The algebra's words are the steps this tree already has, under another name.
        // `lang::WORDS` is the one table both layers read, so a word cannot mean one
        // thing in a script and another in a Rust proof.
        let name = match crate::lang::canonical(name.as_str()) {
            Some(canonical) => canonical.to_string(),
            None => name,
        };
        match name.as_str() {
            "intro" => {
                c.skip_space();
                let intro = if c.line == line_start && c.peek().is_some() && c.peek() != Some('\n') {
                    if let Some(ch) = c.peek() {
                        if ch != ')' { Some(c.ident()?.0) } else { None }
                    } else { None }
                } else { None };
                tactics.push(Tactic::Intro(intro));
            }
            "intros" => tactics.push(Tactic::Intros),
            "rfl" => tactics.push(Tactic::Rfl),
            "left" => tactics.push(Tactic::Left),
            "right" => tactics.push(Tactic::Right),
            "assumption" => tactics.push(Tactic::Assumption),
            "identity" => tactics.push(Tactic::Identity),
            "succ_congr" => tactics.push(Tactic::SuccCongr),
            "quot_sound" => {
                c.skip_space();
                let (rel, _) = c.ident()?;
                tactics.push(Tactic::QuotSound(rel));
            }
            "quot_lift" => {
                c.skip_space();
                let (rel, _) = c.ident()?;
                tactics.push(Tactic::QuotLift(rel));
            }
            "quot_lift_compute" => tactics.push(Tactic::QuotLiftCompute),
            "exists" => tactics.push(Tactic::Exists(parse_term(c)?)),
            "obtain" => {
                let (fresh, _) = c.ident()?;
                // `obtain <fresh> first` names the end of the frame to take it
                // from; without the word the last hypothesis is the one, which is
                // what every script written so far means.
                c.skip_space();
                let mut first = false;
                if c.text[c.pos..].starts_with("first") {
                    let after = &c.text[c.pos + "first".len()..];
                    if after.starts_with('\n') || after.starts_with(' ') || after.is_empty() {
                        for _ in 0.."first".len() {
                            c.advance();
                        }
                        first = true;
                    }
                }
                tactics.push(if first {
                    Tactic::ObtainFirst(fresh)
                } else {
                    Tactic::Obtain(fresh)
                });
            }
            "exact_law" => {
                // An entry is named the way the library names it, and the library's
                // names start with a digit as often as not (`01_comm_add`), so this
                // reads a name and not an identifier.
                c.skip_space();
                let name: String = c.text[c.pos..]
                    .chars()
                    .take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_')
                    .collect();
                if name.is_empty() {
                    return Err(c.error("`exact_law` needs an entry name: write `exact_law <name>`"));
                }
                for _ in 0..name.len() {
                    c.advance();
                }
                tactics.push(Tactic::Cite(name));
            }
            "cite" => {
                // An entry is named the way the library names it, and the library's
                // names start with a digit as often as not (`01_comm_add`), so this
                // reads a name and not an identifier - the same read `exact_law`
                // does.
                c.skip_space();
                let name: String = c.text[c.pos..]
                    .chars()
                    .take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_')
                    .collect();
                if name.is_empty() {
                    return Err(c.error("`cite` needs an entry name: write `cite <name>`"));
                }
                for _ in 0..name.len() {
                    c.advance();
                }
                tactics.push(Tactic::CiteInto(name));
            }
            "have" => {
                // The statement is the rest of this line, read by the goal reader the
                // script's own `goal:` line goes through, so a `have` states exactly
                // what a script can state.
                // The indentation of the line the word is on, which is what the
                // block below has to be deeper than: `c.column` is where the word
                // ended, not where its line starts.
                let line_start = c.text[..c.pos].rfind('\n').map(|i| i + 1).unwrap_or(0);
                let indent = c.text[line_start..].len() - c.text[line_start..].trim_start().len();
                let (name, _) = c.ident()?;
                c.skip_space();
                if !c.keyword(":") {
                    return Err(c.error("`have` needs `: <statement>` after the name"));
                }
                c.skip_space();
                let line_end =
                    c.text[c.pos..].find('\n').map(|i| c.pos + i).unwrap_or(c.text.len());
                let statement_text = c.text[c.pos..line_end].trim().to_string();
                if statement_text.is_empty() {
                    return Err(c.error("`have` needs a statement after `:`"));
                }
                // A `have` statement is a statement written on a step, so it is
                // read by the reader a step's statement goes through, in the same
                // scope: the binders above it, plus its own.
                let statement = crate::script::parse_goal_in(&statement_text, outer)
                    .map_err(|e| c.error(format!("`have {name}`: {e}")))?;
                while c.pos < line_end {
                    c.advance();
                }
                // The nested script is the lines under this one, indented deeper than
                // the word itself. The block ends at the first non-blank line that is
                // not, which is how a step list ends anywhere else in this grammar:
                // by dedenting.
                let mut pos = if line_end < c.text.len() { line_end + 1 } else { line_end };
                let mut lines: Vec<&str> = Vec::new();
                let mut block_end = line_end;
                while pos < c.text.len() {
                    let end = c.text[pos..].find('\n').map(|i| pos + i).unwrap_or(c.text.len());
                    let line = &c.text[pos..end];
                    if line.trim().is_empty() {
                        pos = end + 1;
                        continue;
                    }
                    let leading = line.len() - line.trim_start().len();
                    if leading <= indent {
                        break;
                    }
                    lines.push(line);
                    block_end = end;
                    pos = end + 1;
                }
                // The block is dedented by the *least* indented line in it, not line by
                // line: a `have` inside a `have` has its own block one level deeper,
                // and stripping each line's own whitespace would flatten that away.
                let dedent = lines
                    .iter()
                    .map(|line| line.len() - line.trim_start().len())
                    .min()
                    .unwrap_or(0);
                let mut body = String::new();
                for line in &lines {
                    body.push_str(&line[dedent.min(line.len())..]);
                    body.push('\n');
                }
                if body.trim().is_empty() {
                    return Err(c.error(format!(
                        "`have {name}` needs a script under it, indented past the word"
                    )));
                }
                while c.pos < block_end {
                    c.advance();
                }
                // The block under a `have` is written in the scope above it and
                // in the scope the have statement opens: `have h : forall k. ...`
                // makes `k` a name the block's steps may write.
                let mut inner: Vec<String> = outer.to_vec();
                inner.extend(crate::script::goal_binders(&statement_text).unwrap_or_default());
                let steps = parse_tactics(&mut Cursor::new(&body), &inner)?;
                tactics.push(Tactic::Have { name, statement, steps });
            }
            "no_confusion" => tactics.push(Tactic::NoConfusion(statement_here(c, outer)?)),
            "peel" => tactics.push(Tactic::Peel(statement_here(c, outer)?)),
            // `divmod a k`: the kernel rule at two numerals, and the two are the whole
            // of the line. The rule computes the quotient, the remainder and the gap;
            // the step closes a goal that is the statement it returns and refuses any
            // other with both statements named, so the rule is reachable from the
            // surface the library is written in and not only from an artifact.
            "divmod" => {
                let line_end = c.text[c.pos..].find('\n').map(|i| c.pos + i).unwrap_or(c.text.len());
                let text = c.text[c.pos..line_end].trim().to_string();
                let parts: Vec<&str> = text.split_whitespace().collect();
                if parts.len() != 2 {
                    return Err(Diagnostic {
                        span: Span::point(0, 1, 1),
                        message: Cow::Borrowed("`divmod` takes two terms: `divmod a k`"),
                    });
                }
                let a = parse_term(&mut Cursor::new(parts[0]))?;
                let k = parse_term(&mut Cursor::new(parts[1]))?;
                tactics.push(Tactic::DivMod(a, k));
                c.pos = line_end;
            }
            // `le_intro a b k`: the two sides and the witness, the whole of the line.
            // The premise is the hypothesis `a + k = b` and the conclusion is the
            // order, which `Le` expands to `exists k. a + k = b`: the rule checks
            // that the premise IS the body at the witness, which `exists` does not.
            "le_intro" => {
                let line_end = c.text[c.pos..].find('\n').map(|i| c.pos + i).unwrap_or(c.text.len());
                let text = c.text[c.pos..line_end].trim().to_string();
                let parts: Vec<&str> = text.split_whitespace().collect();
                if parts.len() != 3 {
                    return Err(Diagnostic {
                        span: Span::point(0, 1, 1),
                        message: Cow::Borrowed("`le_intro` takes three terms: `le_intro a b k`"),
                    });
                }
                let a = parse_term(&mut Cursor::new(parts[0]))?;
                let b = parse_term(&mut Cursor::new(parts[1]))?;
                let k = parse_term(&mut Cursor::new(parts[2]))?;
                tactics.push(Tactic::LeIntro(a, b, k));
                c.pos = line_end;
            }
            // `le_elim x`: the order's eliminator, one identifier, the same shape as
            // `obtain`. What it adds over `obtain` is that the hypothesis has to BE an
            // order: an existential that is not one is refused instead of being
            // eliminated under the order's name.
            "le_elim" => {
                let (fresh, _) = c.ident()?;
                tactics.push(Tactic::LeElim(fresh));
            }
            "trans" => tactics.push(Tactic::Trans),
            "rewrite" => {
                // `rewrite <a> = <b>` names the equation; a bare `rewrite` reads the
                // last hypothesis, which is what the entries already written do.
                c.skip_space();
                // `rewrite left <a> = <b>` names the side as well, and the word is
                // only a side: the equation is read exactly as it is without it.
                let mut side: Option<bool> = None;
                for (word, is_left) in [("left", true), ("right", false)] {
                    if c.text[c.pos..].starts_with(word) {
                        let after = &c.text[c.pos + word.len()..];
                        if after.starts_with(' ') || after.starts_with('\t') {
                            for _ in 0..word.len() {
                                c.advance();
                            }
                            c.skip_space();
                            side = Some(is_left);
                            break;
                        }
                    }
                }
                if c.line == line_start && c.peek().is_some() && c.peek() != Some('\n') && c.peek() != Some(')') {
                    // The equation is one term in this grammar, `Term::Eq`, so the
                    // step reads it as written rather than splitting on `=`.
                    match parse_term(c)? {
                        Term::Eq(a, b) => tactics.push(match side {
                            Some(left) => Tactic::RewriteOnSide(left, *a, *b),
                            None => Tactic::RewriteOn(*a, *b),
                        }),
                        _ => {
                            return Err(c.error(
                                "a `rewrite` names an equation: write `rewrite a = b`",
                            ))
                        }
                    }
                } else {
                    tactics.push(Tactic::Rewrite);
                }
            }
            "subst" => {
                // `subst <a> = <b>` names the equation; a bare `subst` reads the
                // last hypothesis, which is the same read `rewrite` does.
                if c.line == line_start && c.peek().is_some() && c.peek() != Some('\n') && c.peek() != Some(')') {
                    match parse_term(c)? {
                        Term::Eq(a, b) => tactics.push(Tactic::SubstOn(*a, *b)),
                        _ => {
                            return Err(c.error(
                                "a `subst` names an equation: write `subst a = b`",
                            ))
                        }
                    }
                } else {
                    tactics.push(Tactic::Subst);
                }
            }
            "subst_in" => {
                // `subst_in <a> = <b>`: the equation, spent on every hypothesis of
                // the frame and on the goal. The equation is written down and not
                // read off the last hypothesis: a step that rewrites the whole frame
                // says which equation did it.
                match parse_term(c)? {
                    Term::Eq(a, b) => tactics.push(Tactic::SubstIn(*a, *b)),
                    _ => {
                        return Err(c.error(
                            "a `subst_in` names an equation: write `subst_in a = b`",
                        ))
                    }
                }
            }
            "false_elim" => tactics.push(Tactic::FalseElim),
            "imp_elim" => tactics.push(Tactic::ImpElim(statement_here(c, outer)?)),
            "all_elim" => {
                let (statement, term) = statement_then_term(c, outer)?;
                tactics.push(Tactic::AllElim(term, statement));
            }
            "elim" => {
                // A statement before the terms names the hypothesis; the terms are the
                // instantiations, in the order the binders are peeled. Both are written
                // on one line, and the line ends the step.
                let line_end =
                    c.text[c.pos..].find('\n').map(|i| c.pos + i).unwrap_or(c.text.len());
                let line = c.text[c.pos..line_end].to_string();
                let trimmed = line.trim_start();
                let lead = line.len() - trimmed.len();
                let mut statement = None;
                let mut after = 0usize;
                if trimmed.starts_with('(') {
                    if let Some(close) = matching_paren(trimmed) {
                        if let Ok(parsed) = crate::script::parse_goal_in(&trimmed[..=close], outer) {
                            statement = Some(parsed);
                            after = close + 1;
                        }
                    }
                }
                let target = c.pos + lead + after;
                while c.pos < target {
                    c.advance();
                }
                let mut terms = Vec::new();
                c.skip_space();
                while c.line == line_start
                    && c.peek().is_some()
                    && c.peek() != Some('\n')
                    && c.peek() != Some(')')
                {
                    terms.push(parse_term(c)?);
                    c.skip_space();
                }
                tactics.push(Tactic::Elim(terms, statement));
            }
            "mitm" => {
                // `mitm <bound>` searches the naturals up to `bound`. The space is part of
                // the step and has no default: a search whose space is not written down is
                // a search whose answer is about a space the reader cannot see.
                //
                // The engine also searches a field of `p` elements, and a witness there
                // cannot be closed: `identity` reads `add` and `mul` over the naturals, so
                // the equation a field witness leaves is not the equation the kernel
                // decides. That is a refusal with the reason, and not a word that parses
                // and fails at the last step.
                c.skip_space();
                if c.keyword("gf") {
                    return Err(c.error(
                        "`mitm gf <p>`: the field of p is a space the search can run in and no rule in this kernel decides an equation in it - `identity` reads `add` and `mul` over the naturals - so a witness there cannot be closed. Write `mitm <bound>` for the naturals",
                    ));
                }
                let start = c.pos;
                while let Some(ch) = c.peek() {
                    if !ch.is_ascii_digit() {
                        break;
                    }
                    c.advance();
                }
                if c.pos == start {
                    return Err(c.error(
                        "a `mitm` names its space: write `mitm <bound>`, the naturals up to that bound",
                    ));
                }
                let text = &c.text[start..c.pos];
                let value = text
                    .parse::<u128>()
                    .map_err(|_| c.error("numeral is larger than u128"))?;
                tactics.push(Tactic::Mitm(value));
            }
            "norm" => tactics.push(Tactic::Norm),
            "symmetry" => tactics.push(Tactic::Symmetry(statement_here(c, outer)?)),
            "and_left" => tactics.push(Tactic::AndLeft(statement_here(c, outer)?)),
            "and_right" => tactics.push(Tactic::AndRight(statement_here(c, outer)?)),
            "rewrite_in" => {
                // The equation is one term in this grammar, `Term::Eq`, the same way
                // `rewrite` reads it.
                match parse_term(c)? {
                    Term::Eq(a, b) => tactics.push(Tactic::RewriteIn(*a, *b)),
                    _ => {
                        return Err(c.error(
                            "a `rewrite_in` names an equation: write `rewrite_in a = b`",
                        ))
                    }
                }
            }
            "lt_dec" => {
                let a = parse_term(c)?;
                let b = parse_term(c)?;
                tactics.push(Tactic::LtDec(a, b));
            }
            "and_intro" => tactics.push(Tactic::AndIntro),
            "or_elim" => {
                // `or_elim <name>` splits that disjunction; a bare `or_elim` splits the
                // newest one, which is what every entry written before the name did.
                c.skip_space();
                let named = if c.line == line_start
                    && c.peek().is_some()
                    && c.peek() != Some('\n')
                    && c.peek() != Some(')')
                {
                    Some(c.ident()?.0)
                } else {
                    None
                };
                tactics.push(Tactic::OrElim(named));
            }
            "carry" => tactics.push(Tactic::Carry(statement_here(c, outer)?)),
            "reduce" => tactics.push(Tactic::ReduceHyp(statement_here(c, outer)?)),
            "split" => {
                // `split <var>` splits at the constructors, and the variable is
                // written down because the word needs one. `split` with nothing
                // after it splits a conjunction, which needs no variable.
                //
                // THE NAME HAS TO BE ON THIS LINE. Without the check the reader
                // took the next line's first word as the variable - a bare
                // `split` followed by `exists d` read `exists` as the name and
                // then refused `d` as an unknown tactic, so the error pointed at
                // `exists` while the fault was here.
                c.skip_space();
                let named = if c.line == line_start && c.peek().is_some() && c.peek() != Some('\n')
                {
                    Some(c.ident()?.0)
                } else {
                    None
                };
                tactics.push(match named {
                    Some(name) => Tactic::SplitOn(name),
                    None => Tactic::AndIntro,
                });
            }
            "cases" => {
                // `cases <name>` writes the variable down; a bare `cases` reads the
                // goal and, when the goal has no binder left, the last hypothesis.
                c.skip_space();
                let named = if c.line == line_start
                    && c.peek().is_some()
                    && c.peek() != Some('\n')
                    && c.peek() != Some(')')
                {
                    Some(c.ident()?.0)
                } else {
                    None
                };
                tactics.push(match named {
                    Some(name) => Tactic::CasesOn(name),
                    None => Tactic::Cases,
                });
            }
            "induction" => {
                // `induction on <name>` inducts on a variable already in the frame; a bare
                // `induction` inducts on the goal's outermost `forall`.
                c.skip_space();
                let named = if c.line == line_start && c.peek().is_some() && c.peek() != Some('\n')
                {
                    let word = c.ident()?.0;
                    if word != "on" {
                        return Err(c.error(format!(
                            "`induction` takes `on <name>` or nothing, and this line has `{word}`"
                        )));
                    }
                    Some(c.ident()?.0)
                } else {
                    None
                };
                tactics.push(match named {
                    Some(name) => Tactic::InductionOn(name),
                    None => Tactic::Induction,
                });
            }
            other => return Err(c.error(format!("unknown tactic `{other}`"))),
        }
        c.skip_space();
        if c.peek() == Some('\n') {
            c.advance();
        }
    }
    Ok(tactics)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `split` with nothing after it splits a conjunction, and it does not reach
    /// into the next line for a name.
    ///
    /// The reader used to take the next line's first word as the variable: a bare
    /// `split` followed by `exists d` read `exists` as the name and then refused
    /// `d` as an unknown tactic, so the message pointed at `exists` while the
    /// fault was in `split`. Measured before the fix: `Syntax { line: 13,
    /// message: "unknown tactic `d`" }`, and with `exists (d)` in that line,
    /// `expected an identifier`.
    #[test]
    fn a_bare_split_does_not_take_the_next_line_as_its_name() {
        let steps = parse_steps("split\nidentity\n", &[]).expect("the steps parse");
        assert!(matches!(steps[0], Tactic::AndIntro), "{:?}", steps[0]);
        assert!(matches!(steps[1], Tactic::Identity), "{:?}", steps[1]);
    }

    /// `split <var>` still splits at the constructors, with the name on its line.
    #[test]
    fn a_named_split_takes_its_name_from_its_own_line() {
        let steps = parse_steps("split d\nidentity\n", &[]).expect("the steps parse");
        match &steps[0] {
            Tactic::SplitOn(name) => assert_eq!(name, "d"),
            other => panic!("expected a named split, got {other:?}"),
        }
        assert!(matches!(steps[1], Tactic::Identity), "{:?}", steps[1]);
    }

    /// The depth bound is what keeps a deep goal from aborting the process: on the
    /// 2 MiB stack a test thread gets, 126 nested terms die and 125 parse, and on
    /// the 8 MiB main thread 507 die. A goal at 120 levels is refused with the
    /// bound named, and one at 90 is read.
    #[test]
    fn a_term_deeper_than_the_bound_is_refused() {
        let deep = |n: usize| {
            let mut t = String::from("1");
            for _ in 0..n {
                t = format!("add(1, {t})");
            }
            t
        };
        assert!(parse_term_text(&deep(90)).is_ok(), "90 levels are read");
        let err = parse_term_text(&deep(120)).expect_err("120 levels are refused");
        assert!(err.to_string().contains("nests deeper than 100"), "{err}");
    }

    /// The bound is on the tree the parser built, and it is exact at 512.
    ///
    /// A flat `a1 + a2 + ... + an` has no nesting in the source and is built into a
    /// left-nested `Add(Add(...))`, so `n` terms are `n` levels: 512 parses and 513 is
    /// refused. Without the bound a goal of 2380 terms took the process down with
    /// `thread 'main' has overflowed its stack` in a walk over the tree, which is a
    /// crash and not a refusal - the size below is the one that did it.
    #[test]
    fn a_flat_sum_past_the_depth_bound_is_refused_and_not_aborted() {
        let sum = |n: usize| {
            (1..=n).map(|i| format!("a{i}")).collect::<Vec<_>>().join(" + ")
        };
        assert_eq!(term_depth(&parse_term_text(&sum(512)).expect("512 levels parse")), 512);
        let err = parse_term_text(&sum(513)).expect_err("513 levels are refused");
        assert!(err.message.contains("513 levels deep"), "{}", err.message);
        assert!(err.message.contains("the limit is 512"), "{}", err.message);
        let err = parse_term_text(&sum(2380)).expect_err("the size that used to abort is refused");
        assert!(err.message.contains("the limit is 512"), "{}", err.message);
    }

    /// `a*(a - b) - b*(-b) = a*a - a*b + b*b` is not one four-term difference.
    ///
    /// `-` binds like `+`, so the right side is `(a*a - a*b) + b*b` and the left is a
    /// product with a difference inside it. Read as `a - b = c - d` the whole goal
    /// became `a + (d + e) = c + b`, a different equation, and `identity` refused a
    /// true statement while printing the polynomial of the equation the parser had
    /// built. The same text with the right side bracketed parses unambiguously, so
    /// the two readings are compared term for term.
    #[test]
    fn a_sum_after_a_subtraction_is_not_swallowed_into_the_difference() {
        let unbracketed =
            parse_term_text("forall a. forall b. (a*(a - b) - b*(-b) = a*a - a*b + b*b)")
                .expect("the goal parses");
        let bracketed =
            parse_term_text("forall a. forall b. (a*(a - b) - b*(-b) = (a*a - a*b) + b*b)")
                .expect("the goal parses");
        assert_eq!(unbracketed, bracketed);
        assert_eq!(
            parse_term_text("0 - 0 + 1 = 1 - 0").expect("the goal parses"),
            parse_term_text("(0 - 0) + 1 = 1 - 0").expect("the goal parses"),
            "the second side of a difference is a product too: `a - b + c` is `(a - b) + c`"
        );
    }

    /// `rewrite left <a> = <b>` and `rewrite right <a> = <b>` are the same step with
    /// a side named, and the word alone changes nothing: `rewrite <a> = <b>` still
    /// parses to the step that may use either side.
    #[test]
    fn a_rewrite_can_name_its_side() {
        let script = |step: &str| {
            crate::script::parse_text(&format!(
                "script 1\ngoal: forall a. forall b. forall c. (a + b = c) -> a*(a + b) = a*c\nsteps:\n  intros\n  {step}\n"
            ))
            .expect("the script parses")
            .steps
        };
        let side = |steps: Vec<Tactic>| match steps.last() {
            Some(Tactic::RewriteOn(a, b)) => Some((None, format!("{:?}{:?}", a, b))),
            Some(Tactic::RewriteOnSide(left, a, b)) => {
                Some((Some(*left), format!("{:?}{:?}", a, b)))
            }
            _ => None,
        };
        let named = side(script("rewrite a + b = c"));
        let right = side(script("rewrite right a + b = c"));
        let left = side(script("rewrite left a + b = c"));
        assert!(named.is_some() && named.as_ref().unwrap().0.is_none(), "{named:?}");
        assert_eq!(right.as_ref().map(|r| r.0), Some(Some(false)));
        assert_eq!(left.as_ref().map(|l| l.0), Some(Some(true)));
        // The word is a side and not a term: the equation reads the same either way.
        assert_eq!(named.as_ref().map(|n| n.1.as_str()), right.as_ref().map(|r| r.1.as_str()));
        assert_eq!(left.as_ref().map(|l| l.1.as_str()), right.as_ref().map(|r| r.1.as_str()));
    }

    /// `(forall m. m = m) -> False` states a universally quantified antecedent.
    ///
    /// A proposition in a term position could not carry a `forall` before this: the
    /// parser read the `forall` as a term and refused with `missing )`, so no script
    /// could say "if everything is equal to itself, then ...". The goal line's own
    /// `forall` prefix is a binder and stays one; this is the same body syntax in the
    /// position of a term.
    #[test]
    fn a_universal_can_be_a_premise() {
        use crate::kernel::Prop;
        let goal = crate::script::parse_text(
            "script 1\ngoal: (forall m. m = m) -> False\nsteps:\n  intros\n",
        )
        .expect("the script parses")
        .goal;
        assert!(
            matches!(&goal, Prop::Imp(a, b) if matches!(**a, Prop::All(_, _)) && **b == Prop::False),
            "{goal:?}"
        );
    }

    /// `forall m. (m = m) -> False` is the goal line's binder and it is a different
    /// tree: the universal is the statement, not a premise inside one.
    #[test]
    fn a_universal_goal_is_not_a_universal_premise() {
        use crate::kernel::Prop;
        let parse = |text: &str| {
            crate::script::parse_text(&format!("script 1\ngoal: {text}\nsteps:\n  intros\n"))
                .expect("the script parses")
                .goal
        };
        let quantified = parse("forall m. (m = m) -> False");
        assert!(
            matches!(&quantified, Prop::All(_, b) if matches!(**b, Prop::Imp(_, _))),
            "{quantified:?}"
        );
        assert_ne!(quantified, parse("(forall m. m = m) -> False"));
    }

    /// `and_left <statement>` and `and_right <statement>` name the conjunction to
    /// open, and the word alone is the step it always was.
    ///
    /// The frame is positional and holds no names, so a statement is the handle:
    /// the same handle `assumption` uses for the goal and `rewrite_in` uses for its
    /// equation. Written without one, the step opens the newest conjunction and
    /// nothing about it changes.
    #[test]
    fn and_left_can_name_the_conjunction_it_opens() {
        let step = |word: &str| {
            crate::script::parse_text(&format!(
                "script 1\ngoal: (1 = 1 /\\ 2 = 2) -> (3 = 3 /\\ 4 = 4) -> 2 = 2\nsteps:\n  intros\n  {word}\n"
            ))
            .expect("the script parses")
            .steps
            .pop()
        };
        let named = step("and_left (3 = 3 /\\ 4 = 4)");
        match &named {
            Some(Tactic::AndLeft(Some(statement))) => {
                assert!(
                    matches!(statement, crate::kernel::Prop::And(_, _)),
                    "{statement:?}"
                );
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(step("and_left"), Some(Tactic::AndLeft(None)));
        // The two sides are separate steps, and the statement does not move them.
        assert!(matches!(step("and_right (3 = 3 /\\ 4 = 4)"), Some(Tactic::AndRight(Some(_)))));
    }


    /// `carry <statement>` names the hypothesis it keeps, and the word alone is the
    /// step it always was.
    ///
    /// The frame is positional and holds no names, so a statement is the handle - the
    /// same one `and_left` takes. It matters inside a branch that assumed several
    /// things: `exists_elim` refuses a branch that does not assume the body at the
    /// fresh variable, and `carry` is the word that says the branch keeps it.
    #[test]
    fn carry_can_name_the_hypothesis_it_keeps() {
        let step = |word: &str| {
            crate::script::parse_text(&format!(
                "script 1\ngoal: (1 + f = 3) -> (2 + g = 4) -> f + g = 3\nsteps:\n  intros\n  {word}\n"
            ))
            .expect("the script parses")
            .steps
            .pop()
        };
        match &step("carry (1 + f = 3)") {
            Some(Tactic::Carry(Some(statement))) => {
                assert!(matches!(statement, crate::kernel::Prop::Eq(_, _)), "{statement:?}");
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(step("carry"), Some(Tactic::Carry(None)));
    }


    /// `reduce` reached only the last hypothesis and `no_confusion` tried every
    /// equation in the frame; the first is the one that blocks a proof whose branch
    /// left a hypothesis behind, and naming the equation is how a step says which
    /// one it is about.
    #[test]
    fn the_equation_steps_can_name_the_equation_they_read() {
        let step = |word: &str| {
            crate::script::parse_text(&format!(
                "script 1\ngoal: forall k. (2 + k = 0) -> False\nsteps:\n  intros\n  {word}\n"
            ))
            .expect("the script parses")
            .steps
            .pop()
        };
        assert!(matches!(step("reduce (2 + k = 0)"), Some(Tactic::ReduceHyp(Some(_)))));
        assert_eq!(step("reduce"), Some(Tactic::ReduceHyp(None)));
        assert!(matches!(step("no_confusion (2 + k = 0)"), Some(Tactic::NoConfusion(Some(_)))));
        assert_eq!(step("no_confusion"), Some(Tactic::NoConfusion(None)));
    }

    /// `cite <name>` reads a library name and writes it back, and the name may start
    /// with a digit the way the library's names do.
    #[test]
    fn cite_reads_a_library_name_and_writes_it_back() {
        let text = "burhan 1\ntheorem cited : 0 = 0 := by\n  cite 01_comm_add\n  rfl\n";
        let module = parse(text).expect("source parses");
        match &module.declarations[0].proof {
            Proof::Tactics(steps) => {
                assert!(matches!(&steps[0], Tactic::CiteInto(name) if name == "01_comm_add"))
            }
            other => panic!("the proof is a step list: {other:?}"),
        }
        let encoded = module.encode().expect("module encodes");
        assert!(encoded.contains("cite 01_comm_add"), "{encoded}");
        let reparsed = parse(&encoded).expect("canonical source parses");
        assert_eq!(reparsed.encode().expect("re-encode"), encoded);
    }

    /// `all_elim <term>` is the rule's name and one term, and the writer writes it
    /// back the way the parser read it: a step the writer dropped is a step a
    /// canonical file would lose.
    #[test]
    fn all_elim_reads_one_term_and_writes_it_back() {
        let text = "burhan 1\ntheorem instantiate : 0 = 0 := by\n  all_elim S(0)\n  rfl\n";
        let module = parse(text).expect("source parses");
        match &module.declarations[0].proof {
            Proof::Tactics(steps) => {
                assert!(
                    matches!(steps[0], Tactic::AllElim(Term::Succ(_), None)),
                    "{steps:?}"
                )
            }
            other => panic!("the proof is a step list: {other:?}"),
        }
        let encoded = module.encode().expect("module encodes");
        assert!(encoded.contains("all_elim S(0)"), "{encoded}");
        let reparsed = parse(&encoded).expect("canonical source parses");
        assert_eq!(reparsed.encode().expect("re-encode"), encoded);
    }

    #[test]
    fn reports_missing_declaration_type() {
        let diagnostic = parse("burhan 1\ntheorem bad : Nat :=").expect_err("missing body is rejected");
        assert!(diagnostic.message.contains("result type") || diagnostic.message.contains("term"));
    }

    #[test]
    fn reports_unclosed_binder() {
        let diagnostic = parse("burhan 1\ntheorem bad (x : Nat : x = x := rfl")
            .expect_err("unclosed binder is rejected");
        assert!(diagnostic.message.contains(")"));
        assert_eq!(diagnostic.span.line, 2);
        assert!(diagnostic.span.column > 1);
    }

    #[test]
    fn rejects_unsupported_source_versions() {
        let error = parse("burhan 2\n").expect_err("unknown source version refused");
        assert!(error.message.contains("unsupported source format version 2"));
    }

    #[test]
    fn rejects_empty_tactic_proof() {
        let error = parse("burhan 1\ntheorem unfinished : 1 = 1 := by\n")
            .expect_err("empty proof is not a source declaration");
        assert!(error.message.contains("needs at least one tactic"));
    }

    #[test]
    fn parses_an_inductive_declaration() {
        let text = "burhan 1\ninductive List (A : Type) : Type where\n  | nil : List\n  | cons : A -> List -> List\n";
        let module = parse(text).expect("source parses");
        let decl = &module.declarations[0];
        assert_eq!(decl.kind, DeclarationKind::Inductive);
        assert_eq!(decl.name.as_deref(), Some("List"));
        assert_eq!(decl.binders.len(), 1);
        assert_eq!(decl.binders[0].type_name.as_deref(), Some("Type"));
        assert_eq!(decl.ctors.len(), 2);
        assert_eq!(decl.ctors[0].name, "nil");
        assert_eq!(decl.ctors[1].name, "cons");
        assert_eq!(decl.proof, Proof::None);
        // The round-trip through the source printer is gone with the printer: it
        // wrote the old term language, and what is asserted here is what the
        // parser read.
    }

    #[test]
    fn parses_an_inductive_type_with_no_constructors() {
        let module = parse("burhan 1\ninductive Empty : Type where\n").expect("source parses");
        assert_eq!(module.declarations[0].kind, DeclarationKind::Inductive);
        assert!(module.declarations[0].ctors.is_empty());
    }

    #[test]
    fn a_constructor_without_a_type_is_refused() {
        assert!(parse("burhan 1\ninductive Bool : Type where\n  | true\n").is_err());
    }

    /// The version is the first line and the encoding is stable: encoding, parsing
    /// and encoding again gives the same bytes, which is what makes a change in a
    /// canonical file mean a change in the source and not a change in the printer.
    #[test]
    fn canonical_source_encoding_is_versioned_and_stable() {
        let module = parse(
            "burhan 1\n\
             theorem identity (p : Prop) : p -> p := by\n\
               intro h\n\
               assumption\n\
             def double (n : Nat) : Nat := (n + n)",
        )
        .expect("source parses");

        let encoded = module.encode().expect("module encodes");
        assert!(encoded.starts_with("burhan 1\n"), "the version is the first line");
        let reparsed = parse(&encoded).expect("canonical source parses");
        assert_eq!(reparsed.encode().expect("re-encode"), encoded);
    }

    /// Every field the parser reads is a field the writer writes. The round trip is
    /// checked field by field rather than by comparing the whole module, so a writer
    /// that dropped `type_name` would fail on the assertion that names it.
    #[test]
    fn parses_an_inductive_declaration_and_encodes_it_back() {
        let text = "burhan 1\ninductive List (A : Type) : Type where\n  | nil : List\n  | cons : A -> List -> List\n";
        let module = parse(text).expect("source parses");
        let decl = &module.declarations[0];
        assert_eq!(decl.kind, DeclarationKind::Inductive);
        assert_eq!(decl.name.as_deref(), Some("List"));
        assert_eq!(decl.binders.len(), 1);
        assert_eq!(decl.binders[0].type_name.as_deref(), Some("Type"));
        assert_eq!(decl.ctors.len(), 2);
        assert_eq!(decl.ctors[0].name, "nil");
        assert_eq!(decl.ctors[1].name, "cons");
        assert_eq!(decl.proof, Proof::None);
        let encoded = module.encode().expect("encodes");
        let again = parse(&encoded).expect("the encoding parses");
        let (first, second) = (&module.declarations[0], &again.declarations[0]);
        assert_eq!(first.kind, second.kind);
        assert_eq!(first.name, second.name);
        assert_eq!(first.binders, second.binders);
        assert_eq!(first.type_expr, second.type_expr);
        fn names(d: &Declaration) -> Vec<(&str, &Term)> {
            d.ctors.iter().map(|c| (c.name.as_str(), &c.ty)).collect()
        }
        assert_eq!(names(first), names(second));
        assert_eq!(first.proof, second.proof);
    }

    /// The counter-criterion: an encoder that returned the text it was given would
    /// pass every property above and do nothing. Change one field in memory and the
    /// bytes have to move.
    #[test]
    fn changing_one_field_changes_the_encoding() {
        let text = "burhan 1\ntheorem t (n : Nat) : (n + 0) = n := by\n  intros\n  identity\n";
        let module = parse(text).expect("source parses");
        let before = module.encode().expect("encodes");
        let mut changed = parse(text).expect("source parses");
        changed.declarations[0].name = Some("u".to_string());
        let after = changed.encode().expect("encodes");
        assert_ne!(before, after, "renaming a declaration changes the bytes");

        let mut changed = parse(text).expect("source parses");
        changed.declarations[0].proof = Proof::Tactics(vec![Tactic::Intros]);
        let after = changed.encode().expect("encodes");
        assert_ne!(before, after, "a different proof changes the bytes");
    }

    /// A binder's body is the whole proposition written in front of it, not its
    /// first conjunct.
    ///
    /// `exists` was read at the `\/` level while `forall` was read at the `->`
    /// level, so an `exists` body stopped at the first `/\` and at the first `->`
    /// and the name it bound escaped: `forall a. (exists x. x = a /\ x = a)` came
    /// back as `forall a. ((exists x. x = a) /\ x = a)`, with `x` free in the second
    /// half. The library never saw it, because every entry writes `exists x. (` and
    /// the parenthesis closed the body before the conjunction could end it - which
    /// is what the fix has to leave alone, so the assertion is that the two
    /// spellings of one statement read as one term and not only as one printed line.
    #[test]
    fn a_binders_body_runs_to_the_end_of_the_proposition() {
        let term = |text: &str| parse_term_text(text).expect("the term parses");
        let flat = term(r"exists x. x = 0 /\ x = 0");
        let bracketed = term(r"exists x. (x = 0 /\ x = 0)");
        assert_eq!(flat, bracketed, "the conjunction is inside the binder either way");
        // The shape itself: a reading that agreed with the wrong one twice would
        // pass the comparison above and still let the name out.
        let eq = || {
            Term::Eq(
                Box::new(Term::Ident("x".to_string())),
                Box::new(Term::NatLit(0)),
            )
        };
        assert_eq!(
            flat,
            Term::Exists(
                "x".to_string(),
                Box::new(Term::And(Box::new(eq()), Box::new(eq())))
            )
        );
        // The case the bug was reported on: the `exists` inside a `forall` body.
        assert_eq!(
            term(r"forall a. (exists x. x = a /\ x = a)"),
            term(r"forall a. (exists x. (x = a /\ x = a))"),
            "the inner binder takes the conjunction, and the outer one takes the inner one"
        );
        // The second shape it was found on: three conjuncts, `d` free in the last two.
        assert_eq!(
            term(r"exists d. Le(2, d) /\ Le(d, S(j)) /\ Dvd(d, n)"),
            term(r"exists d. (Le(2, d) /\ Le(d, S(j)) /\ Dvd(d, n))"),
            "three conjuncts under one binder, the way the failing statement writes them"
        );
        // `->` ended the body the same way, so the arrow sat outside the binder.
        assert_eq!(
            term("exists x. x = 0 -> x = 0"),
            term("exists x. (x = 0 -> x = 0)"),
            "an arrow after the binder is inside it, the way it is inside a `forall`"
        );
        // `\/` was already inside: the `\/` level was the half that was right.
        assert_eq!(
            term(r"exists x. x = 0 \/ x = 1"),
            term(r"exists x. (x = 0 \/ x = 1)"),
            "a disjunction after the binder was inside it before the fix and still is"
        );
    }
}
