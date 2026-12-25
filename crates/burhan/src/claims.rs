//! The claims matrix's declarations: `cell!`, and the types it builds.
//!
//! [`cell!`] writes one cell of a claims matrix: the row (the operation), the
//! column (the property), the state, the evidence, the risk, the shape and the
//! note. The declaration expands to a typed `const` item, so a word that is not
//! one of the values below is a compile error on the line that wrote it, and no
//! string reaches whatever reads the table. The framework is بيّنة (bayyina), and
//! in this tree it is this module.
//!
//! Why a declaration and not a data file: the cells were 66 rows of one tsv, and
//! every theorem pull request edited it. Measured on 12 December, every merge
//! conflict across the 34 open pull requests was in a shared data file, and none
//! was in code. A declaration that sits beside the theorem is a line the branch
//! that proves it already touches, so two branches that prove different things
//! stop meeting in one file.
//!
//! Why a source scan and not a linker section: collecting the declarations at run
//! time would take `inventory` or `linkme`, and this tree does not take
//! third-party code. The reader was a `matrix` subcommand, and it left the tree
//! with the table it wrote: what stays is the vocabulary below, which is the
//! whole of what a declaration may say.

/// The four states a cell can be in.
///
/// `proved` - a theorem with that name is in the tree, at the file named.
/// `refuted` - the property is false, and a test asserts the counterexample.
/// `unwritten` - nobody wrote it: no theorem, no test, no counterexample.
/// `not-a-shape` - the property is not a property of that row, and the cell says
/// which category error it is. It was called `undefined`, which reads as "nobody
/// has decided yet" where the decision had already been made: a word that sounds
/// like a gap is a gap the next reader has to re-close.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum State {
    Proved,
    Refuted,
    Unwritten,
    NotAShape,
    /// The claim stands and its witness is not in the tree: the test that showed
    /// it stopped compiling when the proof library left at `333e7b89`. It is not
    /// `proved` (nothing in the tree shows it) and not `unwritten` (somebody wrote
    /// it and proved it once), so an `owed` cell carries the name of the test that
    /// was lost.
    Owed,
}

/// The operation a claim is about: the rows of the matrix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Row {
    Add,
    Mul,
    Le,
    DivMod,
    Pow,
    Z,
}


/// One rule of the kernel: the second kind of unit a cell can be about.
///
/// The variants are the 32 rows of `shapes.rs`, written out rather than read from
/// it, because a `const` cannot read a table: a rule added there and not here is a
/// unit with no row, and this list is what makes that a compile error on the line
/// that names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rule {
    Assume,
    Refl,
    Sym,
    Trans,
    AddCongr,
    SubstEq,
    AllElim,
    AllIntro,
    ImpIntro,
    ImpElim,
    OrIntroLeft,
    OrIntroRight,
    OrElim,
    AndIntro,
    AndElimLeft,
    AndElimRight,
    FalseElim,
    ExistsIntro,
    ExistsElim,
    InductionOn,
    NatStrongInd,
    NatNoConfusion,
    NatLtDec,
    LeIntro,
    LeElim,
    QuotSound,
    QuotLift,
    QuotLiftCompute,
    SuccCongr,
    Divmod,
    Neg,
    Eval,
    /// `witness_intro`: the covering's witness, computed and checked by `identity`.
    WitnessIntro,
}

/// A unit of the language: the row of the matrix.
///
/// The matrix began as six operations against eleven algebraic properties, and a
/// unit was an operation. It is every word the language has: the six operations,
/// the 32 rules of the kernel, and - when their cells are written - the 39
/// definitions in `defs.rs` and the 40 words a script may write. `Def` and `Word`
/// are not here yet for the reason the rules are: a variant with no cell is a row
/// nobody has examined, and this step writes the rules first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unit {
    Operation(Row),
    Rule(Rule),
}

/// The property a claim is about: the columns of the matrix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Column {
    Commutative,
    Associative,
    DistributiveLeft,
    DistributiveRight,
    Identity,
    Cancellation,
    Monotone,
    Total,
    Distinct,
    Injective,
    Transport,
    /// The unit is a word of the language, and the cell says in what state it
    /// stands. It is the column a rule, a definition and a script word answer,
    /// where the eleven above are properties an operation has or has not.
    State,
}

/// What rests on a cell that is not proved: 1 is a number in the program, 2 is
/// another proof, 3 is nothing yet. `None` on every cell that is not `unwritten`,
/// because a risk on a proved cell would be a number nobody reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Risk {
    One,
    Two,
    Three,
    None,
}

/// The category error an `undefined` cell is: a law that needs an order the row
/// has none of, a law that needs an operation where the row is a relation, or a
/// law that needs a second operation. `None` on every cell that is not
/// `undefined`, because a cell that is not a category error has no shape.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Order,
    Operation,
    SecondOperation,
    None,
}

/// One piece of evidence: a theorem at a file, a line and a fingerprint of its
/// own text, or a test by its path and its name. A cell with no evidence carries
/// an empty slice.
///
/// The fingerprint is what keeps a cell's word about a theorem honest. A name and
/// a line say a function is there; they say nothing about whether it still proves
/// what the cell claims, so a proof that was edited into proving something else
/// left the cell reading `proved`. The digest is computed from the function's own
/// text, and a checker recomputes it from the tree rather than trusting the copy.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Evidence {
    Theorem { name: &'static str, file: &'static str, line: u32, digest: &'static str },
    Test { path: &'static str },
    /// A row whose proof is a script the kernel runs, rather than a function that builds it.
    ///
    /// The proofs that used to stand here were functions in `show.rs` and its neighbours,
    /// deleted at `333e7b89`. A row that has a proof today names the script; a row that has
    /// none says `none`, which is a promise the law should be proved and never a way to say
    /// it was given up on.
    Script { name: &'static str, path: &'static str },
    None { name: &'static str },
}

/// One cell, as [`cell!`] writes it.
pub struct Cell {
    pub unit: Unit,
    pub column: Column,
    pub state: State,
    pub evidence: &'static [Evidence],
    pub risk: Risk,
    pub shape: Shape,
    pub note: &'static str,
}

/// `a == b` in a `const fn`. `str` equality is not const, so this is the byte
/// comparison it would call.
const fn same(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The state a declaration names. A word outside the four fails the constant and
/// stops the build on the line that wrote it.
pub const fn state(name: &'static str) -> State {
    if same(name, "proved") {
        State::Proved
    } else if same(name, "refuted") {
        State::Refuted
    } else if same(name, "unwritten") {
        State::Unwritten
    } else if same(name, "not-a-shape") {
        State::NotAShape
    } else if same(name, "owed") {
        State::Owed
    } else if same(name, "undefined") {
        panic!(
            "`undefined` is not a state: a cell that is not a property of its row says `not-a-shape` and names the category error, because `undefined` read as a cell nobody had decided"
        )
    } else {
        panic!("a cell's state is one of proved, refuted, unwritten, not-a-shape, owed")
    }
}

/// The row a declaration names.
pub const fn row(name: &'static str) -> Row {
    if same(name, "add") {
        Row::Add
    } else if same(name, "mul") {
        Row::Mul
    } else if same(name, "le") {
        Row::Le
    } else if same(name, "divmod") {
        Row::DivMod
    } else if same(name, "pow") {
        Row::Pow
    } else if same(name, "z") {
        Row::Z
    } else {
        panic!("a cell's row is one of add, mul, le, divmod, pow, z")
    }
}


/// The rule a declaration names.
pub const fn rule(name: &'static str) -> Rule {
    if same(name, "assume") {
        Rule::Assume
    } else     if same(name, "refl") {
        Rule::Refl
    } else     if same(name, "sym") {
        Rule::Sym
    } else     if same(name, "trans") {
        Rule::Trans
    } else     if same(name, "add_congr") {
        Rule::AddCongr
    } else     if same(name, "subst_eq") {
        Rule::SubstEq
    } else     if same(name, "all_elim") {
        Rule::AllElim
    } else     if same(name, "all_intro") {
        Rule::AllIntro
    } else     if same(name, "imp_intro") {
        Rule::ImpIntro
    } else     if same(name, "imp_elim") {
        Rule::ImpElim
    } else     if same(name, "or_intro_left") {
        Rule::OrIntroLeft
    } else     if same(name, "or_intro_right") {
        Rule::OrIntroRight
    } else     if same(name, "or_elim") {
        Rule::OrElim
    } else     if same(name, "and_intro") {
        Rule::AndIntro
    } else     if same(name, "and_elim_left") {
        Rule::AndElimLeft
    } else     if same(name, "and_elim_right") {
        Rule::AndElimRight
    } else     if same(name, "false_elim") {
        Rule::FalseElim
    } else     if same(name, "exists_intro") {
        Rule::ExistsIntro
    } else     if same(name, "exists_elim") {
        Rule::ExistsElim
    } else     if same(name, "induction_on") {
        Rule::InductionOn
    } else     if same(name, "nat_strong_ind") {
        Rule::NatStrongInd
    } else     if same(name, "nat_no_confusion") {
        Rule::NatNoConfusion
    } else     if same(name, "nat_lt_dec") {
        Rule::NatLtDec
    } else     if same(name, "le_intro") {
        Rule::LeIntro
    } else     if same(name, "le_elim") {
        Rule::LeElim
    } else     if same(name, "quot_sound") {
        Rule::QuotSound
    } else     if same(name, "quot_lift") {
        Rule::QuotLift
    } else     if same(name, "quot_lift_compute") {
        Rule::QuotLiftCompute
    } else     if same(name, "succ_congr") {
        Rule::SuccCongr
    } else     if same(name, "divmod") {
        Rule::Divmod
    } else     if same(name, "neg") {
        Rule::Neg
    } else     if same(name, "eval") {
        Rule::Eval
    } else     if same(name, "witness_intro") {
        Rule::WitnessIntro
    } else {
        panic!("a cell's rule is one of the 33 in `shapes.rs`")
    }
}

/// The unit a declaration names: an operation, or a rule.
pub const fn unit(name: &'static str) -> Unit {
    if same(name, "add") || same(name, "mul") || same(name, "le") || same(name, "divmod")
        || same(name, "pow") || same(name, "z")
    {
        Unit::Operation(row(name))
    } else {
        Unit::Rule(rule(name))
    }
}

/// The column a declaration names.
pub const fn column(name: &'static str) -> Column {
    if same(name, "commutative") {
        Column::Commutative
    } else if same(name, "associative") {
        Column::Associative
    } else if same(name, "distributive-left") {
        Column::DistributiveLeft
    } else if same(name, "distributive-right") {
        Column::DistributiveRight
    } else if same(name, "identity") {
        Column::Identity
    } else if same(name, "cancellation") {
        Column::Cancellation
    } else if same(name, "monotone") {
        Column::Monotone
    } else if same(name, "total") {
        Column::Total
    } else if same(name, "distinct") {
        Column::Distinct
    } else if same(name, "injective") {
        Column::Injective
    } else if same(name, "transport") {
        Column::Transport
    } else if same(name, "state") {
        Column::State
    } else {
        panic!("a cell's column is one of the eleven in `Column`")
    }
}

/// The risk a declaration names.
pub const fn risk(name: &'static str) -> Risk {
    if same(name, "1") {
        Risk::One
    } else if same(name, "2") {
        Risk::Two
    } else if same(name, "3") {
        Risk::Three
    } else if same(name, "-") {
        Risk::None
    } else {
        panic!("a cell's risk is 1, 2, 3, or - for a cell that is not unwritten")
    }
}

/// The shape a declaration names.
pub const fn shape(name: &'static str) -> Shape {
    if same(name, "order") {
        Shape::Order
    } else if same(name, "operation") {
        Shape::Operation
    } else if same(name, "second-operation") {
        Shape::SecondOperation
    } else if same(name, "-") {
        Shape::None
    } else {
        panic!("an undefined cell's shape is order, operation or second-operation, and every other cell says -")
    }
}

/// A theorem at a file, a line and a fingerprint of the function's text, for a
/// cell's evidence list.
pub const fn theorem(
    name: &'static str,
    file: &'static str,
    line: u32,
    digest: &'static str,
) -> Evidence {
    Evidence::Theorem { name, file, line, digest }
}

/// A row whose proof is a script: the name, and the file the kernel runs.
pub const fn script(name: &'static str, path: &'static str) -> Evidence {
    Evidence::Script { name, path }
}

/// A row with no proof yet, named so the claim can be checked.
///
/// A claim with no name cannot be checked, and a claim that cannot be checked is the thing
/// this tree has spent a day removing. The name is what lets the gate refuse a row that
/// says `none` while a script for it sits in the library.
pub const fn none(name: &'static str) -> Evidence {
    Evidence::None { name }
}

/// A test by its path and its name, for a cell's evidence list.
pub const fn test(path: &'static str) -> Evidence {
    Evidence::Test { path }
}

/// One cell of a claims matrix, at the definition site of what it is about.
///
/// Every field is a string literal in the matrix's own words, and the macro turns
/// each one into the enum it belongs to, so the declaration reads like the row it
/// replaces and the item it builds holds no string. A field that is missing, a
/// word that is not in the vocabulary, and a value that is not a literal are all
/// compile errors on this line.
///
/// ```ignore
/// cell! {
///     row: "add",
///     column: "commutative",
///     state: "proved",
///     evidence: [none("add_comm")],
///     risk: "-",
///     shape: "-",
///     note: "-",
/// }
/// ```
macro_rules! cell {
    (
        unit: $unit:literal,
        column: $column:literal,
        state: $state:literal,
        evidence: [$($piece:expr),* $(,)?],
        risk: $risk:literal,
        shape: $shape:literal,
        note: $note:literal $(,)?
    ) => {
        const _: $crate::claims::Cell = $crate::claims::Cell {
            unit: $crate::claims::unit($unit),
            column: $crate::claims::column($column),
            state: $crate::claims::state($state),
            evidence: &[$($piece),*],
            risk: $crate::claims::risk($risk),
            shape: $crate::claims::shape($shape),
            note: $note,
        };
    };
}

pub(crate) use cell;

/// Whether the row's operation has a bound, and what that rests on.
///
/// The column exists because of the eleven defects fixed on 12 December: every
/// one was a value from the stream reaching a use - a shift, a sum, an index, a
/// cast - before anything checked its bound. The matrix asked whether a law held
/// and never asked whether the numbers the law is stated about fit where they are
/// written, so the whole class was invisible to it.
///
/// `proven` names the lemma in `bounds` that states the bound; `none` says the
/// tree has no such lemma, which is a finding about the tree and not a gap in the
/// page; `not-a-shape` says the row produces no value for a bound to be about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bound {
    Proven,
    None,
    NotAShape,
}

/// One row's bound, as `row_bound!` writes it.
pub struct RowBound {
    pub row: Row,
    pub bound: Bound,
    /// The lemma that proves the bound, or the reason there is none.
    pub why: &'static str,
}

/// Write one row's bound, beside the row's cells.
#[macro_export]
macro_rules! row_bound {
    (row: $row:literal, bound: $bound:literal, why: $why:literal $(,)?) => {
        const _: $crate::claims::RowBound = $crate::claims::RowBound {
            row: $crate::claims::row($row),
            bound: $crate::claims::bound($bound),
            why: $why,
        };
    };
}

/// The three answers a row can give about a bound.
pub const fn bound(name: &'static str) -> Bound {
    if same(name, "proven") {
        Bound::Proven
    } else if same(name, "none") {
        Bound::None
    } else if same(name, "not-a-shape") {
        Bound::NotAShape
    } else {
        panic!("a row's bound is one of proven, none, not-a-shape")
    }
}

// The six rows, and what the tree has for each. `why` is the lemma or the reason
// there is none.

row_bound! {
    row: "add",
    bound: "proven",
    why: "bounds::sum_fits: a sum of two values under their tops stays inside the field",
}

row_bound! {
    row: "mul",
    bound: "proven",
    why: "bounds::mul_fits: a product of two values under their tops stays inside the field",
}

row_bound! {
    row: "le",
    bound: "not-a-shape",
    why: "`Le(a, b, k)` is a relation with a witness: it produces no value, so no bound is a property of it",
}

row_bound! {
    row: "divmod",
    bound: "proven",
    why: "bounds::divmod_bounds: the quotient is at most the dividend and the remainder is strictly below the divisor, from DivMod alone",
}

row_bound! {
    row: "pow",
    bound: "proven",
    why: "bounds::shift_fits: the exponent a shift can take, which is the power's size",
}

row_bound! {
    row: "z",
    bound: "none",
    why: "`ZEq(a, b, c, d)` is an equation between numerals and `z.rs` states no bound on their size",
}
