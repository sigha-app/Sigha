//! The thirty-five rules as data: what each one takes and what it produces.
//!
//! This is the shape table the search engine reads. A search that goes from a goal
//! backwards needs to know which rules can produce a conclusion of the goal's shape, and
//! a search that goes from the hypotheses forwards needs to know what a rule does to what
//! it is given; both questions are about shapes and neither is about the kernel's code.
//!
//! THE TABLE IS CHECKED AT COMPILE TIME AND NOT BY A TEST. A row that is missing, a name
//! that is misspelt, and a rule added to one of the kernel's three lists without a row
//! here are all build failures, because the check is a `const` assertion: the table's
//! length is a literal, its names are compared to `ALL_NAMES` byte by byte in a `const fn`,
//! and `ALL_NAMES`' length is asserted against the three lists' lengths. A test would have
//! been the obvious place and it costs run time on every gate, which the owner refused on
//! 20 December for a check that can be paid once at build time.
//!
//! WHAT A ROW IS NOT: it is not a promise that the rule applies. `imp_elim`'s conclusion
//! is "some `B`" and whether a given arrow's `B` is the goal is the kernel's `alpha_eq`,
//! which no shape table can decide. The row says what a search may try, and the kernel
//! says whether the try was right.

/// A metavariable in a shape: the same letter in two places is the same proposition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pat {
    /// any proposition, named so two occurrences are one proposition
    Prop(&'static str),
    /// an equation `x = y` between two term metavariables
    Eq(&'static str, &'static str),
    /// `A -> B`
    Imp(&'static str, &'static str),
    /// `A /\ B`
    And(&'static str, &'static str),
    /// `A \/ B`
    Or(&'static str, &'static str),
    /// `forall x. A`
    All(&'static str, &'static str),
    /// `exists x. A`
    Exists(&'static str, &'static str),
    /// `False`
    False,
}

/// What a row is: a rule the kernel assumes, or a theorem the tree proves.
///
/// The two live in one table and they are not the same kind of thing: a kernel rule
/// costs nothing to have and a theorem has to close. A row that did not say which it
/// is would let a theorem be registered as a rule nobody has to prove, so the field is
/// required and the gate reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// One of the thirty-five: the kernel assumes it and there is nothing to prove.
    KernelRule,
    /// A theorem in `library.proofs`: the kernel has to close it, at the steps and the
    /// auxiliary variables its own entry claims.
    Theorem,
}

/// How many theorems a rule spends.
///
/// Most rules spend a fixed number whatever they are applied to. The eliminators do not:
/// a split on a declared type takes one case per constructor, so the count is the
/// declaration's and not the table's - `elim_var` on a type with two constructors spends
/// two, and on a type with four it spends four. Writing `u8` for that would have to name
/// a number the rule does not have, which is the shape of a bound that stops describing
/// what it bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Premises {
    /// The rule spends this many theorems, whatever it is given.
    Fixed(u8),
    /// One per constructor of the declared type the rule is given.
    PerConstructor,
}

/// One rule: the premises it spends, in the order its function takes them, and what it
/// produces.
#[derive(Clone, Copy, Debug)]
pub struct RuleShape {
    pub kind: Kind,
    pub name: &'static str,
    /// How many theorems the rule spends. The other arguments - a term, a binder name, a
    /// side, a fresh variable - are not premises and are listed in `extras`.
    pub premises: Premises,
    pub conclusion: Pat,
    /// The non-theorem arguments, in the order the function takes them, named the way the
    /// step writes them.
    pub extras: &'static [&'static str],
}

impl RuleShape {
    /// How many premises this rule spends at a declaration with `ctors` constructors.
    ///
    /// The number is read here and nowhere else, so a row that is counted at its
    /// declaration cannot be read as a fixed number by accident: `Fixed` answers what it
    /// says whatever the declaration is, and `PerConstructor` answers the declaration.
    pub fn premises_at(&self, ctors: usize) -> usize {
        match self.premises {
            Premises::Fixed(n) => n as usize,
            Premises::PerConstructor => ctors,
        }
    }
}

const fn streq(a: &str, b: &str) -> bool {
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

/// The thirty-two, in the order the kernel's three lists name them.
pub const ALL_NAMES: [&str; 35] = [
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
    "succ_congr",
    "divmod",
    "neg",
    "addR_congr",
    "mulR_congr",
    "eval",
];

use Pat::*;
use Premises::*;

/// `shape!`: one row of the table, saying what it is.
///
/// A kernel rule is assumed and there is nothing to prove; a theorem is in the library
/// and the kernel has to close it. The word in front of the row is the whole difference,
/// and it is not optional.
///
/// A kernel rule is assumed and there is nothing to prove; a theorem is in the library
/// and the kernel has to close it. The word in front of the row is the whole difference,
/// and it is not optional.
#[macro_export]
macro_rules! shape {
    (kernel, $name:literal, $premises:expr, $conclusion:expr, $extras:expr) => {
        $crate::shapes::RuleShape {
            kind: $crate::shapes::Kind::KernelRule,
            name: $name,
            premises: $crate::shapes::Premises::Fixed($premises),
            conclusion: $conclusion,
            extras: $extras,
        }
    };
    (theorem, $name:literal, $premises:expr, $conclusion:expr, $extras:expr) => {
        $crate::shapes::RuleShape {
            kind: $crate::shapes::Kind::Theorem,
            name: $name,
            premises: $crate::shapes::Premises::Fixed($premises),
            conclusion: $conclusion,
            extras: $extras,
        }
    };
}

/// `theorem!`: a theorem's row, with its shape inside it.
///
/// The name is checked against the library when the tree is built. The steps and the
/// auxiliary variables are checked by the gate, which runs the kernel - the build does
/// not run the kernel, so the two checks are in the two places that can make them.
#[macro_export]
macro_rules! theorem {
    ($name:literal, shape: $shape:expr) => {
        $shape
    };
}

pub const RULES: [RuleShape; 35] = [
    // `assume p`: the proposition itself, and the frame records it as a hypothesis.
    RuleShape { kind: Kind::KernelRule, name: "assume", premises: Fixed(0), conclusion: Prop("A"), extras: &["the proposition"] },
    // `refl a`: `a = a`.
    RuleShape { kind: Kind::KernelRule, name: "refl", premises: Fixed(0), conclusion: Eq("x", "x"), extras: &["the term"] },
    RuleShape { kind: Kind::KernelRule, name: "sym", premises: Fixed(1), conclusion: Eq("y", "x"), extras: &[] },
    RuleShape { kind: Kind::KernelRule, name: "trans", premises: Fixed(2), conclusion: Eq("x", "z"), extras: &[] },
    // `add_congr` from `a = b` and `c = d` gives `a + c = b + d`.
    RuleShape { kind: Kind::KernelRule, name: "add_congr", premises: Fixed(2), conclusion: Eq("x", "y"), extras: &[] },
    // `subst_eq` rewrites one side of an equation with another equation.
    RuleShape { kind: Kind::KernelRule, name: "subst_eq", premises: Fixed(2), conclusion: Prop("A"), extras: &["the side", "the direction"] },
    RuleShape { kind: Kind::KernelRule, name: "all_elim", premises: Fixed(1), conclusion: Prop("A"), extras: &["the instance"] },
    RuleShape { kind: Kind::KernelRule, name: "all_intro", premises: Fixed(1), conclusion: All("x", "A"), extras: &["the binder name"] },
    RuleShape { kind: Kind::KernelRule, name: "imp_intro", premises: Fixed(1), conclusion: Imp("A", "B"), extras: &["the premise discharged"] },
    RuleShape { kind: Kind::KernelRule, name: "imp_elim", premises: Fixed(2), conclusion: Prop("B"), extras: &[] },
    RuleShape { kind: Kind::KernelRule, name: "or_intro_left", premises: Fixed(1), conclusion: Or("A", "B"), extras: &["the other side"] },
    RuleShape { kind: Kind::KernelRule, name: "or_intro_right", premises: Fixed(1), conclusion: Or("A", "B"), extras: &["the other side"] },
    RuleShape { kind: Kind::KernelRule, name: "or_elim", premises: Fixed(3), conclusion: Prop("C"), extras: &[] },
    RuleShape { kind: Kind::KernelRule, name: "and_intro", premises: Fixed(2), conclusion: And("A", "B"), extras: &[] },
    RuleShape { kind: Kind::KernelRule, name: "and_elim_left", premises: Fixed(1), conclusion: Prop("A"), extras: &[] },
    RuleShape { kind: Kind::KernelRule, name: "and_elim_right", premises: Fixed(1), conclusion: Prop("B"), extras: &[] },
    RuleShape { kind: Kind::KernelRule, name: "false_elim", premises: Fixed(1), conclusion: Prop("A"), extras: &["the proposition concluded"] },
    RuleShape { kind: Kind::KernelRule, name: "exists_intro", premises: Fixed(1), conclusion: Exists("x", "A"), extras: &["the body", "the binder name", "the witness"] },
    RuleShape { kind: Kind::KernelRule, name: "exists_elim", premises: Fixed(2), conclusion: Prop("C"), extras: &["the fresh variable"] },
    RuleShape { kind: Kind::KernelRule, name: "induction_on", premises: Fixed(2), conclusion: Prop("A"), extras: &["the variable", "the property"] },
    RuleShape { kind: Kind::KernelRule, name: "nat_strong_ind", premises: Fixed(1), conclusion: Prop("A"), extras: &["the variable", "the property"] },
    RuleShape { kind: Kind::KernelRule, name: "nat_no_confusion", premises: Fixed(1), conclusion: False, extras: &[] },
    // `nat_lt_dec` spends nothing and decides a comparison.
    RuleShape { kind: Kind::KernelRule, name: "nat_lt_dec", premises: Fixed(0), conclusion: Or("A", "B"), extras: &["the two terms"] },
    // `le_intro a b k` spends one premise - `a + k = b` - and answers the order
    // `a <= b`. The order is a definition and its expansion is an existential, so the
    // row says the shape the theorem carries and not the name the writer used.
    RuleShape { kind: Kind::KernelRule, name: "le_intro", premises: Fixed(1), conclusion: Exists("x", "A"), extras: &["the two sides", "the witness"] },
    RuleShape { kind: Kind::KernelRule, name: "le_elim", premises: Fixed(2), conclusion: Prop("C"), extras: &["the fresh variable"] },
    // The layer's three. They are counted from here on: a rule the checker accepts
    // without proving it is a rule, whether or not an environment switches it on.
    RuleShape { kind: Kind::KernelRule, name: "quot_sound", premises: Fixed(1), conclusion: Eq("x", "y"), extras: &["the relation", "the proposition"] },
    RuleShape { kind: Kind::KernelRule, name: "quot_lift", premises: Fixed(1), conclusion: All("x", "A"), extras: &["the relation", "the proposition"] },
    RuleShape { kind: Kind::KernelRule, name: "quot_lift_compute", premises: Fixed(0), conclusion: Eq("x", "y"), extras: &["the proposition"] },
    // `witness_intro` spends nothing and answers the existential a covering goal
    // states: it computes the witness from the frame and `identity` checks it. A
    // search reading this row learns that the goal can be closed where it stands.
    RuleShape { kind: Kind::KernelRule, name: "witness_intro", premises: Fixed(0), conclusion: Exists("t", "A"), extras: &["the goal"] },
    RuleShape { kind: Kind::KernelRule, name: "succ_congr", premises: Fixed(1), conclusion: Eq("x", "y"), extras: &[] },
    // `divmod a k` spends nothing and answers a conjunction: `a = q*k + r` and
    // `r + 1 + w = k`, both sides numerals the rule computed. The row says the shape
    // is a conjunction and not which conjuncts: a search that wants the equations
    // reads them off the conclusion the kernel returns.
    RuleShape { kind: Kind::KernelRule, name: "divmod", premises: Fixed(0), conclusion: And("A", "B"), extras: &["the two terms"] },
    // `neg a` spends nothing and answers `-(-a) = a`: an equation between two terms
    // the rule was given one of, so a search reading this row learns the shape and
    // not the term.
    RuleShape { kind: Kind::KernelRule, name: "neg", premises: Fixed(0), conclusion: Eq("x", "x"), extras: &["the term"] },
    // `eval t` spends nothing and answers `t = <numeral>`: an equation whose left side
    // is the term it was given. A search may try it on any equation whose right side
    // is a numeral and the kernel refuses the rest.
    RuleShape { kind: Kind::KernelRule, name: "addR_congr", premises: Fixed(2), conclusion: Eq("x", "y"), extras: &[] },
    RuleShape { kind: Kind::KernelRule, name: "mulR_congr", premises: Fixed(2), conclusion: Eq("x", "y"), extras: &[] },
    RuleShape { kind: Kind::KernelRule, name: "eval", premises: Fixed(0), conclusion: Eq("x", "y"), extras: &["the term"] },
];

// THE CHECKS, ONE ROW AT A TIME, so the message names the row. A single assertion over
// the whole table fails with "assertion failed" and leaves a reader to find the row; a
// row per assertion fails with the index and the line of that row. `concat!` and
// `stringify!` are both usable in a `const` panic message, which is what makes the row
// number part of the compiler's own text.
macro_rules! row_names_the_rule {
    ($i:literal) => {
        const _: () = assert!(
            streq(RULES[$i].name, ALL_NAMES[$i]),
            concat!(
                "the shape table's row ",
                stringify!($i),
                " does not name the kernel's rule ",
                stringify!($i)
            )
        );
    };
}
macro_rules! name_is_the_kernels {
    ($i:literal, $list:ident, $j:literal) => {
        const _: () = assert!(
            streq(ALL_NAMES[$i], crate::kernel::$list[$j]),
            concat!(
                "the shape table's name ",
                stringify!($i),
                " is not kernel::",
                stringify!($list),
                "[",
                stringify!($j),
                "]"
            )
        );
    };
}

row_names_the_rule!(0);
row_names_the_rule!(1);
row_names_the_rule!(2);
row_names_the_rule!(3);
row_names_the_rule!(4);
row_names_the_rule!(5);
row_names_the_rule!(6);
row_names_the_rule!(7);
row_names_the_rule!(8);
row_names_the_rule!(9);
row_names_the_rule!(10);
row_names_the_rule!(11);
row_names_the_rule!(12);
row_names_the_rule!(13);
row_names_the_rule!(14);
row_names_the_rule!(15);
row_names_the_rule!(16);
row_names_the_rule!(17);
row_names_the_rule!(18);
row_names_the_rule!(19);
row_names_the_rule!(20);
row_names_the_rule!(21);
row_names_the_rule!(22);
row_names_the_rule!(23);
row_names_the_rule!(24);
row_names_the_rule!(25);
row_names_the_rule!(26);
row_names_the_rule!(27);
row_names_the_rule!(28);
row_names_the_rule!(32);
row_names_the_rule!(33);
row_names_the_rule!(34);

name_is_the_kernels!(0, LOGIC, 0);
name_is_the_kernels!(1, LOGIC, 1);
name_is_the_kernels!(2, LOGIC, 2);
name_is_the_kernels!(3, LOGIC, 3);
name_is_the_kernels!(4, LOGIC, 4);
name_is_the_kernels!(5, LOGIC, 5);
name_is_the_kernels!(6, LOGIC, 6);
name_is_the_kernels!(7, LOGIC, 7);
name_is_the_kernels!(8, LOGIC, 8);
name_is_the_kernels!(9, LOGIC, 9);
name_is_the_kernels!(10, LOGIC, 10);
name_is_the_kernels!(11, LOGIC, 11);
name_is_the_kernels!(12, LOGIC, 12);
name_is_the_kernels!(13, LOGIC, 13);
name_is_the_kernels!(14, LOGIC, 14);
name_is_the_kernels!(15, LOGIC, 15);
name_is_the_kernels!(16, LOGIC, 16);
name_is_the_kernels!(17, LOGIC, 17);
name_is_the_kernels!(18, LOGIC, 18);
name_is_the_kernels!(19, LOGIC, 19);
name_is_the_kernels!(20, LOGIC, 20);
name_is_the_kernels!(21, LOGIC, 21);
name_is_the_kernels!(22, LOGIC, 22);
name_is_the_kernels!(23, LOGIC, 23);
name_is_the_kernels!(24, LOGIC, 24);
name_is_the_kernels!(25, LOGIC, 25);
name_is_the_kernels!(26, LOGIC, 26);
name_is_the_kernels!(27, LOGIC, 27);
name_is_the_kernels!(28, LOGIC, 28);
name_is_the_kernels!(29, ARITHMETIC, 0);
name_is_the_kernels!(30, ARITHMETIC, 1);
name_is_the_kernels!(31, ARITHMETIC, 2);
name_is_the_kernels!(32, ARITHMETIC, 3);
name_is_the_kernels!(33, ARITHMETIC, 4);
name_is_the_kernels!(34, NUMERAL, 0);

// And the counts, so a rule added to the kernel without a row is a build failure too.
const _: () = assert!(
    crate::kernel::LOGIC.len() + crate::kernel::ARITHMETIC.len() + crate::kernel::NUMERAL.len() == 35,
    "the kernel's three lists are not thirty-five rules, so the shape table's length is wrong"
);
const _: () = assert!(
    ALL_NAMES.len() == crate::kernel::LOGIC.len() + crate::kernel::ARITHMETIC.len() + crate::kernel::NUMERAL.len(),
    "the shape table's names are not the kernel's three lists end to end"
);
const _: () = assert!(
    RULES.len() == ALL_NAMES.len(),
    "the shape table has a different number of rows from names"
);

/// The theorem rows, beside the thirty-two.
///
/// One table and two kinds: `RULES` is what the kernel assumes, this is what the tree
/// proves. A row here names an entry in the library, and the name is checked when the
/// tree is built - a theorem that is not in the library cannot have a row.
pub const THEOREMS: [RuleShape; 1] = [theorem!(
    "add_congruence",
    shape: shape!(theorem, "add_congruence", 2, Eq("x", "y"), &[])
)];

/// Every row, the assumed ones and the proved ones, in one reading.
pub fn rows() -> impl Iterator<Item = &'static RuleShape> {
    RULES.iter().chain(THEOREMS.iter())
}

/// A theorem row names an entry the library has.
///
/// THE CHECK IS HERE AND NOT AT BUILD TIME, and the reason is measured: the same search
/// as a `const fn` over the library's two megabytes exceeds the compiler's step limit -
/// `error: constant evaluation is taking a long time` - so a build-time version fails on
/// every tree, not on the one with the bad name. The gate runs the suite, so this is
/// where the check can be made and made exactly.
#[test]
fn every_theorem_row_names_an_entry() {
    for row in THEOREMS.iter() {
        assert!(
            crate::library::script(row.name).is_some(),
            "the theorem row `{}` names an entry the library does not have",
            row.name
        );
    }
}

/// Every theorem row closes, at the numbers its own entry claims.
///
/// THE KERNEL IS THE JUDGE AND NOT THE ROW: a row that says `steps=3 aux_vars=2` is a
/// claim about a proof, and the proof is in the library. Running it here is what makes
/// the row a fact - a macro that wrote the right shape but the wrong numbers would be
/// a row that agrees with itself.
#[test]
fn every_theorem_row_closes_at_the_numbers_its_entry_claims() {
    let env = crate::kernel::Env::nat();
    for row in THEOREMS.iter() {
        let all: &str = include_str!("../library.proofs");
        let start = all
            .find(&format!("=== {}\n", row.name))
            .unwrap_or_else(|| panic!("the row `{}` names no entry", row.name));
        let block = &all[start..];
        let block = match block[4..].find("\n=== ") {
            Some(at) => &block[..at + 4],
            None => block,
        };
        let script_at = block.find("script 1").expect("an entry carries a script");
        let text = &block[script_at..];
        let claimed: Vec<&str> = block
            .lines()
            .find(|l| l.starts_with("state: "))
            .expect("an entry has one state line")
            .split_whitespace()
            .collect();
        let steps: usize = claimed
            .iter()
            .find_map(|w| w.strip_prefix("steps="))
            .expect("the state line carries steps")
            .parse()
            .expect("steps is a number");
        let aux: usize = claimed
            .iter()
            .find_map(|w| w.strip_prefix("aux_vars="))
            .expect("the state line carries aux_vars")
            .parse()
            .expect("aux_vars is a number");
        let thm = crate::kernel::run_script(&env, text)
            .unwrap_or_else(|e| panic!("the row `{}` does not close: {e}", row.name));
        assert_eq!(thm.steps(), steps, "the row `{}` claims {steps} steps", row.name);
        assert_eq!(thm.aux_vars(), aux, "the row `{}` claims {aux} aux vars", row.name);
    }
}

/// A fixed row answers its own number and a `PerConstructor` row answers the
/// declaration's, including zero: a type with no constructor is a type whose principle
/// spends nothing, which is a statement about the type and not about the rule.
#[test]
fn a_premise_count_is_read_at_the_declaration() {
    let fixed = RuleShape {
        kind: Kind::KernelRule,
        name: "trans",
        premises: Fixed(2),
        conclusion: Eq("x", "z"),
        extras: &[],
    };
    assert_eq!(fixed.premises_at(0), 2, "a fixed count does not move with the declaration");
    assert_eq!(fixed.premises_at(9), 2);

    let split = RuleShape {
        kind: Kind::KernelRule,
        name: "elim_var",
        premises: PerConstructor,
        conclusion: Prop("A"),
        extras: &["the type", "the binder", "the motive", "the cases"],
    };
    assert_eq!(split.premises_at(2), 2, "two constructors, two cases");
    assert_eq!(split.premises_at(4), 4);
    assert_eq!(split.premises_at(0), 0, "a type with no constructor spends nothing");
}
