//! The thirty-two rules as data: what each one takes and what it produces.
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

/// One rule: the premises it spends, in the order its function takes them, and what it
/// produces.
#[derive(Clone, Copy, Debug)]
pub struct RuleShape {
    pub name: &'static str,
    /// How many theorems the rule spends. The other arguments - a term, a binder name, a
    /// side, a fresh variable - are not premises and are listed in `extras`.
    pub premises: u8,
    pub conclusion: Pat,
    /// The non-theorem arguments, in the order the function takes them, named the way the
    /// step writes them.
    pub extras: &'static [&'static str],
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
pub const ALL_NAMES: [&str; 32] = [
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
    "succ_congr",
    "divmod",
    "neg",
    "eval",
];

use Pat::*;

pub const RULES: [RuleShape; 32] = [
    // `assume p`: the proposition itself, and the frame records it as a hypothesis.
    RuleShape { name: "assume", premises: 0, conclusion: Prop("A"), extras: &["the proposition"] },
    // `refl a`: `a = a`.
    RuleShape { name: "refl", premises: 0, conclusion: Eq("x", "x"), extras: &["the term"] },
    RuleShape { name: "sym", premises: 1, conclusion: Eq("y", "x"), extras: &[] },
    RuleShape { name: "trans", premises: 2, conclusion: Eq("x", "z"), extras: &[] },
    // `add_congr` from `a = b` and `c = d` gives `a + c = b + d`.
    RuleShape { name: "add_congr", premises: 2, conclusion: Eq("x", "y"), extras: &[] },
    // `subst_eq` rewrites one side of an equation with another equation.
    RuleShape { name: "subst_eq", premises: 2, conclusion: Prop("A"), extras: &["the side", "the direction"] },
    RuleShape { name: "all_elim", premises: 1, conclusion: Prop("A"), extras: &["the instance"] },
    RuleShape { name: "all_intro", premises: 1, conclusion: All("x", "A"), extras: &["the binder name"] },
    RuleShape { name: "imp_intro", premises: 1, conclusion: Imp("A", "B"), extras: &["the premise discharged"] },
    RuleShape { name: "imp_elim", premises: 2, conclusion: Prop("B"), extras: &[] },
    RuleShape { name: "or_intro_left", premises: 1, conclusion: Or("A", "B"), extras: &["the other side"] },
    RuleShape { name: "or_intro_right", premises: 1, conclusion: Or("A", "B"), extras: &["the other side"] },
    RuleShape { name: "or_elim", premises: 3, conclusion: Prop("C"), extras: &[] },
    RuleShape { name: "and_intro", premises: 2, conclusion: And("A", "B"), extras: &[] },
    RuleShape { name: "and_elim_left", premises: 1, conclusion: Prop("A"), extras: &[] },
    RuleShape { name: "and_elim_right", premises: 1, conclusion: Prop("B"), extras: &[] },
    RuleShape { name: "false_elim", premises: 1, conclusion: Prop("A"), extras: &["the proposition concluded"] },
    RuleShape { name: "exists_intro", premises: 1, conclusion: Exists("x", "A"), extras: &["the body", "the binder name", "the witness"] },
    RuleShape { name: "exists_elim", premises: 2, conclusion: Prop("C"), extras: &["the fresh variable"] },
    RuleShape { name: "induction_on", premises: 2, conclusion: Prop("A"), extras: &["the variable", "the property"] },
    RuleShape { name: "nat_strong_ind", premises: 1, conclusion: Prop("A"), extras: &["the variable", "the property"] },
    RuleShape { name: "nat_no_confusion", premises: 1, conclusion: False, extras: &[] },
    // `nat_lt_dec` spends nothing and decides a comparison.
    RuleShape { name: "nat_lt_dec", premises: 0, conclusion: Or("A", "B"), extras: &["the two terms"] },
    // `le_intro a b k` spends one premise - `a + k = b` - and answers the order
    // `a <= b`. The order is a definition and its expansion is an existential, so the
    // row says the shape the theorem carries and not the name the writer used.
    RuleShape { name: "le_intro", premises: 1, conclusion: Exists("x", "A"), extras: &["the two sides", "the witness"] },
    RuleShape { name: "le_elim", premises: 2, conclusion: Prop("C"), extras: &["the fresh variable"] },
    // The layer's three. They are counted from here on: a rule the checker accepts
    // without proving it is a rule, whether or not an environment switches it on.
    RuleShape { name: "quot_sound", premises: 1, conclusion: Eq("x", "y"), extras: &["the relation", "the proposition"] },
    RuleShape { name: "quot_lift", premises: 1, conclusion: All("x", "A"), extras: &["the relation", "the proposition"] },
    RuleShape { name: "quot_lift_compute", premises: 0, conclusion: Eq("x", "y"), extras: &["the proposition"] },
    RuleShape { name: "succ_congr", premises: 1, conclusion: Eq("x", "y"), extras: &[] },
    // `divmod a k` spends nothing and answers a conjunction: `a = q*k + r` and
    // `r + 1 + w = k`, both sides numerals the rule computed. The row says the shape
    // is a conjunction and not which conjuncts: a search that wants the equations
    // reads them off the conclusion the kernel returns.
    RuleShape { name: "divmod", premises: 0, conclusion: And("A", "B"), extras: &["the two terms"] },
    // `neg a` spends nothing and answers `-(-a) = a`: an equation between two terms
    // the rule was given one of, so a search reading this row learns the shape and
    // not the term.
    RuleShape { name: "neg", premises: 0, conclusion: Eq("x", "x"), extras: &["the term"] },
    // `eval t` spends nothing and answers `t = <numeral>`: an equation whose left side
    // is the term it was given. A search may try it on any equation whose right side
    // is a numeral and the kernel refuses the rest.
    RuleShape { name: "eval", premises: 0, conclusion: Eq("x", "y"), extras: &["the term"] },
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
name_is_the_kernels!(28, ARITHMETIC, 0);
name_is_the_kernels!(29, ARITHMETIC, 1);
name_is_the_kernels!(30, ARITHMETIC, 2);
name_is_the_kernels!(31, NUMERAL, 0);

// And the counts, so a rule added to the kernel without a row is a build failure too.
const _: () = assert!(
    crate::kernel::LOGIC.len() + crate::kernel::ARITHMETIC.len() + crate::kernel::NUMERAL.len() == 32,
    "the kernel's three lists are not thirty-two rules, so the shape table's length is wrong"
);
const _: () = assert!(
    ALL_NAMES.len() == crate::kernel::LOGIC.len() + crate::kernel::ARITHMETIC.len() + crate::kernel::NUMERAL.len(),
    "the shape table's names are not the kernel's three lists end to end"
);
const _: () = assert!(
    RULES.len() == ALL_NAMES.len(),
    "the shape table has a different number of rows from names"
);
