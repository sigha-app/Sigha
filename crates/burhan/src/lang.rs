//! The algebra's words, as a surface over the tactics this tree already has.
//!
//! A proof is written with the operations the algebra has - a sum, a product, a power -
//! and with the steps that decide them. Those are the words here. Every one of them is a
//! name for something that already exists: `هوية` is `identity`, `بسّط` is `norm`, and
//! the three operations build the same `Term` nodes the surface writes with `+`, `*` and
//! `^`. Nothing in this module adds a rule, widens `TRUSTED`, or changes what a step
//! does - a word here is a spelling, and a spelling that meant something else would be a
//! second language.
//!
//! # Two layers, one table
//!
//! [`WORDS`] is the table, and both layers read it:
//!
//! - the parser (`source::parse_tactics`) turns a script word into the word it stands
//!   for, so `library.proofs` can be written with `هوية` where it says `identity`;
//! - the macros below are the Rust-side spelling, for a proof that is code.
//!
//! The table is one list because a word that means one thing in a script and another in
//! a Rust proof is two words, and a reader who met both would have no way to tell.
//!
//! # What each word is
//!
//! | word | in the algebra | the step it is |
//! | --- | --- | --- |
//! | `جمع` | the sum of two terms | `add`, the operation the surface writes `a + b` |
//! | `ضرب` | the product of two terms | `mul`, the operation the surface writes `a * b` |
//! | `قوة` | a power | `pow`, the operation the surface writes `a ^ b` |
//! | `هوية` | the identity decides the equation | `identity` |
//! | `بسّط` | reduce with the definitions | `norm` |
//! | `حالات` | the two constructors | `cases` |
//! | `فرض` | state a claim to use later | `have` |
//! | `استنتج` | spend an arrow on its premise | `imp_elim` |
//! | `عوّض` | substitute an equation everywhere | `subst` |
//! | `افترض` | take the premise as assumed | `intro` |
//! | `اقفل` | close the goal from the frame | `assumption` |
//!
//! The first three are terms and not steps: the algebra has two operations and a power,
//! and a step that "is" a sum would be a step nobody could run. The rest are steps, and
//! each one is the word the surface already had.

/// The algebra's word, and the word the surface already knows it as.
///
/// Order is the table above. A word whose second column is not a word
/// `source::parse_tactics` accepts is a word that parses to nothing, so the two lists are
/// checked against each other in `tests::every_word_reads_as_a_step_that_exists`.
pub const WORDS: &[(&str, &str)] = &[
    ("هوية", "identity"),
    ("بسّط", "norm"),
    ("حالات", "cases"),
    ("فرض", "have"),
    ("استنتج", "imp_elim"),
    ("عوّض", "subst"),
    ("افترض", "intro"),
    ("اقفل", "assumption"),
];

/// The surface word an algebra word stands for, or `None` when the word is not one.
pub fn canonical(word: &str) -> Option<&'static str> {
    WORDS.iter().find(|(algebra, _)| *algebra == word).map(|(_, surface)| *surface)
}

/// The sum of two terms: `add`, which the surface writes `a + b`.
///
/// A term and not a step: `جمع!(x, y)` is the `Term` the reader sees, so a proof that
/// states a sum writes it here and the equation is decided by `هوية!`.
#[macro_export]
macro_rules! جمع {
    ($a:expr, $b:expr $(,)?) => {
        $crate::kernel::Term::call("add", ::std::vec![$a, $b])
    };
}

/// The product of two terms: `mul`, which the surface writes `a * b`.
#[macro_export]
macro_rules! ضرب {
    ($a:expr, $b:expr $(,)?) => {
        $crate::kernel::Term::call("mul", ::std::vec![$a, $b])
    };
}

/// A power: `pow`, which the surface writes `a ^ b`.
#[macro_export]
macro_rules! قوة {
    ($a:expr, $b:expr $(,)?) => {
        $crate::kernel::Term::call("pow", ::std::vec![$a, $b])
    };
}

/// The identity decides the equation: `identity`, the kernel's own computation.
///
/// The rule the algebra's equations are proved with, and the one that needs nothing
/// assumed: `هوية!(env, goal)` is `kernel::identity` and no more.
#[macro_export]
macro_rules! هوية {
    ($env:expr, $goal:expr $(,)?) => {
        $crate::kernel::identity($env, $goal)
    };
}

/// Close the theorem over its binders: `all_intro`, repeated - the step a proof ends with.
///
/// It is the same shape as `close!`, because it is the same step: `اقفل!(t, "x", "y")`
/// generalises `t` over `y` and then `x`.
#[macro_export]
macro_rules! اقفل {
    ($t:expr, $($name:expr),+ $(,)?) => {
        $crate::close!($t, $($name),+)
    };
}

/// Assume a proposition and hand the proof to what consumes it: `assume`, and nothing
/// discharged.
///
/// The same shape as `given!`: a proof that takes a premise as assumed and decides what
/// the hypothesis is for.
#[macro_export]
macro_rules! افترض {
    ($hyp:expr, |$h:ident| $body:block) => {
        $crate::given!($hyp, |$h| $body)
    };
}

#[cfg(test)]
mod tests {
    use super::canonical;

    /// Every word in the table parses to exactly what the surface word parses to.
    ///
    /// Compared as parsed values and not as text: a word that reads to a different step
    /// than the one it names would be a second language, and the comparison has to see
    /// the step and not the spelling. A word that needs an argument - `فرض` is `have`,
    /// which wants a name and a statement - is compared on its refusal too: the two
    /// spellings refuse the same way, or one of them means something else.
    #[test]
    fn every_word_reads_as_the_step_it_names() {
        for (algebra, surface) in super::WORDS {
            assert_eq!(canonical(algebra), Some(*surface), "`{algebra}` does not read back");
            let script = |word: &str| {
                let text = format!("script 1\ngoal: forall a. a = a\nsteps:\n  {word}\n");
                crate::script::parse_text(&text)
            };
            match (script(algebra), script(surface)) {
                (Ok(read_algebra), Ok(read_surface)) => assert_eq!(
                    read_algebra, read_surface,
                    "`{algebra}` and `{surface}` are different steps"
                ),
                (Err(read_algebra), Err(read_surface)) => assert_eq!(
                    read_algebra.to_string(), read_surface.to_string(),
                    "`{algebra}` and `{surface}` refuse differently"
                ),
                (read_algebra, read_surface) => panic!(
                    "`{algebra}` reads one way and its word `{surface}` the other: {} against {}",
                    read_algebra.is_ok(),
                    read_surface.is_ok()
                ),
            }
        }
    }

    /// The proof the words are for: an entry of the library written with the algebra's
    /// words is the same proof, at the same cost. `circle_parametrisation` is the entry
    /// with two steps - the binder and the identity - so the rewritten script is
    /// `افترض t` then `هوية`, and the number has to be the number.
    #[test]
    fn the_algebra_words_prove_the_same_statement_at_the_same_cost() {
        let original = "script 1\n\
             goal: forall t. (1 + t*t*t*t + 4*(t*t)) - (2*(t*t)) = (1 + 2*(t*t) + t*t*t*t) - (0*0)\n\
             steps:\n  intros\n  identity\n";
        let algebra = "script 1\n\
             goal: forall t. (1 + t*t*t*t + 4*(t*t)) - (2*(t*t)) = (1 + 2*(t*t) + t*t*t*t) - (0*0)\n\
             steps:\n  افترض t\n  هوية\n";
        let env = crate::kernel::Env::nat();
        let before = crate::kernel::run_script(&env, original);
        let after = crate::kernel::run_script(&env, algebra);
        assert!(before.is_ok(), "the entry's own script does not close: {:?}", before.err());
        assert!(after.is_ok(), "the algebra script does not close: {:?}", after.err());
        let (Ok(before), Ok(after)) = (before, after) else { return };
        assert_eq!(before.steps(), 2, "the entry is two steps");
        assert_eq!(after.steps(), before.steps(), "the words changed the cost");
        assert_eq!(after.concl(), before.concl(), "the words changed the statement");
    }
}
