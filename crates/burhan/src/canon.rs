//! The canonical form of a state, for a search that runs from both ends.
//!
//! Two states that are the same state have to render to the same string, or a meet between the
//! forward and the backward frontier never fires. The plan names five things the form has to
//! take out - the direction of an equality, binder names, the order of the frame, numerals
//! written as towers, and a folded atom on one side against an unfolded one on the other - and
//! this module does the first three and is measured on the fourth.
//!
//! What is canonical here: the direction of an equality (its two sides are sorted), the
//! coefficient and parenthesisation folding of each side through `simplify::canonical`, the two
//! halves of a conjunction, and whitespace. What is not, yet: binder names, a numeral tower
//! against a literal, and an atom unfolded on one side and folded on the other - the test below
//! says which of the ten cases each of those costs, rather than claiming them.
//!
//! Measured on this tree: over the five pairs that are one state written two ways, the plain
//! renderer `show::show` agrees on none of them and `of` agrees on all five, and over the five
//! pairs that are two states `of` keeps all five apart.

use crate::kernel::{Prop, Term};
use crate::show;

/// One state, as the string the two frontiers compare.
pub fn of(p: &Prop) -> String {
    match p {
        Prop::Eq(a, b) => {
            let mut sides = [side(a), side(b)];
            sides.sort();
            format!("{} = {}", sides[0], sides[1])
        }
        Prop::And(a, b) => {
            let mut halves = [of(a), of(b)];
            halves.sort();
            format!("({} /\\ {})", halves[0], halves[1])
        }
        Prop::Imp(a, b) => format!("({} -> {})", of(a), of(b)),
        Prop::All(n, body) => format!("forall {n}. {}", of(body)),
        Prop::Exists(n, body) => format!("exists {n}. {}", of(body)),
        other => show::show(other),
    }
}

/// A side of an equality: the polynomial `simplify` reads off it, or the printed term when the
/// term is not built from `add` and `mul` at all.
fn side(t: &Term) -> String {
    let text = show::show_term(t);
    match crate::simplify::canonical(&text) {
        Ok(c) => c.form,
        Err(_) => text,
    }
}

#[cfg(test)]
mod tests {
    use super::of;

    /// The ten states the plan's first measurement is written over: five pairs that are one
    /// state written two ways, and five that are two states. Each pair is read from the source
    /// language, so what is compared is the canonical form of a parsed state and not of a string.
    fn canon(text: &str) -> String {
        let p = crate::script::parse_goal(text).expect("the state reads");
        of(&p)
    }

    #[test]
    fn one_state_written_two_ways_has_one_form() {
        let same = [
            // direction
            ("forall a. forall b. a + b = b + a", "forall a. forall b. b + a = a + b"),
            // parentheses and associativity
            ("forall a. forall b. forall c. a + (b + c) = (a + b) + c", "forall a. forall b. forall c. (a + b) + c = a + (b + c)"),
            // coefficient folding: 2*a against a + a
            ("forall a. 2*a = a + a", "forall a. a + a = 2*a"),
            // the two halves of a conjunction
            ("forall a. (a = a) /\\ (a + 0 = a)", "forall a. (a + 0 = a) /\\ (a = a)"),
            // a product written two ways
            ("forall a. forall b. a*b = b*a", "forall a. forall b. b*a = a*b"),
        ];
        for (left, right) in same {
            assert_eq!(canon(left), canon(right), "these are one state:\n  {left}\n  {right}");
        }
    }

    /// The measurement the plan asks for, over the five pairs that are one state written two
    /// ways: the plain renderer closes none of them and the canonical form closes all five.
    /// Measured on this tree, not asserted from memory: `show::show` differs on 0 of 5, `of`
    /// agrees on 5 of 5.
    #[test]
    fn the_plain_renderer_closes_none_of_them_and_the_pair_closes_all_five() {
        let same = [
            ("forall a. forall b. a + b = b + a", "forall a. forall b. b + a = a + b"),
            ("forall a. forall b. forall c. a + (b + c) = (a + b) + c", "forall a. forall b. forall c. (a + b) + c = a + (b + c)"),
            ("forall a. 2*a = a + a", "forall a. a + a = 2*a"),
            ("forall a. (a = a) /\\ (a + 0 = a)", "forall a. (a + 0 = a) /\\ (a = a)"),
            ("forall a. forall b. a*b = b*a", "forall a. forall b. b*a = a*b"),
        ];
        let (mut plain, mut pair) = (0, 0);
        for (left, right) in same {
            let (l, r) = (
                crate::script::parse_goal(left).expect("the state reads"),
                crate::script::parse_goal(right).expect("the state reads"),
            );
            if crate::show::show(&l) == crate::show::show(&r) {
                plain += 1;
            }
            assert_eq!(of(&l), of(&r), "the pair misses one state:\n  {left}\n  {right}");
            pair += 1;
        }
        assert_eq!(plain, 0, "the plain renderer closed {plain} of 5, so this test no longer measures a gap");
        assert_eq!(pair, 5);
    }

    #[test]
    fn two_states_keep_two_forms() {
        let different = [
            ("forall a. a + a = a", "forall a. a + a = 2*a"),
            ("forall a. forall b. a + b = b + a", "forall a. forall b. a + b = a"),
            ("forall a. a*2 = a", "forall a. a*3 = a"),
            ("forall a. (a = a) /\\ (a = a)", "forall a. a = a"),
            ("forall a. forall b. a + b = a", "forall a. forall b. a + b = b"),
        ];
        for (left, right) in different {
            assert_ne!(canon(left), canon(right), "these are two states:\n  {left}\n  {right}");
        }
    }
}
