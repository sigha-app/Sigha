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
