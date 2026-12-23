//! The random-point evaluation that some entries' notes cite.
//!
//! A few notes in `library.proofs` say the coefficients were checked at random
//! integers before the script was measured, because a wrong coefficient still closes
//! and the step count would then mean nothing. Those checks were scripts outside the
//! tree, so the note was the only record of them and the numbers in it could not be
//! re-derived by anybody.
//!
//! This module is the check. It reads an entry's own statement out of the library,
//! instantiates its variables at points from a generator written here, and evaluates
//! both sides of every equation in it. It is **not** a proof and does not claim to be
//! one: the entry is the proof, and this is the pre-check that catches a wrong
//! coefficient before the script is written.

use crate::kernel::{Prop, Term};

/// The generator: a 64-bit linear congruential sequence, the same numbers on every
/// machine and in every build, which is the whole reason it is written out here rather
/// than taken from somewhere else.
pub struct Points {
    state: u64,
    range: i128,
}

impl Points {
    /// A sequence from `seed` over `0..=range`.
    pub fn new(seed: u64, range: i128) -> Points {
        Points { state: seed, range }
    }

    /// The next value in the sequence.
    fn next_value(&mut self) -> i128 {
        // Numerical Recipes' constants: a full-period LCG on 64 bits.
        self.state = self
            .state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let wide = i128::from(self.state >> 33);
        wide % (self.range + 1)
    }

    /// `count` points, each one value per variable.
    pub fn take(&mut self, count: usize, vars: usize) -> Vec<Vec<i128>> {
        (0..count)
            .map(|_| (0..vars).map(|_| self.next_value()).collect())
            .collect()
    }
}

/// What a term evaluates to at a point, or `None` when the term is not arithmetic.
///
/// Only the operations the surface has for numerals are read: `add`, `mul`, `pow`, the
/// successor, and the two spellings of zero. A term this cannot read is not a term these
/// checks are about, and the caller is told rather than given a number.
pub fn eval(term: &Term, point: &[i128], vars: &[&str]) -> Option<i128> {
    match term {
        Term::Lit(n) => Some(*n as i128),
        Term::Var(name) => {
            let at = vars.iter().position(|v| *v == name.as_str())?;
            point.get(at).copied()
        }
        Term::Name(name) if name == "zero" => Some(0),
        Term::Succ(inner) => Some(eval(inner, point, vars)? + 1),
        Term::Neg(inner) => Some(-eval(inner, point, vars)?),
        // Truncated: the value of `Sub(a, b)` is `a - b` and `0` when `b` is larger,
        // which is what the kernel's own reduction says.
        Term::Sub(a, b) => Some((eval(a, point, vars)? - eval(b, point, vars)?).max(0)),
        // A binder is not arithmetic: this reader has no number for one.
        Term::Lam(..) => None,
        Term::App(head, args) => {
            let Term::Name(name) = head.as_ref() else {
                return None;
            };
            match (name.as_str(), args.as_slice()) {
                ("add", [a, b]) => Some(eval(a, point, vars)? + eval(b, point, vars)?),
                ("mul", [a, b]) => Some(eval(a, point, vars)? * eval(b, point, vars)?),
                ("pow", [a, b]) => {
                    let base = eval(a, point, vars)?;
                    let exponent = eval(b, point, vars)?;
                    if !(0..=64).contains(&exponent) {
                        return None;
                    }
                    let mut out: i128 = 1;
                    for _ in 0..exponent {
                        out = out.checked_mul(base)?;
                    }
                    Some(out)
                }
                _ => None,
            }
        }
        Term::Name(_) => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// Whether every equation in a proposition holds at a point.
///
/// The binders are read as the variables they bind, in the order the statement names
/// them, so the point is one value per binder. A connective that is not an equation -
/// a disjunction, an existential, a `false` - answers `None`: this check evaluates
/// equations, and saying "it holds" about a statement it cannot read would be worse
/// than saying nothing.
pub fn holds<'a>(prop: &'a Prop, point: &[i128], vars: &mut Vec<&'a str>) -> Option<bool> {
    match prop {
        Prop::All(name, body) => {
            vars.push(name.as_str());
            let answer = holds(body, point, vars);
            vars.pop();
            answer
        }
        // A typed binder takes one value per point, the same way an untyped one
        // does here: this check reads equations over the points it was handed, and
        // which type the binder named does not change the position it takes.
        Prop::AllTy(name, _, body) => {
            vars.push(name.as_str());
            let answer = holds(body, point, vars);
            vars.pop();
            answer
        }
        Prop::Eq(a, b) => Some(eval(a, point, vars)? == eval(b, point, vars)?),
        Prop::And(a, b) => Some(holds(a, point, vars)? && holds(b, point, vars)?),
        Prop::Imp(a, b) => Some(!holds(a, point, vars)? || holds(b, point, vars)?),
        Prop::Exists(_, _) | Prop::Or(_, _) | Prop::False | Prop::Call(_, _) => None,
    }
}

/// The variables a proposition binds, in order.
pub fn binders(prop: &Prop) -> Vec<&str> {
    match prop {
        Prop::All(name, body) => {
            let mut out = vec![name.as_str()];
            out.extend(binders(body));
            out
        }
        Prop::AllTy(name, _, body) => {
            let mut out = vec![name.as_str()];
            out.extend(binders(body));
            out
        }
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            let mut out = binders(a);
            out.extend(binders(b));
            out
        }
        Prop::Exists(name, body) => {
            let mut out = vec![name.as_str()];
            out.extend(binders(body));
            out
        }
        Prop::Eq(_, _) | Prop::False | Prop::Call(_, _) => Vec::new(),
    }
}

/// One entry's `goal:` line, read out of the library text.
pub fn goal_text<'a>(library: &'a str, name: &str) -> Option<&'a str> {
    let entry = library.split("=== ").find(|e| {
        e.starts_with(name) && (e[name.len()..].starts_with('\n') || e[name.len()..].starts_with("\r\n"))
    })?;
    // The goal is a line of the library the caller handed in, so it is handed back
    // as that line: the only caller parses it and drops it.
    entry
        .lines()
        .find_map(|l| l.strip_prefix("goal: "))
        .map(str::trim)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::script::parse_goal;

    /// The seed the notes name, so the numbers in them are this sequence's numbers.
    const SEED: u64 = 20_261_219;

    /// The values the points are drawn from: `0..=6`, because the surface's arithmetic
    /// is the naturals and a negative number is not one.
    const RANGE: i128 = 6;

    fn checked(name: &str, count: usize) -> (usize, usize, usize) {
        let library = include_str!("../library.proofs");
        let text = goal_text(library, name).expect("the entry states a goal");
        let goal = parse_goal(text).expect("the goal parses");
        let vars = binders(&goal);
        let mut points = Points::new(SEED, RANGE);
        let mut checked = 0;
        let mut failed = 0;
        let mut skipped = 0;
        for point in points.take(count, vars.len()) {
            checked += 1;
            match holds(&goal, &point, &mut Vec::new()) {
                Some(true) => {}
                Some(false) => failed += 1,
                // A point the evaluator cannot read - an overflow, a connective that
                // is not an equation - is not a point that failed, and counting it as
                // one would turn a limit of this checker into a claim about the entry.
                None => skipped += 1,
            }
        }
        (checked, failed, skipped)
    }

    /// The Strassen coefficients, evaluated where the note says they were.
    ///
    /// The note used to be the only record of this check: a script outside the tree
    /// evaluated the four entry identities at five hundred random integer points. The
    /// identities are the entry's own statement, read out of the library here, and the
    /// points are the sequence above - so the number in the note is this test's number.
    #[test]
    fn the_strassen_coefficients_hold_at_five_hundred_points() {
        let (checked, failed, skipped) = checked("strassen_2x2_seven_products", 500);
        println!(
            "spot: strassen_2x2_seven_products, {checked} points, {failed} failed, {skipped} skipped"
        );
        assert_eq!(checked, 500);
        assert_eq!(skipped, 0, "every point was evaluated");
        assert_eq!(failed, 0, "every one of the four entry identities holds");
    }

    /// The exterior algebra's antisymmetry, at the same count and the same range.
    #[test]
    fn the_antisymmetry_holds_at_five_hundred_points() {
        let (checked, failed, skipped) = checked("exterior_2gen_antisymmetry", 500);
        println!(
            "spot: exterior_2gen_antisymmetry, {checked} points, {failed} failed, {skipped} skipped"
        );
        assert_eq!(checked, 500);
        assert_eq!(skipped, 0);
        assert_eq!(failed, 0);
    }

    /// And the generator is a sequence, not a constant: two seeds give different points,
    /// and one seed gives the same points twice.
    #[test]
    fn the_generator_is_deterministic_and_moves() {
        let first = Points::new(SEED, RANGE).take(4, 2);
        let again = Points::new(SEED, RANGE).take(4, 2);
        assert_eq!(first, again, "the same seed is the same points");
        let other = Points::new(SEED + 1, RANGE).take(4, 2);
        assert_ne!(first, other, "a different seed is different points");
        assert!(
            first.iter().flatten().any(|v| *v != first[0][0]),
            "the sequence moves: {first:?}"
        );
    }
}
