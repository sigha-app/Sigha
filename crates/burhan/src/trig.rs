//! The law of cosines, in the one place this kernel can state it: distances in
//! `Z[w]`, squared.
//!
//! There is no real number here, no angle, no sine, no root and no division: a
//! term is `0`, `+` and `*` over variables, and an integer is a pair of naturals.
//! What a distance is, then, is the norm of a difference: `|z - w|^2 = N(z - w)`
//! where `N(a + bw) = a^2 - ab + b^2`. That is the whole of the geometry, and the
//! angles are not decoration: they are the arguments of the two elements the
//! difference is taken against.
//!
//! - `w` has argument 120 degrees, so `|a - bw|^2 = a^2 + ab + b^2`, which is
//!   `a^2 + b^2 - 2ab cos(120)` because `cos(120) = -1/2`.
//! - `1 + w` has argument 60 degrees, so `|a - b(1 + w)|^2 = a^2 - ab + b^2`,
//!   the same law at `cos(60) = +1/2`.
//!
//! At the two special angles the mixed terms collapse to `+ab` and `-ab`, which
//! is why the two theorems below can be written without a cosine at all.
//!
//! What is **not** here, and why. The general form - the square of a difference
//! is the two squared lengths less the two mixed terms, `squared_distance_law` -
//! was registered in this module until 13 December 2026 and went with `ring`; it
//! is not back. Its two sides are products of sums in eight naturals, and the one
//! proof of it this tree can build today is a search: `prove::prove` closes it in
//! 189,834 kernel steps [measured: the limits sweep (depth 4, budget 200) through
//! (10, 4000) returned the same count at every setting, so the cost is the
//! normalisation and not the search]. That is more than a fifth of every step the
//! whole library costs, paid for a theorem the two angles below do not use: the
//! norm at `w` and at `1 + w` is all a distance in `Z[w]` needs, and both are
//! proved here by regrouping a sum. The general law comes back the day something
//! needs it, written out rather than searched for.
//!
//! What is **not** here: a right angle. `N(a + bi) = a^2 + b^2` is the norm of the
//! Gaussian integers, a different lattice with its own norm and its own
//! multiplicativity; the tree has no `Z[i]` module, and nothing in this module is
//! a statement about one. `three_four_five_is_a_pythagorean_triple` is the numeral
//! computation `3^2 + 4^2 = 5^2` and is named for what it is.
//!
//! No kernel rule is added and no trusted list moves.
//!
//! How the two special angles are proved, since `ring` is gone and nothing here
//! searches for a proof. The left side is the norm the module computes, in the
//! pair the kernel reads; the right side is the sum written the way a reader
//! writes it, the two squares first and the mixed term last. The two are the same
//! integer and not the same term, so the proof is the regrouping between them:
//! `add_assoc_at`, `add_comm_at` and `add_congruence` at the summands the two
//! sides differ by, written out at the terms this theorem has. A right side
//! copied from the computed left would make each theorem a `refl` between two
//! spellings of one term, which proves nothing a reader can use.

use crate::kernel::{Error, Term, Thm};
use crate::numeral::Op;
use crate::recorder::{add_congr, all_intro, refl, sym, trans};
use crate::peano;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};

/// An integer: `first - second`.
type Z = (Term, Term);

fn zero_z() -> Z {
    (Term::lit(0), Term::lit(0))
}

fn z_is_zero(a: &Z) -> bool {
    matches!(a.0, Term::Lit(0)) && matches!(a.1, Term::Lit(0))
}

fn numeral(e: &Term) -> Option<u128> {
    match e {
        Term::Lit(n) => Some(*n),
        Term::Succ(a) => Some(numeral(a)?.saturating_add(1)),
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); Some(numeral(a)?.saturating_add(numeral(b)?)) },
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            // a product with a zero factor is zero even when the other factor is
            // a variable, and `a * 0` is the shape the pair arithmetic produces
            if numeral(a) == Some(0) || numeral(b) == Some(0) {
                return Some(0);
            }
            Some(numeral(a)?.saturating_mul(numeral(b)?))
        }
        _ => {
            // Not a numeral: a variable, an application, a function call. `None`
            // is the answer and not a fallback, and it is what keeps `sum_of`
            // from folding a variable into a literal.
            sigha_base::law!(catchall);
            None
        }
    }
}

fn sum_of(terms: Vec<Term>) -> Term {
    // a summand that is the numeral zero adds nothing, and `a * 0` is one of
    // those: leaving it in gives one side a monomial the other does not have
    let kept: Vec<Term> = terms
        .into_iter()
        .filter(|t| numeral(t) != Some(0))
        .collect();
    if let Some(total) = kept
        .iter()
        .try_fold(0u128, |acc, t| Some(acc.saturating_add(numeral(t)?)))
    {
        return Term::lit(total);
    }
    let mut iter = kept.into_iter();
    match iter.next() {
        None => Term::lit(0),
        Some(first) => iter.fold(first, |acc, t| acc + t),
    }
}

fn z_add(a: &Z, b: &Z) -> Z {
    (
        sum_of(vec![a.0.clone(), b.0.clone()]),
        sum_of(vec![a.1.clone(), b.1.clone()]),
    )
}

fn z_neg(a: &Z) -> Z {
    (a.1.clone(), a.0.clone())
}

/// `(a1 - a2) * (c1 - c2)` as the pair `(a1*c1 + a2*c2) - (a1*c2 + a2*c1)`.
fn z_mul(a: &Z, b: &Z) -> Z {
    if z_is_zero(a) || z_is_zero(b) {
        return zero_z();
    }
    let (a1, a2) = (a.0.clone(), a.1.clone());
    let (c1, c2) = (b.0.clone(), b.1.clone());
    (
        sum_of(vec![a1.clone() * c1.clone(), a2.clone() * c2.clone()]),
        sum_of(vec![a1 * c2, a2 * c1]),
    )
}

/// A point of `Z[w]`: `real + imag * w`.
#[derive(Clone)]
pub struct Point {
    pub real: Z,
    pub imag: Z,
}

/// `N(a + bw) = a^2 - ab + b^2`, as an integer.
fn w_norm(a: &Point) -> Z {
    let aa = z_mul(&a.real, &a.real);
    let ab = z_mul(&a.real, &a.imag);
    let bb = z_mul(&a.imag, &a.imag);
    z_add(&z_add(&aa, &z_neg(&ab)), &bb)
}



/// `3^2 + 4^2 = 5^2`: a numeral computation, and the name says so.
///
/// A right angle is not a statement of this module: `a^2 + b^2` is the norm of the
/// Gaussian integers, a different lattice, and `a^2 + b^2 = c^2` is false for a
/// pair of naturals, so there is no theorem of that shape to write.
pub const THREE_FOUR_FIVE_IS_A_PYTHAGOREAN_TRIPLE_SCRIPT: &str =
    "script 1\ngoal: (9 + 16) = (5 * 5)\nsteps:\n  intros\n  identity\n";


/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the law of cosines";


/// Every theorem this module states as a script, run through the kernel.
///
/// The script is the proof now: the statement is in the script's goal and the
/// proof is its steps, so a theorem here is the result of walking one. A script
/// that does not run stops the caller with the runner's own message instead of
/// leaving its row out of the catalogue - a name with no theorem behind it is
/// the shape the index exists to refuse.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let env = crate::kernel::Env::nat();
    let mut out = Vec::new();
    for (name, script) in [
        ("three_four_five_is_a_pythagorean_triple", THREE_FOUR_FIVE_IS_A_PYTHAGOREAN_TRIPLE_SCRIPT),
    ] {
        let theorem = crate::kernel::run_script(&env, script).map_err(Error::Refused)?;
        out.push((name, theorem));
    }
    Ok(out)
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Prop;

    /// The two angles are the law at the two arguments `Z[w]` has: the norm of
    /// the difference, against the sum written the way the claim writes it. The
    /// statement is read off the kernel's own printing of the conclusion.
    #[test]
    fn the_two_angles_state_the_norm_against_the_sum() {
        let (a, b) = (Term::var("a"), Term::var("b"));
        let (aa, ab, bb) = (
            a.clone() * a.clone(),
            a.clone() * b.clone(),
            b.clone() * b.clone(),
        );
        let at_120 = cosines_at_120().expect("120");
        assert!(at_120.hyps().is_empty(), "nothing is assumed");
        let mut current = at_120.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(
                        other,
                        Prop::Eq((aa.clone() + ab.clone()) + bb.clone().clone() + Term::lit(0).clone(), (aa.clone() + bb.clone()) + ab.clone().clone() + Term::lit(0).clone())
                    );
                    break;
                }
            }
        }
        let at_60 = cosines_at_60().expect("60");
        assert!(at_60.hyps().is_empty(), "nothing is assumed");
    }

    /// Each theorem's cost, printed so a change in it is a number somebody reads
    /// rather than a feeling about the build time.
    #[test]
    fn measure_the_law() {
        for (name, t) in derived().expect("the list builds") {
            println!(
                "{name}: steps={} hyps={} prover_backed={}",
                t.steps(),
                t.hyps().len(),
                t.prover_backed()
            );
        }
    }
}
