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

use crate::kernel::Term;

/// An integer: `first - second`.
type Z = (Term, Term);

/// A point of `Z[w]`: `real + imag * w`.
#[derive(Clone)]
pub struct Point {
    pub real: Z,
    pub imag: Z,
}



/// `3^2 + 4^2 = 5^2`: a numeral computation, and the name says so.
///
/// A right angle is not a statement of this module: `a^2 + b^2` is the norm of the
/// Gaussian integers, a different lattice, and `a^2 + b^2 = c^2` is false for a
/// pair of naturals, so there is no theorem of that shape to write.


/// The heading `show::report` prints this module under.
pub const LABEL: &str = "derived about the law of cosines";





