//! The lattice triangle: the integer form `D` on the Eisenstein integers.
//!
//! Work in `Z[omega]`, with `omega^2 + omega + 1 = 0`. The conjugate of
//! `a + b*omega` is `(a - b) - b*omega`, so their sum is the integer `2*a - b`
//! and their product is the norm `a^2 - a*b + b^2`.
//!
//! At `z = p + q*omega` and `w = r + s*omega`:
//!
//! ```text
//! z conj(w) = (p*r - p*s + q*s) + (q*r - p*s) omega
//! D(z, w)   = 2*p*r - p*s - q*r + 2*q*s
//! N(z + w)  = N(z) + N(w) + D(z, w)
//! ```
//!
//! Here `D(z, w)` is the sum of `z conj(w)` and its conjugate. The integer
//! coordinates are differences of naturals, as in `kernel::Prop::ZEq`.
//!
//! Every statement below is, with the pairs opened, a polynomial identity over the
//! naturals, and `prove::prove` closes it in its own normal form: no kernel rule is
//! added, `TRUSTED` does not move, and the three trusted lists stay where they are.
//! The theorems are `prover_backed` for that reason, which is the category
//! `affine` is in and for the same reason: `sum_equal` left with the `ring`
//! normaliser on 13 December 2026, and what is left is the prover's two-sided sort.
//!
//! Why the norm here is a term and not a relation. `eisenstein::norm_z` carries the
//! norm of a pair of *integer* coordinates as a natural `n` with `n + negative =
//! positive`, because the naturals have no subtraction. This module writes the norm
//! as an integer - a pair of naturals, `a^2 + b^2` less `a*b` - which is the same
//! value in the display `ZEq` uses, and it is what lets `N(z - w)` and `N(z) - N(w)`
//! be written at all: a difference of two differences has no natural to land in.
//! `norm_z` remains the statement about the norm as a natural, and the two agree on
//! the pairs they share.
//!
//! No numeral is written where a term would do: `2*x` is `x + x`. The prover's
//! normal form refuses a numeral by construction ("a coefficient is not a
//! monomial"), so `2` in a statement would take every theorem below out of the
//! fragment that decides it.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::numeral::Op;
use crate::recorder::{
    add_congr, all_elim, all_intro, and_intro, assume, eval_lit, imp_elim,
    imp_intro, refl, sym, trans, z_elim, z_intro,
};
use crate::peano;
use crate::recorder::nat_env;

/// One integer: the pair `first - second`, the pair a `ZEq` is written with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Int {
    /// The minuend.
    pub first: Term,
    /// The subtrahend.
    pub second: Term,
}

/// An Eisenstein integer `re + im*omega`, with each coordinate an integer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Eis {
    /// The coefficient of `1`.
    pub re: Int,
    /// The coefficient of `omega`.
    pub im: Int,
}

/// The integer `first - second` at the numerals.
pub fn int_lit(first: u128, second: u128) -> Int {
    Int { first: Term::lit(first), second: Term::lit(second) }
}

/// `sum_of` adds terms and drops a literal zero, so that an integer whose part is
/// zero does not carry a `+ 0` the kernel has to reorder for no reason.
fn sum_of(terms: Vec<Term>) -> Term {
    let kept: Vec<Term> = terms
        .into_iter()
        .filter(|t| !matches!(t, Term::Lit(0)))
        .collect();
    let mut iter = kept.into_iter();
    match iter.next() {
        None => Term::lit(0),
        Some(first) => iter.fold(first, |acc, t| acc + t),
    }
}

/// The sum of two integers: `(a - b) + (c - d) = (a + c) - (b + d)`.
pub fn int_add(x: &Int, y: &Int) -> Int {
    Int {
        first: sum_of(vec![x.first.clone(), y.first.clone()]),
        second: sum_of(vec![x.second.clone(), y.second.clone()]),
    }
}

/// The negation of an integer is its pair swapped.
pub fn int_neg(x: &Int) -> Int {
    Int { first: x.second.clone(), second: x.first.clone() }
}

/// The difference of two integers, which is the sum with the second negated.
pub fn int_sub(x: &Int, y: &Int) -> Int {
    int_add(x, &int_neg(y))
}

/// The integer doubled, written `x + x` and not `2*x`.
pub fn twice(x: &Int) -> Int {
    int_add(x, x)
}

/// The product of two integers: `(a - b)(c - d) = (ac + bd) - (ad + bc)`.
///
/// This is `z_mul`'s formula, and it is written here rather than called because
/// `z_mul` returns a theorem about the formula: what a builder needs is the term.
///
/// Nothing is folded. A builder that recognised a zero factor, or multiplied two
/// numeral pairs into their product, would hand `statement` two sides that are the
/// same term before the kernel has said a word - which is what `D(1, omega)`
/// showed: the instance came out `(0 - 1) = (0 - 1)` and its proof was `refl`,
/// five steps of binders and nothing else. The term a coordinate of `D` stands for
/// is the term, and the arithmetic on numerals is the kernel's work.
pub fn int_mul(x: &Int, y: &Int) -> Int {
    let (a, b) = (x.first.clone(), x.second.clone());
    let (c, d) = (y.first.clone(), y.second.clone());
    Int {
        first: sum_of(vec![a.clone() * c.clone(), b.clone() * d.clone()]),
        second: sum_of(vec![a * d, b * c]),
    }
}

/// The sum of two Eisenstein integers.
pub fn add(z: &Eis, w: &Eis) -> Eis {
    Eis { re: int_add(&z.re, &w.re), im: int_add(&z.im, &w.im) }
}

/// The difference of two Eisenstein integers.
pub fn lattice_sub(z: &Eis, w: &Eis) -> Eis {
    Eis { re: int_sub(&z.re, &w.re), im: int_sub(&z.im, &w.im) }
}

/// The negation of an Eisenstein integer.
pub fn negate(z: &Eis) -> Eis {
    Eis { re: int_neg(&z.re), im: int_neg(&z.im) }
}

/// The Eisenstein integer one.
pub fn one() -> Eis {
    Eis { re: int_lit(1, 0), im: int_lit(0, 0) }
}

/// `omega`, the cube root of unity this lattice is built on.
pub fn omega() -> Eis {
    Eis { re: int_lit(0, 0), im: int_lit(1, 0) }
}

/// The norm `N(z) = z conj(z) = re^2 - re*im + im^2`, as an integer.
///
/// This is `eisenstein::norm_z`'s value written as the pair `(re^2 + im^2) -
/// re*im`, which is the same number with the subtraction carried by the pair
/// instead of by a hypothesis.
pub fn norm(z: &Eis) -> Int {
    let square_re = int_mul(&z.re, &z.re);
    let square_im = int_mul(&z.im, &z.im);
    let cross = int_mul(&z.re, &z.im);
    int_add(&square_re, &int_add(&int_neg(&cross), &square_im))
}

/// The integer form `D(z, w) = 2*re_z*re_w - re_z*im_w - im_z*re_w
/// + 2*im_z*im_w`, as an integer.
///
/// Symmetric, and `D(z, z) = 2*N(z)` - which is `form_diagonal` below, not a
/// remark. The formula is the one the module header derives from `conj`.
pub fn form(z: &Eis, w: &Eis) -> Int {
    let re_re = twice(&int_mul(&z.re, &w.re));
    let re_im = int_mul(&z.re, &w.im);
    let im_re = int_mul(&z.im, &w.re);
    let im_im = twice(&int_mul(&z.im, &w.im));
    int_add(&int_sub(&re_re, &re_im), &int_sub(&im_im, &im_re))
}

/// An Eisenstein integer whose four coordinates are named variables: `a_re_1` is
/// the minuend of the real coordinate of the integer tagged `a`.
pub fn variables(tag: &str) -> Eis {
    let coordinate = |name: &str| Int {
        first: Term::var(&format!("{tag}{name}_1")),
        second: Term::var(&format!("{tag}{name}_2")),
    };
    Eis { re: coordinate("re"), im: coordinate("im") }
}

/// The variable names of `variables(tag)`, in the order they are written.
fn variable_names(tag: &str) -> Vec<String> {
    ["re", "im"]
        .iter()
        .flat_map(|name| [format!("{tag}{name}_1"), format!("{tag}{name}_2")])
        .collect()
}








/// The theorems this module registers, in the order a reader wants them.
/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the lattice on the Eisenstein integers";


#[cfg(test)]
mod tests {
    use super::*;

    /// Peel the binders off a closed theorem and hand back what it states.
    fn under_binders(t: &Thm, count: usize) -> Prop {
        let mut current = t.concl().clone();
        for _ in 0..count {
            current = match current {
                Prop::All(_, next) => *next,
                other => panic!("expected a binder, found {other:?}"),
            };
        }
        current
    }

    /// The `ZEq` two integers state.
    fn same(left: &Int, right: &Int) -> Prop {
        Prop::Eq(left.first.clone().clone() + right.second.clone().clone(), right.first.clone().clone() + left.second.clone().clone())
    }

    /// `N(z + w) = N(z) + N(w) + D(z, w)`, with nothing assumed.
    #[test]
    fn the_norm_of_a_sum_carries_the_form() {
        let t = norm_add().expect("norm_add builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "nothing is assumed");
        let (z, w) = (variables("a"), variables("b"));
        let right = int_add(&int_add(&norm(&z), &norm(&w)), &form(&z, &w));
        assert_eq!(under_binders(&t, 8), same(&norm(&add(&z, &w)), &right));
    }

    /// `N(z - w) = N(z) + N(w) - D(z, w)`, with nothing assumed.
    #[test]
    fn the_norm_of_a_difference_subtracts_the_form() {
        let t = norm_sub().expect("norm_sub builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "nothing is assumed");
        let (z, w) = (variables("a"), variables("b"));
        let right = int_add(&int_add(&norm(&z), &norm(&w)), &int_neg(&form(&z, &w)));
        assert_eq!(under_binders(&t, 8), same(&norm(&lattice_sub(&z, &w)), &right));
    }

    /// `D(z, w) = N(z + w) - N(z) - N(w)`, with nothing assumed.
    #[test]
    fn the_form_is_the_norm_difference() {
        let t = form_is_norm_difference().expect("form_is_norm_difference builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "nothing is assumed");
        let (z, w) = (variables("a"), variables("b"));
        let right = int_sub(&int_sub(&norm(&add(&z, &w)), &norm(&z)), &norm(&w));
        assert_eq!(under_binders(&t, 8), same(&form(&z, &w), &right));
    }

    /// `D(z, z) = 2*N(z)`, with nothing assumed.
    #[test]
    fn the_form_on_the_diagonal_is_the_norm_doubled() {
        let t = form_diagonal().expect("form_diagonal builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "nothing is assumed");
        let z = variables("a");
        assert_eq!(under_binders(&t, 4), same(&form(&z, &z), &twice(&norm(&z))));
    }


    /// No theorem here states the same term on both sides.
    ///
    /// A statement whose two sides are one term is proved by `refl` and says
    /// nothing, and the step count cannot tell you: it is small either way. This
    /// test builds the pairs and compares them, without asking the kernel for a
    /// proof, so a builder that starts folding its own arithmetic fails here.
    #[test]
    fn no_statement_is_the_same_term_twice() {
        let (z, w) = (variables("a"), variables("b"));
        let pairs: [(&str, Int, Int); 6] = [
            ("norm_add", norm(&add(&z, &w)), int_add(&int_add(&norm(&z), &norm(&w)), &form(&z, &w))),
            ("norm_sub", norm(&lattice_sub(&z, &w)), int_add(&int_add(&norm(&z), &norm(&w)), &int_neg(&form(&z, &w)))),
            (
                "form_is_norm_difference",
                form(&z, &w),
                int_sub(&int_sub(&norm(&add(&z, &w)), &norm(&z)), &norm(&w)),
            ),
            ("form_diagonal", form(&z, &z), twice(&norm(&z))),
            ("form_one_omega", form(&one(), &omega()), int_lit(0, 1)),
            ("pythagoras", norm(&add(&z, &w)), int_add(&norm(&z), &norm(&w))),
        ];
        for (name, left, right) in pairs {
            assert_ne!(left, right, "{name}: the two integers are one term");
            assert_ne!(
                left.first.clone() + right.second.clone(),
                right.first.clone() + left.second.clone(),
                "{name}: the equation behind the two integers has one side"
            );
        }
    }

    /// `D(z, w) = 0` exactly when `N(z + w) = N(z) + N(w)`, both directions
    /// stated and both discharged.
    #[test]
    fn the_form_vanishes_exactly_when_the_norm_adds() {
        let t = pythagoras().expect("pythagoras builds");
        println!("{}", t.measure_line());
        assert!(t.hyps().is_empty(), "both premises are discharged");
        let (z, w) = (variables("a"), variables("b"));
        let d = form(&z, &w);
        let zero = Prop::Eq(d.first.clone(), d.second.clone());
        let additive = same(&norm(&add(&z, &w)), &int_add(&norm(&z), &norm(&w)));
        let want = Prop::And(
            Box::new(Prop::Imp(Box::new(zero.clone()), Box::new(additive.clone()))),
            Box::new(Prop::Imp(Box::new(additive), Box::new(zero))),
        );
        assert_eq!(under_binders(&t, 8), want);
    }
}
