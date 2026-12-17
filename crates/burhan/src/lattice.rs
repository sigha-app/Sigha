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

/// The two integers are the same integer, as a `ZEq`, quantified over the names
/// the statement leaves free.
///
/// The pieces inside are closures and not functions on purpose: a function whose
/// signature builds a theorem is a function the catalogue has to account for, and
/// the two gates disagree about what a private one costs (`affine` writes the same
/// paragraph for the same reason).
fn statement(left: &Int, right: &Int, names: &[String]) -> Result<Thm, Error> {
    // `a + d = c + b` for two pairs of numerals, in either representation.
    let numeral_pairs_are_equal = |a: u128, b: u128, c: u128, d: u128| -> Result<Thm, Error> {
        let left = eval_lit(nat_env(), Op::Add, a, d)?;
        let right = eval_lit(nat_env(), Op::Add, c, b)?;
        trans(nat_env(), &left, &sym(nat_env(), &right)?)
    };
    // The integer's equation, closed by the prover's own normal form: the two sides
    // are sums of products of variables, so no associativity reaches them and
    // `sum_equal` is gone from `main` with the `ring` normaliser it wrapped.
    let same_polynomial = |left: &Term, right: &Term| -> Result<Thm, Error> {
        if left == right {
            return refl(nat_env(), left);
        }
        let goal = Prop::Eq(left.clone(), right.clone());
        let limits = crate::prove::Limits { depth: 8, budget: 4_000 };
        match crate::prove::prove(&goal, limits)? {
            Some(proof) => Ok(proof.theorem),
            None => Err(Error::Shape("lattice: the search found nothing")),
        }
    };
    let eq = if let (Term::Lit(a), Term::Lit(b), Term::Lit(c), Term::Lit(d)) =
        (&left.first, &left.second, &right.first, &right.second)
    {
        numeral_pairs_are_equal(*a, *b, *c, *d)?
    } else {
        same_polynomial(
            &(left.first.clone() + right.second.clone()),
            &(right.first.clone() + left.second.clone()),
        )?
    };
    let mut theorem = z_intro(&left.first, &left.second, &right.first, &right.second, &eq)?;
    for name in names.iter().rev() {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// `N(z + w) = N(z) + N(w) + D(z, w)`.
///
/// The correction term is the integer form. Opening the pairs makes both
/// sides the same polynomial.
pub fn norm_add() -> Result<Thm, Error> {
    let (z, w) = (variables("a"), variables("b"));
    let left = norm(&add(&z, &w));
    let right = int_add(&int_add(&norm(&z), &norm(&w)), &form(&z, &w));
    let mut names = variable_names("a");
    names.extend(variable_names("b"));
    statement(&left, &right, &names)
}

/// `N(z - w) = N(z) + N(w) - D(z, w)`.
///
/// The same law with the sign of the form flipped, and it is a different
/// polynomial: `z - w` carries `re_z - re_w`, so its norm is written at a
/// coordinate that is a difference of two naturals and expands to a different
/// sum of products than `N(z + w)` does.
pub fn norm_sub() -> Result<Thm, Error> {
    let (z, w) = (variables("a"), variables("b"));
    let left = norm(&lattice_sub(&z, &w));
    let right = int_add(&int_add(&norm(&z), &norm(&w)), &int_neg(&form(&z, &w)));
    let mut names = variable_names("a");
    names.extend(variable_names("b"));
    statement(&left, &right, &names)
}

/// `D(z, w) = N(z + w) - N(z) - N(w)`: the form is recovered from the norm.
///
/// Polarisation, over the integers, with no division by two: the factor two is in
/// the form and not in a denominator, which is why this states as a `ZEq` and not
/// as the usual `(N(z+w) - N(z-w))/4`.
pub fn form_is_norm_difference() -> Result<Thm, Error> {
    let (z, w) = (variables("a"), variables("b"));
    let left = form(&z, &w);
    let right = int_sub(&int_sub(&norm(&add(&z, &w)), &norm(&z)), &norm(&w));
    let mut names = variable_names("a");
    names.extend(variable_names("b"));
    statement(&left, &right, &names)
}

/// `D(z, z) = 2*N(z)`: the form on the diagonal is the norm doubled.
pub fn form_diagonal() -> Result<Thm, Error> {
    let z = variables("a");
    let left = form(&z, &z);
    let right = twice(&norm(&z));
    statement(&left, &right, &variable_names("a"))
}

/// `D(1, omega) = -1`.
///
/// The left side keeps the products and sums of the form. The right side is
/// the integer pair `(0, 1)`, and the proof checks the equation between them.
pub fn form_one_omega() -> Result<Thm, Error> {
    let left = form(&one(), &omega());
    let right = int_lit(0, 1);
    statement(&left, &right, &[])
}

/// `D(z, w) = 0` exactly when `N(z + w) = N(z) + N(w)`: Pythagoras.
///
/// `D(z, w) = 0` is written as the two coordinates of the form being equal, which
/// is what an integer being zero is in this tree. Both directions are one
/// cancellation: `norm_add` gives `N(z+w) + (N(z) + N(w) + D-) = (N(z) + N(w) +
/// D+) + N(z+w)`, so with the two coordinates of `D` equal the trailing summand
/// comes off both sides, and with the norm additive it is the same summand that
/// leaves.
pub fn pythagoras() -> Result<Thm, Error> {
    let (z, w) = (variables("a"), variables("b"));
    let n3 = norm(&add(&z, &w));
    let sum = int_add(&norm(&z), &norm(&w));
    let d = form(&z, &w);
    // The equation `norm_add` already carries, instantiated at these variables and
    // opened back out. The theorem is quantified over the eight names, so the
    // instantiation is one `all_elim` per name in the order they were bound.
    let natural = {
        let mut theorem = norm_add()?;
        for name in variable_names("a").iter().chain(variable_names("b").iter()) {
            theorem = all_elim(nat_env(), &theorem, &Term::var(name))?;
        }
        z_elim(&theorem)?
    };
    let (n3p, n3n) = (n3.first.clone(), n3.second.clone());
    let (sp, sn) = (sum.first.clone(), sum.second.clone());
    let (dp, dn) = (d.first.clone(), d.second.clone());
    // `norm_add`'s equation is `n3p + (sn + dn) = (sp + dp) + n3n`.
    let expected = Prop::Eq(n3p.clone() + (sn.clone() + dn.clone()), (sp.clone() + dp.clone()) + n3n.clone());
    if natural.concl() != &expected {
        return Err(Error::Shape("lattice: norm_add is not the equation this proof reads"));
    }
    // `(sp + dp) + n3n = (sp + n3n) + dp`: the form's positive coordinate comes out
    // of the sum and past the norm, which is the only rearrangement either
    // direction needs on the right.
    let right_reassociated = {
        let first = peano::add_assoc_at(&sp, &dp, &n3n)?;
        let second = add_congr(nat_env(), &refl(nat_env(), &sp)?, &peano::add_comm_at(&dp, &n3n)?)?;
        let third = sym(nat_env(), &peano::add_assoc_at(&sp, &n3n, &dp)?)?;
        let joined = trans(nat_env(), &first, &trans(nat_env(), &second, &third)?)?;
        if joined.concl() != &Prop::Eq((sp.clone() + dp.clone()) + n3n.clone(), (sp.clone() + n3n.clone()) + dp.clone()) {
            return Err(Error::Shape("lattice: the right side does not reassociate"));
        }
        joined
    };
    let form_is_zero = Prop::Eq(dp.clone(), dn.clone());
    let norm_is_additive = Prop::ZEq(n3p.clone(), n3n.clone(), sp.clone(), sn.clone());
    // Direction one: the two coordinates of `D` are equal, so `dn` is `dp`, the
    // left side becomes `(n3p + sn) + dp`, the right side is `(sp + n3n) + dp`, and
    // `dp` cancels.
    let forward = {
        let hypothesis = assume(nat_env(), form_is_zero.clone())?;
        // `n3p + (sn + dn) = n3p + (sn + dp)`
        let substituted = {
            let inner = add_congr(nat_env(), &refl(nat_env(), &sn)?, &sym(nat_env(), &hypothesis)?)?;
            add_congr(nat_env(), &refl(nat_env(), &n3p)?, &inner)?
        };
        // `(n3p + sn) + dp = (sp + n3n) + dp`: out of the bracket by associativity,
        // `dn` back to `dp` against the substitution, then `norm_add`'s equation.
        let left_cancellable = trans(nat_env(), 
            &peano::add_assoc_at(&n3p, &sn, &dp)?,
            &trans(nat_env(), &sym(nat_env(), &substituted)?, &natural)?,
        )?;
        let both = trans(nat_env(), &left_cancellable, &right_reassociated)?;
        let cancelled = peano::add_cancel_at(&(n3p.clone() + sn.clone()), &(sp.clone() + n3n.clone()), &dp)?;
        let equation = imp_elim(nat_env(), &cancelled, &both)?;
        imp_intro(nat_env(), &form_is_zero, &z_intro(&n3p, &n3n, &sp, &sn, &equation)?)?
    };
    // Direction two: the norm is additive, so `n3p + sn` is `sp + n3n`, the left
    // side is `(sp + n3n) + dn`, the right side is `(sp + n3n) + dp`, and the common
    // summand cancels.
    let backward = {
        let hypothesis = assume(nat_env(), norm_is_additive.clone())?;
        let equation = z_elim(&hypothesis)?;
        // `(n3p + sn) + dn = (sp + n3n) + dp`
        let both = trans(nat_env(), &peano::add_assoc_at(&n3p, &sn, &dn)?, &trans(nat_env(), &natural, &right_reassociated)?)?;
        // the same with the hypothesis's left side rewritten
        let rewritten = add_congr(nat_env(), &equation, &refl(nat_env(), &dn)?)?;
        let joined = trans(nat_env(), &sym(nat_env(), &rewritten)?, &both)?;
        // the common summand on the right, which is the side `add_cancel` cancels
        let flipped = {
            let left = peano::add_comm_at(&(sp.clone() + n3n.clone()), &dn)?;
            let right = peano::add_comm_at(&(sp.clone() + n3n.clone()), &dp)?;
            trans(nat_env(), &sym(nat_env(), &left)?, &trans(nat_env(), &joined, &right)?)?
        };
        let cancelled = peano::add_cancel_at(&dn, &dp, &(sp.clone() + n3n.clone()))?;
        let goal = imp_elim(nat_env(), &cancelled, &flipped)?;
        imp_intro(nat_env(), &norm_is_additive, &sym(nat_env(), &goal)?)?
    };
    let mut theorem = and_intro(nat_env(), &forward, &backward)?;
    let mut names = variable_names("a");
    names.extend(variable_names("b"));
    for name in names.iter().rev() {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// The theorems this module registers, in the order a reader wants them.
/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the lattice on the Eisenstein integers";

pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("lattice_norm_add", norm_add()?),
        ("lattice_norm_sub", norm_sub()?),
        ("lattice_form_is_norm_difference", form_is_norm_difference()?),
        ("lattice_form_diagonal", form_diagonal()?),
        ("lattice_form_one_omega", form_one_omega()?),
        ("lattice_pythagoras", pythagoras()?),
    ])
}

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
        Prop::ZEq(left.first.clone(), left.second.clone(), right.first.clone(), right.second.clone())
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

    /// `D(1, omega) = -1`, with the form written as the term it is.
    ///
    /// The two sides are different terms on purpose: a builder that folded the
    /// numerals made this `(0 - 1) = (0 - 1)`, and five steps of `refl` behind
    /// binders is not a proof that `D(1, omega) = -1`. The assertions below are
    /// that guard, so the day a builder starts computing its answer again this
    /// test says so instead of the number going quietly to five.
    #[test]
    fn form_of_one_and_omega_is_minus_one() {
        let t = form_one_omega().expect("form_one_omega builds");
        println!("{} prover_backed={}", t.measure_line(), t.prover_backed());
        assert!(t.hyps().is_empty(), "nothing is assumed");
        assert_eq!(t.concl(), &same(&form(&one(), &omega()), &int_lit(0, 1)));
        match t.concl() {
            Prop::ZEq(first, second, _, _) => {
                assert!(!matches!(first, Term::Lit(_)), "the form is not pre-computed");
                assert!(!matches!(second, Term::Lit(_)), "the form is not pre-computed");
            }
            other => panic!("expected a ZEq, found {other:?}"),
        }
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
