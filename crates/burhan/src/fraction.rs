//! Nonnegative fractions as representatives with positive denominators.
//! Equality of values is a proposition, not equality of representatives.
//! This is a library, not a general quotient type.

use crate::kernel::{self, Error, Expr, Op, Prop, Thm};
use crate::{peano, prove};

#[derive(Clone, Debug)]
pub struct Fraction {
    numerator: Expr,
    predecessor: Expr,
}

impl Fraction {
    /// Construct `numerator / S(predecessor)`, including symbolic inputs.
    pub fn from_predecessor(numerator: Expr, predecessor: Expr) -> Self {
        Self {
            numerator,
            predecessor,
        }
    }

    pub fn literal(numerator: u128, denominator: u128) -> Result<Self, Error> {
        let predecessor = denominator
            .checked_sub(1)
            .ok_or(Error::Numeral("fraction: denominator must be positive"))?;
        Ok(Self::from_predecessor(
            Expr::lit(numerator),
            Expr::lit(predecessor),
        ))
    }

    pub fn denominator(&self) -> Expr {
        Expr::Succ(Box::new(self.predecessor.clone()))
    }

    pub fn equivalent(&self, other: &Self) -> Prop {
        Prop::Eq(
            self.numerator.clone() * other.denominator(),
            other.numerator.clone() * self.denominator(),
        )
    }

    fn product_predecessor(&self, other: &Self) -> Expr {
        other.predecessor.clone() + self.predecessor.clone() * other.denominator()
    }

    pub fn plus(&self, other: &Self) -> Self {
        Self::from_predecessor(
            self.numerator.clone() * other.denominator()
                + other.numerator.clone() * self.denominator(),
            self.product_predecessor(other),
        )
    }

    pub fn times(&self, other: &Self) -> Self {
        Self::from_predecessor(
            self.numerator.clone() * other.numerator.clone(),
            self.product_predecessor(other),
        )
    }

    /// The raw product of two denominators is exactly the successor used by
    /// both operations. This equality is needed to transport their proofs.
    pub fn denominator_product(&self, other: &Self) -> Result<Thm, Error> {
        let tail = self.predecessor.clone() * other.denominator();
        kernel::trans(
            &kernel::succ_mul_ax(&self.predecessor, &other.denominator())?,
            &kernel::succ_add_ax(&other.predecessor, &tail)?,
        )
    }

    pub fn equivalent_refl(&self) -> Result<Thm, Error> {
        kernel::refl(&(self.numerator.clone() * self.denominator()))
    }
}

// The reorderings below are semiring identities in the existing prover's
// fragment. The result is a kernel theorem, not a comparison of normal forms.
fn ring(left: &Expr, right: &Expr) -> Result<Thm, Error> {
    if left == right {
        return kernel::refl(left);
    }
    prove::prove(
        &Prop::Eq(left.clone(), right.clone()),
        prove::Limits::default(),
    )?
    .map(|proof| proof.theorem)
    .ok_or(Error::Mismatch(
        "fraction: unproved arithmetic rearrangement",
    ))
}

fn transport(t: &Thm, left: &Expr, right: &Expr) -> Result<Thm, Error> {
    let Prop::Eq(a, b) = t.concl() else {
        return Err(Error::Shape("fraction: expected an equation"));
    };
    peano::chain(&[ring(left, a)?, t.clone(), ring(b, right)?])
}

fn scale(t: &Thm, factor: &Expr) -> Result<Thm, Error> {
    kernel::mul_congr(t, &kernel::refl(factor)?)
}

fn transitive(a: &Fraction, b: &Fraction, c: &Fraction) -> Result<Thm, Error> {
    let ab = a.equivalent(b);
    let bc = b.equivalent(c);
    let (ad, bd, cd) = (a.denominator(), b.denominator(), c.denominator());
    let left = a.numerator.clone() * cd.clone();
    let right = c.numerator.clone() * ad.clone();
    let middle = (b.numerator.clone() * ad.clone()) * cd.clone();
    let first = transport(
        &scale(&kernel::assume(ab.clone())?, &cd)?,
        &(left.clone() * bd.clone()),
        &middle,
    )?;
    let second = transport(
        &scale(&kernel::assume(bc.clone())?, &ad)?,
        &middle,
        &(right.clone() * bd),
    )?;
    let cancel = crate::at!(peano::mul_cancel()?, &left, &right, &b.predecessor)?;
    let result = kernel::imp_elim(&cancel, &kernel::trans(&first, &second)?)?;
    kernel::imp_intro(&ab, &kernel::imp_intro(&bc, &result)?)
}

fn congruent(
    a: &Fraction,
    b: &Fraction,
    c: &Fraction,
    d: &Fraction,
    add: bool,
) -> Result<Thm, Error> {
    let (ab, cd) = (a.equivalent(b), c.equivalent(d));
    let (hab, hcd) = (kernel::assume(ab.clone())?, kernel::assume(cd.clone())?);
    let raw = if add {
        kernel::add_congr(
            &scale(&hab, &(c.denominator() * d.denominator()))?,
            &scale(&hcd, &(a.denominator() * b.denominator()))?,
        )?
    } else {
        kernel::mul_congr(&hab, &hcd)?
    };
    let op = if add { Fraction::plus } else { Fraction::times };
    let (ac, bd) = (op(a, c), op(b, d));
    let left_denom = a.denominator_product(c)?;
    let right_denom = b.denominator_product(d)?;
    let cross = transport(
        &raw,
        &(ac.numerator.clone() * (b.denominator() * d.denominator())),
        &(bd.numerator.clone() * (a.denominator() * c.denominator())),
    )?;
    let left = kernel::mul_congr(&kernel::refl(&ac.numerator)?, &kernel::sym(&right_denom)?)?;
    let right = kernel::mul_congr(&kernel::refl(&bd.numerator)?, &left_denom)?;
    let result = peano::chain(&[left, cross, right])?;
    // The generic theorem uses distinct symbolic inputs, so the premises have
    // distinct syntax. Clients may instantiate it at equal representatives.
    kernel::imp_intro(&ab, &kernel::imp_intro(&cd, &result)?)
}

fn representative(n: &str, p: &str) -> Fraction {
    Fraction::from_predecessor(Expr::var(n), Expr::var(p))
}

fn close(mut t: Thm, names: &[&str]) -> Result<Thm, Error> {
    for name in names.iter().rev() {
        t = kernel::all_intro(name, &t)?;
    }
    Ok(t)
}

/// Equality of values is symmetric, regardless of the representatives.
pub fn fraction_symmetric() -> Result<Thm, Error> {
    let (a, b) = (representative("n1", "p1"), representative("n2", "p2"));
    let eq = a.equivalent(&b);
    let reversed = kernel::sym(&kernel::assume(eq.clone())?)?;
    close(
        kernel::imp_intro(&eq, &reversed)?,
        &["n1", "p1", "n2", "p2"],
    )
}

/// Cross multiplication is transitive for fractions with positive denominators.
pub fn fraction_transitive() -> Result<Thm, Error> {
    let (a, b, c) = (
        representative("n1", "p1"),
        representative("n2", "p2"),
        representative("n3", "p3"),
    );
    close(
        transitive(&a, &b, &c)?,
        &["n1", "p1", "n2", "p2", "n3", "p3"],
    )
}

fn congruence(add: bool) -> Result<Thm, Error> {
    let (a, b, c, d) = (
        representative("n1", "p1"),
        representative("n2", "p2"),
        representative("n3", "p3"),
        representative("n4", "p4"),
    );
    close(
        congruent(&a, &b, &c, &d, add)?,
        &["n1", "p1", "n2", "p2", "n3", "p3", "n4", "p4"],
    )
}

/// Addition respects equality of values in both inputs.
pub fn fraction_add_congruence() -> Result<Thm, Error> {
    congruence(true)
}

/// Multiplication respects equality of values in both inputs.
pub fn fraction_mul_congruence() -> Result<Thm, Error> {
    congruence(false)
}

/// Decide equality of numeral representatives by producing either a proof of
/// equality or a proof of its negation. Overflow and symbolic inputs are errors.
pub fn fraction_literal_comparison(a: &Fraction, b: &Fraction) -> Result<Thm, Error> {
    let side = |n: &Expr, d: &Expr| -> Result<Thm, Error> {
        let (&Expr::Lit(n), &Expr::Lit(p)) = (n, d) else {
            return Err(Error::Shape(
                "fraction: comparison requires literal representatives",
            ));
        };
        let den = kernel::succ_lit(p)?;
        let Prop::Eq(_, Expr::Lit(value)) = den.concl() else {
            return Err(Error::Shape("fraction: expected a numeral denominator"));
        };
        kernel::trans(
            &kernel::mul_congr(&kernel::refl(&Expr::lit(n))?, &den)?,
            &kernel::eval_lit(Op::Mul, n, *value)?,
        )
    };
    if matches!((&a.numerator, &a.predecessor), (Expr::Lit(_), Expr::Lit(_)))
        && a.numerator == b.numerator
        && a.predecessor == b.predecessor
    {
        return a.equivalent_refl();
    }
    let left = side(&a.numerator, &b.predecessor)?;
    let right = side(&b.numerator, &a.predecessor)?;
    if let (Prop::Eq(_, l), Prop::Eq(_, r)) = (left.concl(), right.concl()) {
        if l == r {
            return kernel::trans(&left, &kernel::sym(&right)?);
        }
    }
    let claim = a.equivalent(b);
    let assumption = kernel::assume(claim.clone())?;
    let different = peano::chain(&[kernel::sym(&left)?, assumption, right])?;
    kernel::imp_intro(&claim, &kernel::lit_ne(&different)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn peel<'a>(t: &'a Thm, names: &[&str]) -> &'a Prop {
        assert!(t.hyps().is_empty());
        let mut body = t.concl();
        for wanted in names {
            let Prop::All(name, inner) = body else {
                panic!("missing binder {wanted}")
            };
            assert_eq!(name, wanted);
            body = inner;
        }
        body
    }

    fn implies(a: Prop, b: Prop) -> Prop {
        Prop::Imp(Box::new(a), Box::new(b))
    }

    #[test]
    fn literal_equality_inequality_and_reflexivity_are_theorems() {
        let (a, b, c, self_pair) = (
            Fraction::literal(1, 2).unwrap(),
            Fraction::literal(2, 4).unwrap(),
            Fraction::literal(2, 5).unwrap(),
            Fraction::literal(2, 3).unwrap(),
        );
        let equal = fraction_literal_comparison(&a, &b).unwrap();
        assert_eq!(equal.concl(), &a.equivalent(&b));
        assert!(equal.hyps().is_empty());
        let unequal = fraction_literal_comparison(&a, &c).unwrap();
        assert_eq!(unequal.concl(), &implies(a.equivalent(&c), Prop::False));
        assert!(unequal.hyps().is_empty());
        let same =
            fraction_literal_comparison(&self_pair, &Fraction::literal(2, 3).unwrap()).unwrap();
        assert_eq!(same.concl(), &self_pair.equivalent(&self_pair));
        assert!(same.hyps().is_empty());
        assert_eq!(same.steps(), 1);
        assert!(matches!(Fraction::literal(0, 0), Err(Error::Numeral(_))));
    }

    #[test]
    fn operations_prove_that_their_denominator_is_the_positive_product() {
        let (a, b) = (representative("n1", "p1"), representative("n2", "p2"));
        let proof = a.denominator_product(&b).unwrap();
        assert!(proof.hyps().is_empty());
        for result in [a.plus(&b), a.times(&b)] {
            assert!(matches!(result.denominator(), Expr::Succ(_)));
            assert_eq!(
                proof.concl(),
                &Prop::Eq(a.denominator() * b.denominator(), result.denominator())
            );
        }
    }

    #[test]
    fn symbolic_equivalence_and_congruence_have_the_expected_closed_statements() {
        let (a, b, c, d) = (
            representative("n1", "p1"),
            representative("n2", "p2"),
            representative("n3", "p3"),
            representative("n4", "p4"),
        );
        let names = ["n1", "p1", "n2", "p2", "n3", "p3", "n4", "p4"];
        let symmetric = fraction_symmetric().unwrap();
        assert_eq!(
            peel(&symmetric, &names[..4]),
            &implies(a.equivalent(&b), b.equivalent(&a))
        );
        let transit = fraction_transitive().unwrap();
        assert_eq!(
            peel(&transit, &names[..6]),
            &implies(
                a.equivalent(&b),
                implies(b.equivalent(&c), a.equivalent(&c))
            )
        );
        let add = fraction_add_congruence().unwrap();
        let mul = fraction_mul_congruence().unwrap();
        for (proof, conclusion) in [
            (&add, a.plus(&c).equivalent(&b.plus(&d))),
            (&mul, a.times(&c).equivalent(&b.times(&d))),
        ] {
            assert_eq!(
                peel(proof, &names),
                &implies(a.equivalent(&b), implies(c.equivalent(&d), conclusion))
            );
        }
        println!(
            "kernel steps: symmetry {}, transitivity {}, addition {}, multiplication {}",
            symmetric.steps(),
            transit.steps(),
            add.steps(),
            mul.steps()
        );
    }
}
