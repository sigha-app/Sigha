//! Nonnegative fractions as representatives with positive denominators.
//! Equality of values is a proposition, not equality of representatives.
//! This is a library, not a general quotient type.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::numeral::Op;
use crate::recorder::{exists_elim, imp_elim, imp_intro, refl, sym, trans};
use crate::{order, peano};
use crate::recorder::nat_env;

#[derive(Clone, Debug)]
pub struct Fraction {
    numerator: Term,
    predecessor: Term,
}

impl Fraction {
    /// Construct `numerator / S(predecessor)`, including symbolic inputs.
    pub fn from_predecessor(numerator: Term, predecessor: Term) -> Self {
        Self {
            numerator,
            predecessor,
        }
    }

    pub fn literal(numerator: u128, denominator: u128) -> Result<Self, Error> {
        let predecessor = denominator
            .checked_sub(1)
            .ok_or(Error::Refused("fraction: denominator must be positive".to_string()))?;
        Ok(Self::from_predecessor(
            Term::lit(numerator),
            Term::lit(predecessor),
        ))
    }

    pub fn denominator(&self) -> Term {
        Term::Succ(Box::new(self.predecessor.clone()))
    }

    pub fn equivalent(&self, other: &Self) -> Prop {
        Prop::Eq(
            self.numerator.clone() * other.denominator(),
            other.numerator.clone() * self.denominator(),
        )
    }

    fn product_predecessor(&self, other: &Self) -> Term {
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



    /// `a/b <= c/d` is the tree's own `Le`: some `k` with `a*d + k = c*b`.
    ///
    /// The denominator is a successor by construction - `from_predecessor` keeps
    /// `S(p)`, never a numeral that could be zero - so cross-multiplying is
    /// monotone with no hypothesis about signs, and this relation needs no case
    /// split that the rest of the tree does not already have.
    pub fn le(&self, other: &Self, witness: Term) -> Prop {
        crate::kernel::Env::le(self.numerator.clone() * other.denominator(), other.numerator.clone() * self.denominator())
    }

    /// `a/b <= c/d` with its witness bound, which is the shape a statement uses.
    pub fn le_exists(&self, other: &Self, name: &str) -> Prop {
        Prop::Exists(
            name.to_string(),
            Box::new(self.le(other, Term::var(name))),
        )
    }

    /// `a/b <= c/d` at the module's own name for the witness.
    pub fn le_prop(&self, other: &Self) -> Prop {
        self.le_exists(other, "k")
    }

    /// `a/b <= c/d` by the other definition: `c/d` is `a/b` plus something.
    ///
    /// Kept beside `le` on purpose. `equivalent(c, a.plus(q))` is invariant under
    /// equivalent replacements of `a` and of `c` for free - `fraction_add_congruence`
    /// and `fraction_transitive` are already theorems here - while `le`'s
    /// invariance is the hard direction (see the note at the end of the file).
    pub fn le_by_quotient(&self, other: &Self, name: &str) -> Prop {
        let quotient = Fraction::from_predecessor(
            Term::var(name),
            Term::var(&format!("{name}_p")),
        );
        Prop::Exists(
            name.to_string(),
            Box::new(Prop::Exists(
                format!("{name}_p"),
                Box::new(other.equivalent(&self.plus(&quotient))),
            )),
        )
    }
}

// The reorderings below are semiring identities in the existing prover's
// fragment. The result is a kernel theorem, not a comparison of normal forms.










/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about fractions";


fn representative(n: &str, p: &str) -> Fraction {
    Fraction::from_predecessor(Term::var(n), Term::var(p))
}
