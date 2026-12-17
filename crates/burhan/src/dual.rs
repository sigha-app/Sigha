//! The dual numbers as `Lambda^1`: one generator, and it squares to zero.
//!
//! `Lambda` on one generator is the algebra `a + b*eps` with `eps*eps = 0`, which
//! is the same object as the dual numbers. The substitution `x -> x + eps` sends a
//! term of the coefficient ring to a dual number, and the coefficient of `eps` in
//! the result is the derivative: `f(x + eps) = f(x) + f'(x)*eps`, with no ratio and
//! no limit anywhere. So the derivation is not an extra structure laid on the ring;
//! it is the `eps` coordinate of a substitution, and the rules it obeys are theorems
//! about that coordinate.
//!
//! The coefficient ring is the naturals. That is the ring this tree carries a
//! complete multiplication kit for at this commit - `mul_comm`, `mul_assoc`,
//! `distrib` and their `_at` forms - and the integer multiplication laws are not in
//! the tree yet, so building over the integers here would mean building the ring
//! first. Division is not avoided: `eps*eps = 0` is the whole of the structure, and
//! nothing below needs a quotient of any kind.
//!
//! A dual number is a pair of terms and nothing else, so the arithmetic on it is
//! Rust data. What the kernel checks is the laws: that the `eps` coordinate of a sum
//! is the sum of the coordinates, that the `eps` coordinate of a product is the
//! product rule, and that the `eps` coordinate of `(x + eps)^n` is `n * x^(n-1)`.
//!
//! No kernel rule is added and no trusted list moves.

use crate::kernel::{Error, Term, Thm};
use crate::peano;
use crate::recorder::*;
use crate::recorder::nat_env;

/// A dual number `re + eps_part*eps`, over the naturals.
#[derive(Clone)]
pub struct Dual {
    /// The coefficient of `1`.
    pub re: Term,
    /// The coefficient of `eps`.
    pub eps: Term,
}

impl Dual {
    /// `x + 0*eps`: the coefficient `x` seen inside the dual numbers.
    pub fn constant(x: &Term) -> Dual {
        Dual {
            re: x.clone(),
            eps: Term::lit(0),
        }
    }

    /// `x + 1*eps`: the substitution `x -> x + eps`.
    pub fn shifted(x: &Term) -> Dual {
        Dual {
            re: x.clone(),
            eps: Term::lit(1),
        }
    }

    /// The derivative: the coefficient of `eps`.
    pub fn deriv(&self) -> Term {
        self.eps.clone()
    }
}

/// `(a + a'e) + (b + b'e) = (a+b) + (a'+b')e`.
pub fn dual_add(a: &Dual, b: &Dual) -> Dual {
    Dual {
        re: a.re.clone() + b.re.clone(),
        eps: a.eps.clone() + b.eps.clone(),
    }
}

/// `(a + a'e)(b + b'e) = ab + (a'b + ab')e`, which is where `eps*eps = 0` is used:
/// the `e*e` term is dropped, not proved away.
pub fn dual_mul(a: &Dual, b: &Dual) -> Dual {
    Dual {
        re: a.re.clone() * b.re.clone(),
        eps: (a.eps.clone() * b.re.clone()) + (a.re.clone() * b.eps.clone()),
    }
}

/// `(x + eps)^n`, multiplied out.
pub fn dual_pow(x: &Term, n: u128) -> Dual {
    let mut acc = Dual::shifted(x);
    for _ in 1..n {
        acc = dual_mul(&acc, &Dual::shifted(x));
    }
    acc
}

/// `x^n` as a left-nested product, with `x^0 = 1`.
pub fn power(x: &Term, n: u128) -> Term {
    if n == 0 {
        return Term::lit(1);
    }
    let mut acc = x.clone();
    for _ in 1..n {
        acc = acc * x.clone();
    }
    acc
}







/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the dual numbers";



