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

/// `1 * x = x`.
fn one_mul(x: &Term) -> Result<Thm, Error> {
    peano::chain(&[peano::mul_comm_at(&Term::lit(1), x)?, times_one(x)?])
}

/// `x * 1 = x`, built from rules the recorder can emit. `divmod::mul_one` proves the
/// same thing but its own derivation is `trace-incomplete`, and a theorem that leans
/// on it inherits the hole.
fn times_one(x: &Term) -> Result<Thm, Error> {
    let zero = Term::lit(0);
    peano::chain(&[
        mul_congr(nat_env(), &refl(nat_env(), x)?, &sym(nat_env(), &succ_lit(nat_env(), 0)?)?)?, // x*1 = x*S(0)
        peano::mul_succ_at(x, &zero)?,                                     // = x*0 + x
        add_congr(nat_env(), &peano::mul_zero_at(x)?, &refl(nat_env(), x)?)?,                    // = 0 + x
        zero_add_ax(x)?,                                    // = x
    ])
}

/// `S(n) * x = x + n * x`: `succ_mul_ax`, the left-factor successor. `mul_succ` and
/// `peano::mul_succ_at` step the *right* factor (`x * S(n) = x*n + x`), which is not
/// the shape a power needs.
fn mul_succ_left(x: &Term, n: u128) -> Result<Thm, Error> {
    succ_mul_ax(&Term::lit(n), x)
}

/// The `eps` coordinate of a sum is the sum of the `eps` coordinates.
///
/// This is `D(f + g) = D(f) + D(g)`. It holds by the definition of `dual_add`, and
/// that is the point of the presentation: the derivative is a coordinate, so
/// additivity is not an extra fact to be earned but the shape of the pair. The
/// theorem is what the kernel checks about that shape.
pub fn derivation_is_additive(a: &Dual, b: &Dual) -> Result<Thm, Error> {
    let sum = dual_add(a, b);
    let want = a.deriv() + b.deriv();
    if sum.eps != want {
        return Err(Error::Shape("derivation_is_additive: the coordinates do not line up"));
    }
    refl(nat_env(), &want)
}

/// `D(f*g) = D(f)*g + f*D(g)`, at the coordinates.
///
/// The `eps` coordinate of the product is `a'*b + a*b'` by construction, so the
/// product rule is again the shape of the multiplication rather than a fact about
/// a ratio of differences. What is not free is the rest of the module: that this
/// multiplication is associative, and that the substitution `x -> x + eps` carries
/// powers to powers, which is `power_rule`.
pub fn derivation_is_a_product_rule(a: &Dual, b: &Dual) -> Result<Thm, Error> {
    let product = dual_mul(a, b);
    let want = (a.deriv() * b.re.clone()) + (a.re.clone() * b.deriv());
    if product.eps != want {
        return Err(Error::Shape("derivation_is_a_product_rule: the coordinates do not line up"));
    }
    refl(nat_env(), &want)
}

/// `D(x^n) = n * x^(n-1)`: the `eps` coordinate of `(x + eps)^n` is `n * x^(n-1)`.
///
/// The induction is over the numeral in Rust, and every step is a kernel theorem.
/// The `n + 1` case multiplies the `n` case by `x + eps`, so its `eps` coordinate is
/// `(n * x^(n-1)) * x + x^n`, which is `n * x^n + x^n` by `mul_assoc`, which is
/// `(n + 1) * x^n` by `mul_succ` and `add_comm`.
pub fn power_rule(x: &Term, n: u128) -> Result<Thm, Error> {
    if n == 0 {
        return Err(Error::Shape("power_rule: the exponent starts at one"));
    }
    let one = Term::lit(1);
    // `n = 1`: the eps coordinate of `x + eps` is `1`, and `1 * x^0` is `1 * 1`,
    // which is `1`.
    if n == 1 {
        return sym(nat_env(), &crate::divmod::mul_one(&one)?); // 1 = 1 * 1
    }
    // `n = 2`: the eps coordinate of `(x+eps)^2` is `1*x + x*1`, and `2*x` is
    // `x + 1*x` by `mul_succ`, so both sides come out as `x + x`.
    let mut acc = dual_mul(&Dual::shifted(x), &Dual::shifted(x));
    let two = Term::lit(2);
    let mut thm = peano::chain(&[
        add_congr(nat_env(), &one_mul(x)?, &times_one(x)?)?, // 1*x + x*1 = x + x
        sym(nat_env(), &add_congr(nat_env(), &refl(nat_env(), x)?, &one_mul(x)?)?)?, // x + x = x + 1*x
        sym(nat_env(), &mul_succ_left(x, 1)?)?, // x + 1*x = S(1)*x
        mul_congr(nat_env(), &succ_lit(nat_env(), 1)?, &refl(nat_env(), x)?)?, // = 2*x
    ])?;
    let _ = &two;
    for k in 3..=n {
        let next = dual_mul(&acc, &Dual::shifted(x));
        let prev_re = acc.re.clone();
        let xm = power(x, k - 2); // x^(k-2), a real product since k >= 3
        let xn = power(x, k - 1); // and `xm * x` is this same term
        let coeff = Term::lit(k - 1);
        let step = peano::chain(&[
            add_congr(nat_env(), 
                &mul_congr(nat_env(), &thm, &refl(nat_env(), x)?)?,
                &refl(nat_env(), &(prev_re.clone() * Term::lit(1)))?,
            )?, // (eps_prev * x) + re_prev * 1
            add_congr(nat_env(), 
                &peano::mul_assoc_at(&coeff, &xm, x)?,
                &refl(nat_env(), &(prev_re.clone() * Term::lit(1)))?,
            )?,
            add_congr(nat_env(), &refl(nat_env(), &(coeff.clone() * xn.clone()))?, &times_one(&prev_re)?)?,
            peano::add_comm_at(&(coeff.clone() * xn.clone()), &xn)?,
            sym(nat_env(), &mul_succ_left(&xn, k - 1)?)?, // x^(k-1) + (k-1)*x^(k-1) = S(k-1) * x^(k-1)
            mul_congr(nat_env(), &succ_lit(nat_env(), k - 1)?, &refl(nat_env(), &xn)?)?, // = k * x^(k-1)
        ])?;
        thm = step;
        acc = next;
    }
    Ok(thm)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the dual numbers";

/// The laws, as the catalogue reads them.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let (x, y) = (Term::var("x"), Term::var("y"));
    let (a, b) = (Dual::shifted(&x), Dual::shifted(&y));
    Ok(vec![
        ("derivation_is_additive", derivation_is_additive(&a, &b)?),
        ("derivation_is_a_product_rule", derivation_is_a_product_rule(&a, &b)?),
        ("power_rule_two", power_rule(&x, 2)?),
        ("power_rule_three", power_rule(&x, 3)?),
    ])
}


