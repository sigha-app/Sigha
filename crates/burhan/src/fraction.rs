//! Nonnegative fractions as representatives with positive denominators.
//! Equality of values is a proposition, not equality of representatives.
//! This is a library, not a general quotient type.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::numeral::Op;
use crate::recorder::{assume, eval_lit, exists_elim, imp_elim, imp_intro, lit_ne, mul_congr, refl, succ_add_ax, succ_lit, succ_mul_ax, sym, trans};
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
            .ok_or(Error::Numeral("fraction: denominator must be positive"))?;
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

    /// The raw product of two denominators is exactly the successor used by
    /// both operations. This equality is needed to transport their proofs.
    pub fn denominator_product(&self, other: &Self) -> Result<Thm, Error> {
        let tail = self.predecessor.clone() * other.denominator();
        trans(nat_env(), 
            &succ_mul_ax(&self.predecessor, &other.denominator())?,
            &succ_add_ax(&other.predecessor, &tail)?,
        )
    }

    pub fn equivalent_refl(&self) -> Result<Thm, Error> {
        refl(nat_env(), &(self.numerator.clone() * self.denominator()))
    }

    /// `a/b <= c/d` is the tree's own `Le`: some `k` with `a*d + k = c*b`.
    ///
    /// The denominator is a successor by construction - `from_predecessor` keeps
    /// `S(p)`, never a numeral that could be zero - so cross-multiplying is
    /// monotone with no hypothesis about signs, and this relation needs no case
    /// split that the rest of the tree does not already have.
    pub fn le(&self, other: &Self, witness: Term) -> Prop {
        Prop::Le(
            self.numerator.clone() * other.denominator(),
            other.numerator.clone() * self.denominator(),
            witness,
        )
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





/// `u*(v*w) = (v*u)*w`, from the two named laws and nothing else.
fn pull_out(u: &Term, v: &Term, w: &Term) -> Result<Thm, Error> {
    peano::chain(&[
        sym(nat_env(), &peano::mul_assoc_at(u, v, w)?)?, // u*(v*w) = (u*v)*w
        mul_congr(nat_env(), &peano::mul_comm_at(u, v)?, &refl(nat_env(), w)?)?, // = (v*u)*w
    ])
}

/// `(x*y)*z = (x*z)*y`: the last two factors swap.
fn swap_last(x: &Term, y: &Term, z: &Term) -> Result<Thm, Error> {
    peano::chain(&[
        sym(nat_env(), &pull_out(y, x, z)?)?, // (x*y)*z = y*(x*z)
        peano::mul_comm_at(y, &(x.clone() * z.clone()))?, // = (x*z)*y
    ])
}

/// `equivalent(a, a')  |-  le(a, b) -> le(a', b)`.
///
/// The left argument of an inequality may be replaced by an equal fraction: the
/// cross-products `a.num * a'.den` and `a'.num * a.den` are the same number by
/// the hypothesis, and the rest of the spine multiplies through by `a'.den` and
/// cancels it. No ring: every rearrangement is `pull_out`, `swap_last` or one
/// `mul_le_left`.
pub fn fraction_le_respects_the_left_equivalence() -> Result<Thm, Error> {
    let a = representative("n1", "p1");
    let ap = representative("n2", "p2");
    let b = representative("n3", "p3");

    let hyp = a.equivalent(&ap);
    let h = assume(nat_env(), hyp.clone())?;
    let from = a.le_exists(&b, "k");
    let k0 = Term::var("k0");
    let body_at = a.le(&b, k0.clone());
    let ex = assume(nat_env(), from.clone())?;
    let hle = assume(nat_env(), body_at.clone())?;

    let (x, x2) = (a.numerator.clone(), ap.numerator.clone());
    let (ad, apd, bd) = (a.denominator(), ap.denominator(), b.denominator());
    let bn = b.numerator.clone();

    // S(p2)*(n1*S(p3)) <= S(p2)*(n3*S(p1))
    let scaled = order::mul_le_left(&hle, &apd)?;
    // S(p2)*(n1*S(p3)) = (n1*S(p2))*S(p3)
    let moved_left = order::le_congr_left(&sym(nat_env(), &pull_out(&apd, &x, &bd)?)?, &scaled)?;
    // S(p2)*(n3*S(p1)) = (n3*S(p2))*S(p1)
    let moved_right = order::le_congr_right(&moved_left, &pull_out(&apd, &bn, &ad)?)?;
    // (n1*S(p2))*S(p3) = (n2*S(p1))*S(p3)
    let cross = mul_congr(nat_env(), &h, &refl(nat_env(), &bd)?)?;
    let substituted = order::le_congr_left(&sym(nat_env(), &cross)?, &moved_right)?;
    // (n2*S(p1))*S(p3) = (n2*S(p3))*S(p1)
    let turned = order::le_congr_left(&swap_last(&x2, &bd, &ad)?, &substituted)?;
    // (n2*S(p3))*S(p1) <= (n3*S(p2))*S(p1) gives n2*S(p3) <= n3*S(p2)
    let cancel = order::le_mul_cancel_right(
        &(x2.clone() * bd.clone()),
        &(bn.clone() * apd.clone()),
        &a.predecessor,
        &(apd.clone() * k0.clone()),
    )?;
    let proved = imp_elim(nat_env(), &cancel, &turned)?;
    let opened = exists_elim(nat_env(), &ex, "k0", &proved)?;
    let directed = imp_intro(nat_env(), &from, &opened)?;
    let closed = imp_intro(nat_env(), &hyp, &directed)?;
    close(closed, &["n1", "p1", "n2", "p2", "n3", "p3"])
}

/// `equivalent(b, b')  |-  le(a, b) -> le(a, b')`.
///
/// The right argument, and the same spine with the factor on the other side:
/// multiply by `b'.den`, move the two sums to the shape `(x*S(p3))*S(p2)`, use
/// the hypothesis to replace `b.num*S(p3)` by `b'.num*S(p2)`, then cancel
/// `S(p2)`.
pub fn fraction_le_respects_the_right_equivalence() -> Result<Thm, Error> {
    let a = representative("n1", "p1");
    let b = representative("n2", "p2");
    let bp = representative("n3", "p3");

    let hyp = b.equivalent(&bp);
    let h = assume(nat_env(), hyp.clone())?;
    let from = a.le_exists(&b, "k");
    let k0 = Term::var("k0");
    let body_at = a.le(&b, k0.clone());
    let ex = assume(nat_env(), from.clone())?;
    let hle = assume(nat_env(), body_at.clone())?;

    let (x, ad) = (a.numerator.clone(), a.denominator());
    let (bn, bd) = (b.numerator.clone(), b.denominator());
    let (bpn, bpd) = (bp.numerator.clone(), bp.denominator());

    // S(p3)*(n1*S(p2)) <= S(p3)*(n2*S(p1))
    let scaled = order::mul_le_left(&hle, &bpd)?;
    // S(p3)*(n1*S(p2)) = (n1*S(p3))*S(p2)
    let moved_left = order::le_congr_left(&sym(nat_env(), &pull_out(&bpd, &x, &bd)?)?, &scaled)?;
    // S(p3)*(n2*S(p1)) = (n2*S(p3))*S(p1)
    let moved_right = order::le_congr_right(&moved_left, &pull_out(&bpd, &bn, &ad)?)?;
    // (n2*S(p3))*S(p1) = (n3*S(p2))*S(p1)
    let cross = mul_congr(nat_env(), &h, &refl(nat_env(), &ad)?)?;
    let substituted = order::le_congr_right(&moved_right, &cross)?;
    // (n3*S(p2))*S(p1) = (n3*S(p1))*S(p2)
    let turned = order::le_congr_right(&substituted, &sym(nat_env(), &swap_last(&bpn, &ad, &bd)?)?)?;
    // (n1*S(p3))*S(p2) <= (n3*S(p1))*S(p2) gives n1*S(p3) <= n3*S(p1)
    let cancel = order::le_mul_cancel_right(
        &(x.clone() * bpd.clone()),
        &(bpn.clone() * ad.clone()),
        &b.predecessor,
        &(bpd.clone() * k0.clone()),
    )?;
    let proved = imp_elim(nat_env(), &cancel, &turned)?;
    let opened = exists_elim(nat_env(), &ex, "k0", &proved)?;
    let directed = imp_intro(nat_env(), &from, &opened)?;
    let closed = imp_intro(nat_env(), &hyp, &directed)?;
    close(closed, &["n1", "p1", "n2", "p2", "n3", "p3"])
}

/// `equivalent(a, b) -> equivalent(b, c) -> equivalent(a, c)`.
///
/// Cross-multiply the two hypotheses by the missing denominators so both speak
/// about `n2 * a.den * c.den`: the first by `c.den` on the right, the second by
/// `a.den` on the right. `swap_last` turns the two sides into
/// `(x * c.den) * b.den` and `(y * a.den) * b.den`, and `mul_cancel` at
/// `b.den = S(p2)` drops the common factor. Every step is a named
/// rearrangement; nothing goes through the prover and nothing is transported.
pub fn fraction_transitive() -> Result<Thm, Error> {
    let a = representative("n1", "p1");
    let b = representative("n2", "p2");
    let c = representative("n3", "p3");
    let (ad, bd, cd) = (a.denominator(), b.denominator(), c.denominator());
    let (an, bn, cn) = (
        a.numerator.clone(),
        b.numerator.clone(),
        c.numerator.clone(),
    );

    let ab = a.equivalent(&b);
    let bc = b.equivalent(&c);
    let h1 = assume(nat_env(), ab.clone())?;
    let h2 = assume(nat_env(), bc.clone())?;

    // (n1*S(p2))*S(p3) = (n2*S(p1))*S(p3)
    let left_scaled = mul_congr(nat_env(), &h1, &refl(nat_env(), &cd)?)?;
    // (n2*S(p1))*S(p3) = (n2*S(p3))*S(p1)
    let left_turned = trans(nat_env(), &left_scaled, &swap_last(&bn, &ad, &cd)?)?;
    // (n2*S(p3))*S(p1) = (n3*S(p2))*S(p1)
    let right_scaled = mul_congr(nat_env(), &h2, &refl(nat_env(), &ad)?)?;
    // (n3*S(p2))*S(p1) = (n3*S(p1))*S(p2)
    let right_turned = trans(nat_env(), &right_scaled, &swap_last(&cn, &bd, &ad)?)?;
    // (n1*S(p2))*S(p3) = (n3*S(p1))*S(p2)
    let spine = trans(nat_env(), &left_turned, &right_turned)?;
    // (n1*S(p3))*S(p2) = (n1*S(p2))*S(p3)
    let start = sym(nat_env(), &swap_last(&an, &bd, &cd)?)?;
    let joined = trans(nat_env(), &start, &spine)?;

    let cancel = crate::at!(
        peano::mul_cancel()?,
        &(an.clone() * cd.clone()),
        &(cn.clone() * ad.clone()),
        &b.predecessor
    )?;
    let result = imp_elim(nat_env(), &cancel, &joined)?;
    close(
        imp_intro(nat_env(), &ab, &imp_intro(nat_env(), &bc, &result)?)?,
        &["n1", "p1", "n2", "p2", "n3", "p3"],
    )
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about fractions";

/// The list this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("fraction_le_respects_the_left_equivalence", fraction_le_respects_the_left_equivalence()?),
        ("fraction_le_respects_the_right_equivalence", fraction_le_respects_the_right_equivalence()?),
        ("fraction_symmetric", fraction_symmetric()?),
        ("fraction_transitive", fraction_transitive()?),
    ])
}

fn representative(n: &str, p: &str) -> Fraction {
    Fraction::from_predecessor(Term::var(n), Term::var(p))
}

fn close(t: Thm, names: &[&str]) -> Result<Thm, Error> {
    crate::tactics::close_at(&t, names)
}

/// Equality of values is symmetric, regardless of the representatives.
pub fn fraction_symmetric() -> Result<Thm, Error> {
    let (a, b) = (representative("n1", "p1"), representative("n2", "p2"));
    let eq = a.equivalent(&b);
    let reversed = sym(nat_env(), &assume(nat_env(), eq.clone())?)?;
    close(
        imp_intro(nat_env(), &eq, &reversed)?,
        &["n1", "p1", "n2", "p2"],
    )
}





/// Decide equality of numeral representatives by producing either a proof of
/// equality or a proof of its negation. Overflow and symbolic inputs are errors.
pub fn fraction_literal_comparison(a: &Fraction, b: &Fraction) -> Result<Thm, Error> {
    let side = |n: &Term, d: &Term| -> Result<Thm, Error> {
        let (&Term::Lit(n), &Term::Lit(p)) = (n, d) else {
            return Err(Error::Shape(
                "fraction: comparison requires literal representatives",
            ));
        };
        let den = succ_lit(nat_env(), p)?;
        let Prop::Eq(_, Term::Lit(value)) = den.concl() else {
            return Err(Error::Shape("fraction: expected a numeral denominator"));
        };
        trans(nat_env(), 
            &mul_congr(nat_env(), &refl(nat_env(), &Term::lit(n))?, &den)?,
            &eval_lit(nat_env(), Op::Mul, n, *value)?,
        )
    };
    if matches!((&a.numerator, &a.predecessor), (Term::Lit(_), Term::Lit(_)))
        && a.numerator == b.numerator
        && a.predecessor == b.predecessor
    {
        return a.equivalent_refl();
    }
    let left = side(&a.numerator, &b.predecessor)?;
    let right = side(&b.numerator, &a.predecessor)?;
    if let (Prop::Eq(_, l), Prop::Eq(_, r)) = (left.concl(), right.concl()) {
        if l == r {
            return trans(nat_env(), &left, &sym(nat_env(), &right)?);
        }
    }
    let claim = a.equivalent(b);
    let assumption = assume(nat_env(), claim.clone())?;
    let different = peano::chain(&[sym(nat_env(), &left)?, assumption, right])?;
    imp_intro(nat_env(), &claim, &lit_ne(&different)?)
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
            assert!(matches!(result.denominator(), Term::Succ(_)));
            assert_eq!(
                proof.concl(),
                &Prop::Eq(a.denominator() * b.denominator(), result.denominator())
            );
        }
    }

    #[test]
    fn symbolic_equivalence_and_congruence_have_the_expected_closed_statements() {
        let (a, b, c, _d) = (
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
        let left = fraction_le_respects_the_left_equivalence().unwrap();
        assert_eq!(
            peel(&left, &names[..6]),
            &implies(
                a.equivalent(&b),
                implies(
                    Prop::Exists("k".to_string(), Box::new(a.le(&c, Term::var("k")))),
                    Prop::Exists(
                        "k".to_string(),
                        Box::new(Prop::Eq(
                            b.numerator.clone() * c.denominator() + Term::var("k"),
                            c.numerator.clone() * b.denominator(),
                        )),
                    ),
                )
            )
        );
        let right = fraction_le_respects_the_right_equivalence().unwrap();
        assert_eq!(
            peel(&right, &names[..6]),
            &implies(
                b.equivalent(&c),
                implies(
                    Prop::Exists("k".to_string(), Box::new(a.le(&b, Term::var("k")))),
                    Prop::Exists(
                        "k".to_string(),
                        Box::new(Prop::Eq(
                            a.numerator.clone() * c.denominator() + Term::var("k"),
                            c.numerator.clone() * a.denominator(),
                        )),
                    ),
                )
            )
        );
        println!(
            "kernel steps: symmetry {}, left {}, right {}",
            symmetric.steps(),
            left.steps(),
            right.steps()
        );
    }
}

// A note on `le` and equivalence, because the shape of the proof is decided here
// and not in the lemma.
//
// `le(a/b, c/d)` is `Le(a*d, c*b)`, and `le(a'/b', c/d)` is `Le(a'*d, c*b')`. The
// two are not the same statement and no rewriting makes them one: `a/b = a'/b'`
// does not give `a = a'` (1/2 = 2/4 and 1 != 2), so the terms being compared
// cannot be replaced term by term. The only route is to multiply both statements
// by a common positive factor until the cross products agree, and then divide it
// out again - and dividing it out is multiplicative cancellation for `Le`:
//
//     a * S(m) <= b * S(m)  |-  a <= b
//
// `order.rs` has the additive form (`le_cancel_right`) and the one-sided
// multiplicative form (`mul_le_left`), and it does not have this one. Without it
// the equivalence lemma is not provable, so it is the lemma the work depends on,
// and it is not a formality: `Le(a*Sm, b*Sm, k)` is `a*Sm + k = b*Sm`, the sum
// blocks `mul_cancel`, and the honest route is the order itself - if `b < a` then
// `b*Sm < a*Sm`, so `a <= b` follows from trichotomy, which needs the strict order
// `order.rs` builds for `le_antisym_of` and `le_trans`.
//
// The other definition in this file, `le_by_quotient`, has the opposite property:
// its invariance is two existing theorems, and its totality and antisymmetry are
// the arithmetic. Which of the two carries the module is a choice about where to
// spend the proof, not a choice about which is true; the two are equivalent, and
// the equivalence is the cancellation lemma above.

#[cfg(test)]
mod script_probe {
    use super::*;

    /// `fraction_symmetric`, the implication shape: `under!` then `close!`.
    #[test]
    fn fraction_symmetric_as_a_script() -> Result<(), Error> {
        let hand = super::fraction_symmetric().expect("hand");
        let (a, b) = (representative("n1", "p1"), representative("n2", "p2"));
        let eq = a.equivalent(&b);
        let t = crate::under!(eq.clone(), |h| { Ok::<Thm, Error>(sym(nat_env(), &h)?) }).expect("under");
        let script = crate::close!(t, "n1", "p1", "n2", "p2").expect("close");
        crate::tactics::report_probe("fraction_symmetric", &hand, &script);
        Ok(())
    }
}
