//! The bounds a guard states, and the use each one makes safe.
//!
//! Eleven defects found in the video readers on 2026-12-11 have one shape: a
//! value read from the stream reaches a shift, a sum, a product or a narrowing
//! cast before anything checked its range. Each fix added a guard, and the
//! arithmetic half of every one of those guards is one of four claims:
//!
//! - a sum of two bounded values stays under the type's ceiling (`sum_fits`),
//! - a product of two bounded values stays under it (`mul_fits`),
//! - a power of two with a bounded exponent stays under it (`shift_fits`),
//! - a value under a field's bound is carried by that field whole
//!   (`cast_fits`, which is `machine::prove_field_is_exact_from` under a name a
//!   reader of this module can find).
//!
//! Nothing here mentions a width except the caller's argument: the same proof
//! serves a u32, an i32, a u64 and an i64, which is what makes one lemma cover
//! sites in four types.
//!
//! What this module does not do is find the guard. A theorem here says "if the
//! value is under this bound, the use is safe"; that the code establishes the
//! bound at that site is a source check, and it belongs in the test that names
//! the site (see `tests/bounds.rs`).

use crate::divmod;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::machine;
use crate::order;
use crate::peano::chain;
use crate::pow;
use crate::recorder::*;
use crate::recorder::nat_env;

/// The largest value a field of `bits` bits carries.
pub fn top(bits: u32) -> Result<u128, Error> {
    if bits == 0 || bits >= 127 {
        sigha_base::law!(limits, format, "a field wider than 126 bits has no top in u128, and bounds::top refuses the width instead of proving a claim about a number the checker cannot hold");
        return Err(Error::Numeral("bounds: a field of 0 bits or of 127 has no top"));
    }
    Ok((1u128 << bits) - 1)
}

/// `a <= A` and `b <= B`  |-  `a + b <= A + B`, with the numerals written down
/// and the sum checked against the field.
pub fn sum_fits_from(bits: u32, ha: &Thm, hb: &Thm) -> Result<Thm, Error> {
    let max = top(bits)?;
    let (_a, a_top) = split_top(ha, "sum_fits_from needs a bound on its first addend")?;
    let (b, b_top) = split_top(hb, "sum_fits_from needs a bound on its second addend")?;
    let total = a_top
        .checked_add(b_top)
        .ok_or(Error::Numeral("sum_fits_from: the two bounds do not add in u128"))?;
    if total > max {
        return Err(Error::Numeral(
            "sum_fits_from: the two bounds can pass the field's top, so the sum is not in it",
        ));
    }
    // a + b <= A + b, then A + b <= A + B
    let left = order::add_le_right(ha, &b)?;
    let right = divmod::add_le_left(hb, &Term::lit(a_top))?;
    let both = order::le_trans(&left, &right)?;
    let numeral = order::le_congr_right(&both, &eval_lit(nat_env(), Op::Add, a_top, b_top)?)?;
    order::le_trans(&numeral, &order::lit_le(total, max)?)
}

/// `a <= A` and `b <= B`  |-  `a * b <= A * B`, checked against the field.
pub fn mul_fits_from(bits: u32, ha: &Thm, hb: &Thm) -> Result<Thm, Error> {
    let max = top(bits)?;
    let (_a, a_top) = split_top(ha, "mul_fits_from needs a bound on its first factor")?;
    let (b, b_top) = split_top(hb, "mul_fits_from needs a bound on its second factor")?;
    let total = a_top
        .checked_mul(b_top)
        .ok_or(Error::Numeral("mul_fits_from: the two bounds do not multiply in u128"))?;
    if total > max {
        return Err(Error::Numeral(
            "mul_fits_from: the two bounds can pass the field's top, so the product is not in it",
        ));
    }
    // a*b <= A*b, then A*b <= A*B
    let left = divmod::mul_le_right(ha, &b)?;
    let right = order::mul_le_left(hb, &Term::lit(a_top))?;
    let both = order::le_trans(&left, &right)?;
    let numeral = order::le_congr_right(&both, &eval_lit(nat_env(), Op::Mul, a_top, b_top)?)?;
    order::le_trans(&numeral, &order::lit_le(total, max)?)
}

/// `n <= K` and `2^n = c`  |-  `c <= 2^bits - 1`.
///
/// This is the shift: `1u32 << n` is `2^n`, so a reader that shifts by a value
/// it read from the stream stays inside its type exactly when the exponent does.
///
/// The law is `pow::pow_monotone`, which is stated at a base `S(j)` and has
/// never been applied at a literal base before: `2` is `S(1)`, so the base is
/// rewritten with `succ_lit` on both the hypothesis and the numeral instance
/// `pow_at(2, K)`. The conclusion is an existential because the witness the
/// monotone law returns is the eigenvariable of its own elimination, and a
/// witness cannot be renamed without an equation.
pub fn shift_fits_from(bits: u32, h_exp: &Thm, h_pow: &Thm) -> Result<Thm, Error> {
    let max = top(bits)?;
    let (n, exp_top) = split_top(h_exp, "shift_fits_from needs a bound on the exponent")?;
    let value = match h_pow.concl() {
        Prop::Pow(base, exponent, value) if *base == Term::lit(2) && *exponent == n => value.clone(),
        _ => {
            return Err(Error::Shape(
                "shift_fits_from needs Pow(2, n, c) for the exponent it is bounding",
            ))
        }
    };
    let top_value = 1u128
        .checked_shl(u32::try_from(exp_top).map_err(|_| Error::Numeral("shift_fits_from: exponent too large"))?)
        .ok_or(Error::Numeral("shift_fits_from: the exponent bound is past 2^127"))?;
    if top_value > max {
        return Err(Error::Numeral(
            "shift_fits_from: the exponent bound can shift a 1 past the field's top",
        ));
    }

    // 2 is S(1): the monotone law is stated at S(j).
    let two_is_succ = succ_lit(nat_env(), 1)?; // S(1) = 2
    let at_succ = pow_congr(nat_env(), &sym(nat_env(), &two_is_succ)?, h_pow)?; // Pow(S(1), n, c)
    // `pow_at` writes its exponent as a successor chain, so the numeral the law
    // states (`Lit K`) has to be read onto it before the law can take it.
    let top_pow = pow::pow_at(2, exp_top)?;
    let top_pow = pow_congr(nat_env(), &numeral_succ(exp_top)?, &top_pow)?; // Pow(2, Lit K, Lit 2^K)
    let top_at_succ = pow_congr(nat_env(), &sym(nat_env(), &two_is_succ)?, &top_pow)?; // Pow(S(1), Lit K, Lit)

    let law = pow::pow_monotone()?;
    let law = all_elim(nat_env(), &law, &Term::lit(1))?; // j
    let law = all_elim(nat_env(), &law, &n)?; // m
    let law = all_elim(nat_env(), &law, &bound_witness(h_exp)?)?; // k, the witness n <= K carries
    let law = all_elim(nat_env(), &law, &Term::lit(exp_top))?; // n
    let law = all_elim(nat_env(), &law, &value)?; // b
    let law = all_elim(nat_env(), &law, &Term::lit(top_value))?; // c
    let step = imp_elim(nat_env(), &imp_elim(nat_env(), &imp_elim(nat_env(), &law, h_exp)?, &at_succ)?, &top_at_succ)?;

    let eigen = Term::var("__w0");
    let assumed = match step.concl() {
        Prop::Exists(name, body) => subst(body, name, &eigen)?,
        _ => return Err(Error::Shape("shift_fits_from: the monotone law is not an existential")),
    };
    let branch = {
        let under = assume(nat_env(), assumed.clone())?; // c <= 2^K, witness w0
        let room = max - top_value;
        let up = order::le_trans(&under, &order::lit_le(top_value, max)?)?;
        exists_intro(nat_env(), 
            &Prop::Le(value.clone(), Term::lit(max), Term::var("__w")),
            "__w",
            &(eigen.clone() + Term::lit(room)),
            &up,
        )?
    };
    exists_elim(nat_env(), &step, "__w0", &branch)
}

/// `a <= A` and `b <= B`  |-  `a + b <= 2^bits - 1`, from the two bounds as
/// assumptions.
pub fn sum_fits(bits: u32, a_top: u128, b_top: u128) -> Result<(Vec<Prop>, Thm), Error> {
    let (a, b) = (Term::var("__a"), Term::var("__b"));
    let (ka, kb) = (Term::var("__ka"), Term::var("__kb"));
    let pre = vec![
        Prop::Le(a.clone(), Term::lit(a_top), ka),
        Prop::Le(b.clone(), Term::lit(b_top), kb),
    ];
    let (ha, hb) = (assume(nat_env(), pre[0].clone())?, assume(nat_env(), pre[1].clone())?);
    Ok((pre, sum_fits_from(bits, &ha, &hb)?))
}

/// `a <= A` and `b <= B`  |-  `a * b <= 2^bits - 1`, from the two bounds as
/// assumptions.
pub fn mul_fits(bits: u32, a_top: u128, b_top: u128) -> Result<(Vec<Prop>, Thm), Error> {
    let (a, b) = (Term::var("__a"), Term::var("__b"));
    let (ka, kb) = (Term::var("__ka"), Term::var("__kb"));
    let pre = vec![
        Prop::Le(a.clone(), Term::lit(a_top), ka),
        Prop::Le(b.clone(), Term::lit(b_top), kb),
    ];
    let (ha, hb) = (assume(nat_env(), pre[0].clone())?, assume(nat_env(), pre[1].clone())?);
    Ok((pre, mul_fits_from(bits, &ha, &hb)?))
}

/// `n <= K` and `2^n = c`  |-  `c <= 2^bits - 1`, from both as assumptions.
pub fn shift_fits(bits: u32, exp_top: u128) -> Result<(Vec<Prop>, Thm), Error> {
    let n = Term::var("__n");
    let pre = vec![
        Prop::Le(n.clone(), Term::lit(exp_top), Term::var("__kn")),
        Prop::Pow(Term::lit(2), n, Term::var("__c")),
    ];
    let (h_exp, h_pow) = (assume(nat_env(), pre[0].clone())?, assume(nat_env(), pre[1].clone())?);
    Ok((pre, shift_fits_from(bits, &h_exp, &h_pow)?))
}

/// `DivMod(a, k, q, r, w)`  |-  `q <= a` and `S(r) <= k`.
///
/// `forall m. forall a. exists q r w. DivMod(a, S(m), q, r, w) and q <= a and S(r) <= S(m)`:
/// both outputs of a division bounded by its input, from a division the caller
/// does not have to supply.
///
/// The recorded remainder equation `S(r) + w = k` supplies both the strict
/// remainder bound and the witness `r + w` to `1 <= k`. Multiplying the latter by
/// `q` gives `q <= q*k`, and the dividend equation gives `q*k <= a`. This needs
/// no extra premise and works even when `k` is a variable.
///
/// The two bounds are read off the division `divmod_total` produces, inside the
/// existential that states it: nothing is assumed, and a caller holding its own
/// division reaches these bounds through `divmod_unique`, which says the
/// division here is the one it holds.
pub fn divmod_bounds() -> Result<Thm, Error> {
    let (m, a) = (Term::var("m"), Term::var("a"));
    let k = Term::Succ(Box::new(m.clone()));
    let total = all_elim(nat_env(), &all_elim(nat_env(), &divmod::divmod_total()?, &m)?, &a)?;
    let t = divmod::close_division(&total, &a, &k, |h| {
        let Some((_, k, q, r, w)) = crate::divmod::unpack(h.concl()) else {
            return Err(Error::Shape("divmod_bounds needs a division with remainder"));
        };
        let (k, q, r, w) = (&k, &q, &r, &w);
        let zero = Term::lit(0);
        let one = Term::lit(1);
        let room = r.clone() + w.clone();
        let positive = chain(&[
            add_congr(nat_env(), &sym(nat_env(), &succ_lit(nat_env(), 0)?)?, &refl(nat_env(), &room)?)?, // 1 + room = S(0) + room
            succ_add_ax(&zero, &room)?,                      // S(0) + room = S(0 + room)
            succ_congr(nat_env(), &zero_add_ax(&room)?)?,               // S(0 + room) = S(room)
            sym(nat_env(), &succ_add_ax(r, w)?)?,                       // S(room) = S(r) + w
            crate::divmod::divmod_lt(h)?,                                   // S(r) + w = k
        ])?;
        let one_le_k = le_intro(nat_env(), &one, k, &room, &positive)?;
        let q_under_product = order::le_congr_left(
            &sym(nat_env(), &divmod::mul_one(q)?)?,
            &order::mul_le_left(&one_le_k, q)?,
        )?;
        let qk = q.clone() * k.clone();
        let under = divmod::le_add_right(&qk, r)?; // q*k <= q*k + r
        let product_le = order::le_congr_right(&under, &sym(nat_env(), &crate::divmod::divmod_eq(h)?)?)?; // q*k <= a
        let quotient = order::le_trans(&q_under_product, &product_le)?;
        let sr = Term::Succ(Box::new(r.clone()));
        let remainder = le_intro(nat_env(), &sr, k, w, &crate::divmod::divmod_lt(h)?)?;
        and_intro(nat_env(), &quotient, &remainder)
    })?;
    all_intro(nat_env(), "m", &t)
}

/// `w <= bound`  |-  the `bits`-bit field carries `w` whole.
///
/// A narrowing cast keeps the low `bits` bits, which is `w % 2^bits`, so the
/// claim is the division's quotient zero and its remainder `w`. The bound need
/// not be the field's own top: a signed field's top is half of it (`i32`'s is
/// `2^31 - 1`), and `prove_len_is_exact` carries a stated bound up to the
/// field's top before the division lemma is applied. A bound past the top is
/// refused here rather than proved about a value the field cannot hold.
pub fn cast_fits(bits: u32, bound: u128) -> Result<(Prop, Thm), Error> {
    let max = top(bits)?;
    if bound > max {
        return Err(Error::Numeral("cast_fits: the bound is past the field's top"));
    }
    machine::prove_len_is_exact(bits, bound)
}

/// `S(S(...S(0)...)) = Lit n`: the numeral `pow_at` writes as a successor chain,
/// read as the literal the monotone law states.
fn numeral_succ(n: u128) -> Result<Thm, Error> {
    if n == 0 {
        return refl(nat_env(), &Term::lit(0));
    }
    let mut t = succ_lit(nat_env(), 0)?; // S(0) = 1
    for k in 1..n {
        t = trans(nat_env(), &succ_congr(nat_env(), &t)?, &succ_lit(nat_env(), k)?)?; // S^(k+1)(0) = k+1
    }
    Ok(t)
}

/// The term and the top of an inequality `x <= Lit(top)`.
fn split_top(t: &Thm, why: &'static str) -> Result<(Term, u128), Error> {
    match t.concl() {
        Prop::Le(x, Term::Lit(top), _) => Ok((x.clone(), *top)),
        _ => Err(Error::Shape(why)),
    }
}

/// The witness an inequality carries, which the monotone law wants as its `k`.
fn bound_witness(t: &Thm) -> Result<Term, Error> {
    match t.concl() {
        Prop::Le(_, _, k) => Ok(k.clone()),
        _ => Err(Error::Shape("bounds: an inequality has a witness")),
    }
}
