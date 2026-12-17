//! Binding a theorem about unbounded naturals to what a u64 machine does.
//!
//! One source, two readings: a function written once over `Arith` is run at u64
//! (the real code) and at `Term` (the term the kernel reasons about).
use crate::kernel::*;
use crate::numeral::{eval_lit, succ_lit, Op};
use crate::order;
use crate::peano;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts, apply_parts};
use std::collections::HashMap;

pub const MAX: u128 = u64::MAX as u128;

pub trait Arith: std::ops::Add<Output = Self> + std::ops::Mul<Output = Self> + Sized {
    fn lit(n: u64) -> Self;
}
impl Arith for u64 { fn lit(n: u64) -> u64 { n } }
impl Arith for Term { fn lit(n: u64) -> Term { Term::Lit(n as u128) } }

/// The function under proof, written once.
pub fn double_plus_one<T: Arith>(x: T) -> T { T::lit(2) * x + T::lit(1) }

/// The multiplication `sigha_base::pixels::rgba_bytes` performs, written once and
/// run at u64 (the real function's arithmetic) and at `Term` (the term the
/// kernel proves things about).
pub fn rgba_bytes<T: Arith>(w: T, h: T) -> T { w * h * T::lit(4) }

/// The multiplication `sigha_base::pixels::render_rgb_bytes` performs, written once.
pub fn render_rgb_bytes<T: Arith>(w: T, h: T) -> T { w * h * T::lit(3) }

/// Unbounded evaluation (the meaning the kernel proves things about).
pub fn eval_math(e: &Term, env: &HashMap<String, u128>) -> Option<u128> {
    Some(match e {
        Term::Var(v) => *env.get(v)?,
        Term::Lit(n) => *n,
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); eval_math(a, env)?.checked_add(eval_math(b, env)?)? },
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); eval_math(a, env)?.checked_mul(eval_math(b, env)?)? },
        Term::Succ(a) => eval_math(a, env)?.checked_add(1)?,
        // a name has no value until it is unfolded, and unfolding is not this
        // function's business: the term to evaluate is the expanded one.
        Term::App(_, _) => { return None },
    })
}
/// u64 evaluation: None as soon as any node leaves u64 (what debug Rust panics on).
pub fn eval_u64(e: &Term, env: &HashMap<String, u64>) -> Option<u64> {
    match e {
        Term::Var(v) => env.get(v).copied(),
        Term::Lit(n) => u64::try_from(*n).ok(),
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); eval_u64(a, env)?.checked_add(eval_u64(b, env)?) },
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); eval_u64(a, env)?.checked_mul(eval_u64(b, env)?) },
        Term::Succ(a) => eval_u64(a, env)?.checked_add(1),
        Term::App(_, _) => { None },
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum CertError {
    /// No theorem supplied for this node.
    Missing(Term),
    /// Theorem is not `node <= u64::MAX`.
    WrongClaim(Term),
    /// Theorem rests on a hypothesis the stated precondition does not contain.
    ExtraHyp(Term),
    /// A literal does not fit in u64.
    BadLit(u128),
    /// The term still names a definition: expand it before certifying.
    Named(Term),
}

/// Proof that, whenever `pre` holds, no node of `expr` leaves u64.
#[derive(Debug)]
pub struct Certificate { pub expr: Term, pub pre: Vec<Prop>, pub nodes_checked: usize }

pub fn certify_no_overflow(expr: &Term, pre: &[Prop], proofs: &[Thm]) -> Result<Certificate, CertError> {
    let mut n = 0;
    walk(expr, pre, proofs, &mut n)?;
    Ok(Certificate { expr: expr.clone(), pre: pre.to_vec(), nodes_checked: n })
}
fn walk(e: &Term, pre: &[Prop], proofs: &[Thm], n: &mut usize) -> Result<(), CertError> {
    match e {
        Term::Var(_) => { sigha_base::law!(catchall); Ok(()) },
        Term::App(_, _) => { Err(CertError::Named(e.clone())) },
        Term::Lit(v) => if *v <= MAX { Ok(()) } else { Err(CertError::BadLit(*v)) },
        Term::Succ(a) => {
            walk(a, pre, proofs, n)?;
            let t = proofs.iter().find(|t| matches!(t.concl(), Prop::Le(l, _, _) if l == e))
                .ok_or_else(|| CertError::Missing(e.clone()))?;
            if !matches!(t.concl(), Prop::Le(_, Term::Lit(m), _) if *m == MAX) {
                return Err(CertError::WrongClaim(e.clone()));
            }
            if t.hyps().iter().any(|h| !pre.contains(h)) { return Err(CertError::ExtraHyp(e.clone())); }
            *n += 1;
            Ok(())
        }
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, c) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); walk(a, pre, proofs, n)?;
            walk(c, pre, proofs, n)?;
            let t = proofs.iter().find(|t| matches!(t.concl(), Prop::Le(l, _, _) if l == e))
                .ok_or_else(|| CertError::Missing(e.clone()))?;
            if !matches!(t.concl(), Prop::Le(_, Term::Lit(m), _) if *m == MAX) {
                return Err(CertError::WrongClaim(e.clone()));
            }
            if t.hyps().iter().any(|h| !pre.contains(h)) { return Err(CertError::ExtraHyp(e.clone())); }
            *n += 1;
            Ok(())
        }
    }
}

/// Build the proof for `2*x+1` under `x <= bound`. Every step is a kernel rule.
///
/// The precondition carries the witness: `x + k = bound` for some `k` the
/// caller never sees, which is what `x <= bound` means.
pub fn prove_double_plus_one(bound: u128) -> Result<(Vec<Prop>, Vec<Thm>, Term), Error> {
    let x = Term::var("x");
    let (two, one) = (Term::lit(2), Term::lit(1));
    let k = Term::var("k");
    let hyp = Prop::Le(x.clone(), Term::lit(bound), k.clone());
    let h = assume(nat_env(), hyp.clone())?;
    // 2*x <= 2*bound, with the numeral 2*bound written down
    let s1 = order::mul_le_left(&h, &two)?; // 2*x <= 2*bound
    let s1 = order::le_congr_right(&s1, &eval_lit(nat_env(), Op::Mul, 2, bound)?)?; // right side is Lit(2b)
    // node 1: 2*x <= MAX
    let n1 = order::le_trans(&s1, &order::lit_le(2 * bound, MAX)?)?;
    // node 2: 2*x + 1 <= MAX
    let s2 = order::add_le_right(&s1, &one)?; // 2*x + 1 <= Lit(2b) + 1
    let s2 = order::le_congr_right(&s2, &eval_lit(nat_env(), Op::Add, 2 * bound, 1)?)?;
    let n2 = order::le_trans(&s2, &order::lit_le(2 * bound + 1, MAX)?)?;
    Ok((vec![hyp], vec![n1, n2], two * x + one))
}

/// The proof that `w * h * per_pixel` cannot leave u64, under the precondition
/// the tree actually establishes for that raster.
///
/// `util::check_pixels` refuses a picture whose pixel count is over
/// `sigha_base::pixels::MAX_PIXELS`, and `pdf_raster` refuses a page whose RGB render
/// is over `sigha_base::pixels::MAX_RENDER_BYTES`, so on the path that allocates the
/// product is under `budget`. That is the third hypothesis. The first two are
/// the type: `w` and `h` are `u32`, so each is at most 4_294_967_295.
///
/// The `w*h` node needs no budget at all: the largest product the type allows
/// is 18_446_744_065_119_617_025, which is 8_589_934_590 below u64::MAX.
///
/// Public because the two wrappers below are not the only per-pixel widths a
/// raster can have: a caller with another width passes its own and the budget a
/// site actually enforces for it. The proof says nothing about whether that
/// budget is the right one - it closes for any budget at or below `u64::MAX`,
/// because the third hypothesis is assumed and only `budget <= u64::MAX` is
/// proved - so a caller whose raster has no byte ceiling in the tree is
/// supplying a hypothesis nothing establishes.
pub fn prove_raster_bytes(per_pixel: u128, budget: u128) -> Result<(Vec<Prop>, Vec<Thm>, Term), Error> {
    let (w, h) = (Term::var("w"), Term::var("h"));
    let (kw, kh, kb) = (Term::var("kw"), Term::var("kh"), Term::var("kb"));
    let u32max = u32::MAX as u128; // 4_294_967_295
    let product = Term::mul(w.clone() * h.clone(), Term::lit(per_pixel));
    let pre = vec![
        Prop::Le(w.clone(), Term::lit(u32max), kw),
        Prop::Le(h.clone(), Term::lit(u32max), kh),
        Prop::Le(product.clone(), Term::lit(budget), kb),
    ];
    let (hw, hh) = (assume(nat_env(), pre[0].clone())?, assume(nat_env(), pre[1].clone())?);
    let cap = Term::lit(u32max);

    // node 1: w * h <= u32::MAX * u32::MAX <= u64::MAX, no budget needed
    let a1 = order::le_congr_left(&peano::mul_comm_at(&w, &h)?, &order::mul_le_left(&hw, &h)?)?; // w*h <= h*W
    let a2 = order::le_congr_left(&peano::mul_comm_at(&h, &cap)?, &order::mul_le_left(&hh, &cap)?)?; // h*W <= W*H
    let a3 = order::le_trans(&a1, &a2)?; // w*h <= W*H
    let a4 = order::le_congr_right(&a3, &eval_lit(nat_env(), Op::Mul, u32max, u32max)?)?; // right side is the numeral
    let n1 = order::le_trans(&a4, &order::lit_le(u32max * u32max, MAX)?)?;

    // node 2: (w*h)*per_pixel <= budget <= u64::MAX, by the budget the gate enforces
    let n2 = order::le_trans(&assume(nat_env(), pre[2].clone())?, &order::lit_le(budget, MAX)?)?;

    Ok((pre, vec![n1, n2], product))
}

/// `a <= b  |-  a * c <= b * c`, the right-hand form of `order::mul_le_left`.
///
/// `order` has the left form only, so this is derived from it: multiply on the
/// left, commute the two sides, and commute back. Every step is an existing
/// rule, and nothing is added to the trusted base - if this is worth keeping it
/// belongs in `order` beside `mul_le_left`, which is a library decision and not
/// this function's.
fn mul_le_right(t: &Thm, c: &Term) -> Result<Thm, Error> {
    let (a, b) = match crate::order::le_parts(t.concl()) {
        Some((a, b)) => (a.clone(), b.clone()),
        None => return Err(Error::Shape("mul_le_right: the premise is not an inequality")),
    };
    let left = order::mul_le_left(t, c)?; // c * a <= c * b
    let ac = peano::mul_comm_at(&a, c)?; // a * c = c * a
    let bc = peano::mul_comm_at(c, &b)?; // c * b = b * c
    let s1 = order::le_congr_left(&ac, &left)?; // a * c <= c * b
    order::le_congr_right(&s1, &bc) // a * c <= b * c
}

/// The bound a term inherits from the bounds its variables are given, with the
/// proof that the term is under it.
///
/// A variable takes the bound a precondition states for it, a literal bounds
/// itself, a sum adds the two bounds, a product multiplies them, and a successor
/// steps one. Every step is an existing rule: `order::le_refl` for a literal,
/// `order::add_le_right` with `peano::add_comm_at` for a sum,
/// `order::mul_le_left` with `peano::mul_comm_at` for a product, and for a
/// successor `kernel::succ_add_ax`, `kernel::succ_congr`, `kernel::le_intro` and
/// `kernel::succ_lit`. No lemma is added here and nothing is assumed that the
/// caller did not state.
///
/// The theorem returned concludes `term <= Lit(bound)` and rests on nothing but
/// the preconditions it was handed, which is exactly what a covering step has to
/// be: `certify_no_overflow` wants one such theorem per node of the term, and
/// `chain::check_text` wants a step stating `node <= u64::MAX` for each node,
/// resting only on the chain's inputs. `le_trans` with `order::lit_le(bound,
/// u64::MAX)` turns any of these into that step.
///
/// What it does not carry is the provenance a chain file needs: which rule and
/// which premises produced each step. A chain is text and its checker re-applies
/// the rules from the text, so a chain built from these theorems would also need
/// that record written down. The in-code checker needs nothing more.
pub fn synthesize_bound(e: &Term, pre: &[Prop]) -> Result<(u128, Thm), Error> {
    synthesize_nodes(e, pre, &mut Vec::new())
}

/// The bound of a term with one ceiling theorem per node collected into `out`,
/// in one pass over the tree.
///
/// `certify_no_overflow` wants a theorem concluding `node <= Lit(u64::MAX)` for
/// every node of the term, so the theorems collected here are that step and not
/// the node's own bound: the bound the node inherits, closed up to the ceiling
/// with `order::lit_le`. Handing the walk `node <= Lit(bound)` instead fails with
/// `CertError::WrongClaim`, which is the mistake this function exists to keep a
/// caller from making. A variable or a literal gets no step: the walk visits
/// them and asks for nothing.
pub fn synthesize_nodes(e: &Term, pre: &[Prop], out: &mut Vec<Thm>) -> Result<(u128, Thm), Error> {
    let (bound, t) = (match e {
        _ if apply_parts(e).is_some() => { let (..) = apply_parts(e).unwrap(); Err(Error::Shape(
            "synthesize_nodes: a term applied through a variable has no certificate",
        )) },
        Term::Var(_) => {
            for p in pre {
                if let Prop::Le(l, Term::Lit(n), _) = p {
                    if l == e {
                        return Ok((*n, assume(nat_env(), p.clone())?));
                    }
                }
            }
            Err(Error::Shape("synthesize_bound: no precondition bounds this variable"))
        }
        Term::Lit(n) => Ok((*n, order::le_refl(e)?)),
        _ if add_parts(e).is_some() => { let (a, c) = add_parts(e).unwrap(); 
            let (na, ta) = synthesize_nodes(a, pre, out)?;
            let (nc, tc) = synthesize_nodes(c, pre, out)?;
            let sum = na.checked_add(nc).ok_or(Error::Numeral("synthesize_bound: the bounds add past u128"))?;
            let t1 = order::add_le_right(&ta, c)?; // a + c <= na + c
            let t2 = order::add_le_right(&tc, &Term::lit(na))?; // c + na <= nc + na
            let t2 = order::le_congr_left(&peano::add_comm_at(&Term::lit(na), c)?, &t2)?; // na + c <= nc + na
            let t3 = order::le_trans(&t1, &t2)?; // a + c <= nc + na
            let t4 = order::le_congr_right(&t3, &eval_lit(nat_env(), Op::Add, nc, na)?)?; // a + c <= Lit(sum)
            Ok((sum, t4))
        }
        _ if mul_parts(e).is_some() => { let (a, c) = mul_parts(e).unwrap(); 
            let (na, ta) = synthesize_nodes(a, pre, out)?;
            let (nc, tc) = synthesize_nodes(c, pre, out)?;
            let product = na.checked_mul(nc).ok_or(Error::Numeral("synthesize_bound: the bounds multiply past u128"))?;
            let t1 = mul_le_right(&ta, c)?; // a * c <= na * c
            let t2 = order::mul_le_left(&tc, &Term::lit(na))?; // na * c <= na * nc
            let t3 = order::le_trans(&t1, &t2)?; // a * c <= na * nc
            let t4 = order::le_congr_right(&t3, &eval_lit(nat_env(), Op::Mul, na, nc)?)?; // a * c <= Lit(product)
            Ok((product, t4))
        }
        Term::Succ(a) => {
            let (na, ta) = synthesize_nodes(a, pre, out)?;
            let next = na.checked_add(1).ok_or(Error::Numeral("synthesize_bound: the successor of u128::MAX"))?;
            let k = match ta.concl() {
                Prop::Le(_, _, k) => k.clone(),
                _ => return Err(Error::Shape("synthesize_bound: a bound is not an inequality")),
            };
            let s1 = succ_add_ax(a, &k)?; // S(a) + k = S(a + k)
            let s2 = succ_congr(nat_env(), &le_elim(nat_env(), &ta)?)?; // S(a + k) = S(Lit(na))
            let s3 = trans(nat_env(), &s1, &s2)?; // S(a) + k = S(Lit(na))
            let s4 = le_intro(nat_env(), &Term::Succ(a.clone()), &Term::Succ(Box::new(Term::lit(na))), &k, &s3)?;
            let s5 = order::le_congr_right(&s4, &succ_lit(nat_env(), na)?)?; // S(a) <= Lit(na + 1)
            Ok((next, s5))
        }
        Term::App(_, _) => {
            Err(Error::Shape("synthesize_bound: a term that still names a definition"))
        }
    })?;
    // a node the walk visits gets the step it looks for: node <= Lit(u64::MAX)
    if !matches!(e, Term::Var(_) | Term::Lit(_)) {
        let up = order::lit_le(bound, MAX)?;
        out.push(order::le_trans(&t, &up)?);
    }
    Ok((bound, t))
}

/// The certificate `certify_no_overflow` makes, from bounds alone: every node of
/// the term bounded by its sides, then the walk over the result.
pub fn auto_certify(expr: &Term, pre: &[Prop]) -> Result<Certificate, String> {
    let mut proofs = Vec::new();
    synthesize_nodes(expr, pre, &mut proofs).map_err(|e| format!("no bound for the term: {e:?}"))?;
    certify_no_overflow(expr, pre, &proofs).map_err(|e| format!("the walk refused the bound steps: {e:?}"))
}

/// `sigha_base::pixels::rgba_bytes`: the RGBA8 byte count of a `w` x `h` raster.
pub fn prove_rgba_bytes() -> Result<(Vec<Prop>, Vec<Thm>, Term), Error> {
    prove_raster_bytes(4, (sigha_base::pixels::MAX_PIXELS * 4) as u128)
}

/// `sigha_base::pixels::render_rgb_bytes`: the RGB8 byte count of a `w` x `h` page
/// render.
pub fn prove_render_rgb_bytes() -> Result<(Vec<Prop>, Vec<Thm>, Term), Error> {
    prove_raster_bytes(3, sigha_base::pixels::MAX_RENDER_BYTES as u128)
}

/// The largest side a gif can carry, as `gif_write::MAX_SIDE` states it: the
/// logical screen width and height and an image descriptor's frame size are
/// 16-bit fields, so the writer refuses a picture with a larger side before it
/// writes either number.
pub const GIF_MAX_SIDE: u64 = 65_535;

/// The value a field of `bits` bits carries for `w`: the low `bits` bits, which
/// is what a narrowing cast to that width keeps.
///
/// This is the function the proofs below are about, and it is the cast the
/// writers perform, not a copy of its shape: `w as u16` is `w % 2^16`, and for
/// a value wider than the field the file then states a number the code did not
/// mean, with nothing failing.
pub fn field_value(w: u64, bits: u32) -> u64 {
    w % (1u64 << bits)
}

/// The value a 16-bit gif field carries for a side of `w` pixels.
pub fn gif_side_field(w: u64) -> u64 { field_value(w, 16) }

/// The value a 16-bit mp4 field carries for a side of `w` pixels.
pub fn mp4_side_field(w: u64) -> u64 { field_value(w, 16) }

/// Proof that a value the code admits (`w <= 2^bits - 1`) is carried by a field
/// of `bits` bits whole: dividing `w` by `2^bits` has quotient zero and
/// remainder `w`.
///
/// The bound is the whole content of the claim, and it is the field's own
/// width, which is what `bridge::U16_MAX` and its siblings say about the type.
/// The proof is the same at every width: nothing about it mentions 16.
pub fn prove_field_is_exact(bits: u32) -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(bits, (1u128 << bits) - 1)
}

/// The same proof with the bound written out, so a test can hand it a bound one
/// larger and watch the kernel refuse: at `2^bits` the remainder no longer fits
/// under the divisor, and the value is lost.
pub fn prove_field_is_exact_at(bits: u32, max: u128) -> Result<(Prop, Thm), Error> {
    let hyp = Prop::Le(Term::var("w"), Term::lit(max), Term::var("k"));
    let h = assume(nat_env(), hyp.clone())?;
    Ok((hyp, prove_field_is_exact_from(bits, max, &h)?))
}

/// The same argument, from a bound that is already a theorem rather than an
/// assumption. A length whose stated bound sits below the field's maximum needs
/// this: the bound it arrives with is `w <= stated`, and the field's own maximum
/// is reached by `order::le_trans`.
pub fn prove_field_is_exact_from(bits: u32, max: u128, h: &Thm) -> Result<Thm, Error> {
    let (w, k) = match h.concl() {
        Prop::Le(w, _, k) => (w.clone(), k.clone()),
        _ => return Err(Error::Shape("prove_field_is_exact_from needs a bound on w")),
    };
    let divisor = Term::lit(1u128 << bits);
    // w = 0 * 2^bits + w: the quotient is zero because the remainder is all of w.
    let zero_times = zero_mul_ax(&divisor)?; // 0 * 2^bits = 0
    let to_w = trans(nat_env(), &add_congr(nat_env(), &zero_times, &refl(nat_env(), &w)?)?, &zero_add_ax(&w)?)?; // 0*2^bits + w = w
    let eq = sym(nat_env(), &to_w)?; // w = 0*2^bits + w
    // S(w) + k = 2^bits: the remainder leaves no room for another divisor.
    let up = trans(nat_env(), &succ_add_ax(&w, &k)?, &succ_congr(nat_env(), &le_elim(nat_env(), h)?)?)?; // S(w) + k = S(max)
    let lt = trans(nat_env(), &up, &succ_lit(nat_env(), max)?)?; // S(w) + k = max + 1
    crate::divmod::divmod_intro(&w, &divisor, &Term::lit(0), &w, &k, &eq, &lt)
}

/// The length rule at a field: a length with a stated bound below the field's
/// maximum is written whole. `sigha-net`'s `tls.rs` states both bounds in its own
/// guards, one per shape: `out.len() > u16::MAX as usize` for the HKDF label's
/// length, and `payload.len() > MAX_PLAIN` for a record's, where `MAX_PLAIN` is
/// 16_384 and the field is a u16. A stated bound past the field is refused, not
/// assumed, so the rule cannot be pointed at a site whose bound does not fit.
pub fn prove_len_is_exact(bits: u32, stated: u128) -> Result<(Prop, Thm), Error> {
    let max = (1u128 << bits) - 1;
    if stated > max {
        return Err(Error::Numeral("prove_len_is_exact: the stated bound is past the field"));
    }
    let hyp = Prop::Le(Term::var("w"), Term::lit(stated), Term::var("k"));
    let h = assume(nat_env(), hyp.clone())?;
    let to_max = if stated == max { h } else { order::le_trans(&h, &order::lit_le(stated, max)?)? };
    Ok((hyp, prove_field_is_exact_from(bits, max, &to_max)?))
}

/// A value the code refused as above `stated` is carried whole by a field of
/// `bits` bits.
///
/// This is the guard shape, not the clamp shape. `if w > stated { return }`
/// leaves the rest of the function with `not (S(stated) <= w)`, and what the
/// cast at the end of it needs is `w <= 2^bits - 1`. The composition is
/// `total::le_of_not_succ_le` for the first step and `prove_field_is_exact_from`
/// for the second, so a site whose bound is a guard reaches the same lemma a
/// site whose bound is a `min` reaches.
///
/// The conclusion carries the witness rather than hiding it, because that is
/// what `prove_field_is_exact_from` consumes: `exists k. DivMod(w, 2^bits, 0, w, k)`.
///
/// A `stated` past the field's own maximum is refused, and that refusal is not
/// a formality: it is what keeps the lemma from meaning "any bound will do". A
/// site whose guard admits values the field cannot carry is a site this lemma
/// says nothing about, and answering it with a proof anyway would be the same
/// mistake as widening the trusted base - a true-looking artifact about the
/// wrong claim.
pub fn prove_field_is_exact_under_guard(bits: u32, stated: u128) -> Result<(Prop, Thm), Error> {
    let max = (1u128 << bits) - 1;
    if stated > max {
        return Err(Error::Numeral(
            "prove_field_is_exact_under_guard: the stated bound is past the field",
        ));
    }
    let w = Term::var("w");
    let stated_expr = Term::lit(stated);
    let divisor = Term::lit(1u128 << bits);

    let hyp = Prop::Imp(
        Box::new(Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(
                Term::Succ(Box::new(stated_expr.clone())) + Term::var("k"),
                w.clone(),
            )),
        )),
        Box::new(Prop::False),
    );
    let h = assume(nat_env(), hyp.clone())?;

    // not (S(stated) <= w)  =>  exists j. w + j = stated
    let at_most = imp_elim(nat_env(), &crate::total::le_of_not_succ_le(&w, &stated_expr)?, &h)?;

    let j = Term::var("__j");
    let eq = Prop::Eq(w.clone() + j.clone(), stated_expr.clone());
    let heq = assume(nat_env(), eq.clone())?;

    let le_stated = le_intro(nat_env(), &w, &stated_expr, &j, &heq)?; // w <= stated
    let (to_max, witness) = if stated == max {
        (le_stated, j.clone())
    } else {
        let step = order::lit_le(stated, max)?;
        (order::le_trans(&le_stated, &step)?, j.clone() + Term::lit(max - stated))
    };

    let dm = prove_field_is_exact_from(bits, max, &to_max)?; // DivMod(w, 2^bits, 0, w, witness)
    let carried = exists_intro(nat_env(), &goal_inner(&w, &divisor), "k", &witness, &dm)?;
    let opened = exists_elim(nat_env(), &at_most, "__j", &carried)?;

    let thm = imp_intro(nat_env(), &hyp, &opened)?;
    Ok((hyp, thm))
}

/// The inside of the conclusion above, so `exists_intro` and the goal agree.
fn goal_inner(w: &Term, divisor: &Term) -> Prop {
    crate::divmod::divmod(&w.clone(), &divisor.clone(), &Term::lit(0), &w.clone(), &Term::var("k"))
}

/// Proof that a side the gif writer accepts (`w <= GIF_MAX_SIDE`) is carried by
/// its 16-bit field whole.
///
/// `gif_write::MAX_SIDE` is why the guard refuses a wider picture; this is the
/// step that turns "the guard exists" into "the write states the side it was
/// given".
pub fn prove_gif_side_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(16, GIF_MAX_SIDE as u128)
}

/// The gif proof at a bound written out, for the test that hands it one too
/// large.
pub fn prove_gif_side_is_exact_at(max: u128) -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(16, max)
}

/// The largest member a zip writer admits, as `zip_write::MAX_BYTES` states it:
/// the central directory's length and offset fields are 32 bits, so the writer
/// refuses a member past it before it writes the header.
pub const ZIP_MAX_BYTES: u64 = u32::MAX as u64;

/// Proof that a zip length the writer accepts (`n <= ZIP_MAX_BYTES`) is carried
/// by the 32-bit field whole. Three of the writer's casts are this one claim:
/// a member's length, a member's offset, and the directory's own two numbers.
pub fn prove_zip_length_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(32, ZIP_MAX_BYTES as u128)
}

/// The most members one archive may hold, as `zip_write::MAX_ENTRIES` states it:
/// the end record's count field is a `u16` and the writer stops at 20 000, which
/// is below the field's own maximum, so the count it writes is the count it has.
pub const ZIP_MAX_ENTRIES: u64 = 20_000;

/// Proof that an entry count the zip writer accepts (`n <= ZIP_MAX_ENTRIES`) is
/// carried by the `u16` count field whole.
pub fn prove_zip_entry_count_is_exact() -> Result<(Prop, Thm), Error> {
    // The stated bound is below the field's own maximum, so the lemma is the
    // length rule and not the field rule: `w <= 20_000` reaches `w <= 65_535` by
    // transitivity, and `prove_field_is_exact_at` would ask for the bound to be
    // the field's maximum itself.
    prove_len_is_exact(16, ZIP_MAX_ENTRIES as u128)
}

/// The largest document the binary XML writer accepts, as `axml::MAX_DOCUMENT`
/// states it: the header's size field is a `u32`, and the writer refuses past it
/// rather than writing the low bits.
pub const AXML_MAX_DOCUMENT: u64 = u32::MAX as u64;

/// Proof that a document size the writer accepts (`n <= AXML_MAX_DOCUMENT`) is
/// carried by the `u32` size field whole. No test reaches the guard, because a
/// document past four gigabytes is not a test anybody can afford; the theorem is
/// about the number the guard states, and the guard itself is a review item.
pub fn prove_binary_xml_document_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(32, AXML_MAX_DOCUMENT as u128)
}

/// The longest string the binary XML length prefix holds, as
/// `axml::MAX_STRING` states it: the prefix is two bytes with the top bit of the
/// first taken by the flag that says "two bytes", so fifteen bits.
pub const AXML_MAX_STRING: u64 = 0x7fff;

/// Proof that a string length the binary XML writer accepts
/// (`n <= AXML_MAX_STRING`) is carried by its prefix whole. Past this the writer
/// used to keep the low fifteen bits and state a length the string did not have.
pub fn prove_binary_xml_length_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(15, AXML_MAX_STRING as u128)
}

/// The most attributes one binary XML element states, as
/// `axml::MAX_ATTRIBUTES`: the count field is a `u16`.
pub const AXML_MAX_ATTRIBUTES: u64 = 65_535;

/// Proof that an attribute count the writer accepts (`n <= AXML_MAX_ATTRIBUTES`)
/// is carried by the `u16` count field whole.
pub fn prove_binary_xml_attribute_count_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(16, AXML_MAX_ATTRIBUTES as u128)
}

/// The largest encryption revision the PDF reader takes, as
/// `pdf::MAX_REVISION`: `/R` is narrowed to a byte for the key derivation, and a
/// revision past 255 would be stored as its low eight bits, which is another
/// revision's key.
pub const PDF_MAX_REVISION: u64 = 255;

/// Proof that a revision the reader accepts (`n <= PDF_MAX_REVISION`) is carried
/// by the byte whole.
pub fn prove_pdf_revision_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(8, PDF_MAX_REVISION as u128)
}

/// The last index of the RTF codepage tables, which `rtf` fills to 255 before
/// narrowing the index to a byte.
pub const RTF_CODEPAGE_LAST: u64 = 255;

/// Proof that a codepage index below 256 is carried by the byte the table is
/// indexed with whole. This is the lemma the cast list said did not exist.
pub fn prove_codepage_index_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(8, RTF_CODEPAGE_LAST as u128)
}

/// Proof that a value a writer admits up to `u32::MAX` is carried by its 32-bit
/// field whole. Two shapes of guard state this bound in `mp4_write`: five
/// durations clamp (`total.min(u32::MAX as u64) as u32`), and the movie header
/// widens instead (`if duration > u32::MAX as u64` takes the 64-bit version, and
/// the narrow path writes `duration as u32`). Either way the precondition the
/// lemma asks for is the one the guard supplies. Nothing here mentions 32 except
/// this line: the lemma is the same one the 16-bit fields use.
pub fn prove_u32_field_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(32, crate::bridge::U32_MAX as u128)
}

/// Proof that a value a writer admits up to `u16::MAX` is carried by its 16-bit
/// field whole. Two writers state that bound in their own guard and this is the
/// claim their cast relies on: `mp4_write`'s `spec.width > u16::MAX as u32`, and
/// `mpegts_mux`'s `total > u16::MAX as usize`.
pub fn prove_u16_field_is_exact() -> Result<(Prop, Thm), Error> {
    prove_field_is_exact_at(16, crate::bridge::U16_MAX as u128)
}

/// The length rule: an index is in range when it is below a count, and the count
/// is at most the collection's length. `cavlc_enc::write_residual` is the site
/// that needs it: `levels` is `&[i32; 16]`, the loop is
/// `levels.iter().take(max)`, and `max` is `max_num_coeff(kind)`, which is 16,
/// 15 or 4 by block kind. An index below the count is therefore below 16, which
/// is what the array's own type guarantees.
///
/// No new axiom: `lit_le` and `le_trans` are derived from the fifteen, and the
/// two steps here are `succ_add_ax`, `succ_congr` and `succ_lit`. A count past
/// the length is refused rather than assumed, because `lit_le` will not state a
/// numeral bound that is false.
pub fn prove_index_in_range(len: u128, count: u128) -> Result<(Prop, Thm), Error> {
    if count == 0 {
        return Err(Error::Numeral("prove_index_in_range: a count of zero has no index below it"));
    }
    let (i, k) = (Term::var("i"), Term::var("k"));
    let hyp = Prop::Le(i.clone(), Term::lit(count - 1), k.clone());
    let h = assume(nat_env(), hyp.clone())?;
    // i + k = count - 1  |-  S(i) + k = count
    let up = trans(nat_env(), &succ_add_ax(&i, &k)?, &succ_congr(nat_env(), &le_elim(nat_env(), &h)?)?)?;
    let to_count = trans(nat_env(), &up, &succ_lit(nat_env(), count - 1)?)?;
    let below = le_intro(nat_env(), &Term::Succ(Box::new(i.clone())), &Term::lit(count), &k, &to_count)?;
    // count <= len, from the two numerals the site itself names
    let count_le_len = order::lit_le(count, len)?;
    // S(i) <= count and count <= len, so S(i) <= len: the index is under the length
    let t = order::le_trans(&below, &count_le_len)?;
    Ok((hyp, t))
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the constants the program uses";

/// The theorems this module proves, in the order they are built.
///
/// the constants the program uses, each proved exact against its field. This list did not exist until 15 December 2026: the
/// module proved its theorems and no index saw them, so every count the tree
/// quoted was short of it.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("prove_gif_side_is_exact", prove_gif_side_is_exact()?.1),
        ("prove_zip_length_is_exact", prove_zip_length_is_exact()?.1),
        ("prove_zip_entry_count_is_exact", prove_zip_entry_count_is_exact()?.1),
        ("prove_binary_xml_document_is_exact", prove_binary_xml_document_is_exact()?.1),
        ("prove_binary_xml_length_is_exact", prove_binary_xml_length_is_exact()?.1),
        ("prove_binary_xml_attribute_count_is_exact", prove_binary_xml_attribute_count_is_exact()?.1),
        ("prove_pdf_revision_is_exact", prove_pdf_revision_is_exact()?.1),
        ("prove_codepage_index_is_exact", prove_codepage_index_is_exact()?.1),
        ("prove_u32_field_is_exact", prove_u32_field_is_exact()?.1),
        ("prove_u16_field_is_exact", prove_u16_field_is_exact()?.1),
    ])
}
