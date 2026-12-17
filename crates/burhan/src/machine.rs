//! Binding a theorem about unbounded naturals to what a u64 machine does.
//!
//! One source, two readings: a function written once over `Arith` is run at u64
//! (the real code) and at `Term` (the term the kernel reasons about).
use crate::kernel::*;
use crate::numeral::{Op};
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






/// The inside of the conclusion above, so `exists_intro` and the goal agree.
fn goal_inner(w: &Term, divisor: &Term) -> Prop {
    crate::divmod::divmod(&w.clone(), &divisor.clone(), &Term::lit(0), &w.clone(), &Term::var("k"))
}



/// The largest member a zip writer admits, as `zip_write::MAX_BYTES` states it:
/// the central directory's length and offset fields are 32 bits, so the writer
/// refuses a member past it before it writes the header.
pub const ZIP_MAX_BYTES: u64 = u32::MAX as u64;


/// The most members one archive may hold, as `zip_write::MAX_ENTRIES` states it:
/// the end record's count field is a `u16` and the writer stops at 20 000, which
/// is below the field's own maximum, so the count it writes is the count it has.
pub const ZIP_MAX_ENTRIES: u64 = 20_000;


/// The largest document the binary XML writer accepts, as `axml::MAX_DOCUMENT`
/// states it: the header's size field is a `u32`, and the writer refuses past it
/// rather than writing the low bits.
pub const AXML_MAX_DOCUMENT: u64 = u32::MAX as u64;


/// The longest string the binary XML length prefix holds, as
/// `axml::MAX_STRING` states it: the prefix is two bytes with the top bit of the
/// first taken by the flag that says "two bytes", so fifteen bits.
pub const AXML_MAX_STRING: u64 = 0x7fff;


/// The most attributes one binary XML element states, as
/// `axml::MAX_ATTRIBUTES`: the count field is a `u16`.
pub const AXML_MAX_ATTRIBUTES: u64 = 65_535;


/// The largest encryption revision the PDF reader takes, as
/// `pdf::MAX_REVISION`: `/R` is narrowed to a byte for the key derivation, and a
/// revision past 255 would be stored as its low eight bits, which is another
/// revision's key.
pub const PDF_MAX_REVISION: u64 = 255;


/// The last index of the RTF codepage tables, which `rtf` fills to 255 before
/// narrowing the index to a byte.
pub const RTF_CODEPAGE_LAST: u64 = 255;





/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the constants the program uses";


