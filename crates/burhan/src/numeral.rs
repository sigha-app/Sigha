//! The two numeral computations a proof spends a step on.
//!
//! They were rules in the old kernel, one of the fifty, because numerals were a
//! constructor and a rule had to say what `+` did to them. The kernel has
//! seventeen rules and no arithmetic in them: `add` and `mul` are definitions
//! the environment holds, so computing a numeral is `convert` against the
//! environment that defines them. That is what this module is, and it adds
//! nothing to the kernel to say it.
//!
//! `Op` is a tag: it names which of the two term formers a computation is about.
//! It declares nothing.

use crate::kernel::{self, Env, Error, Term, Thm};

/// Which of the two arithmetic names a numeral computation is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Mul,
}

/// The numeral an addition or a multiplication of two numerals comes to.
///
/// The environment is `Env::nat()`: a numeral computation is about the Peano
/// operations, and no other environment's `add` computes a literal.
pub fn eval_lit(op: Op, a: u128, b: u128) -> Result<Thm, Error> {
    let env = Env::nat();
    let (lhs, value) = match op {
        Op::Add => (Term::add(Term::lit(a), Term::lit(b)), a.checked_add(b)),
        Op::Mul => (Term::mul(Term::lit(a), Term::lit(b)), a.checked_mul(b)),
    };
    let value = value.ok_or_else(|| {
        Error::Refused(format!(
            "eval_lit: {a} and {b} come to a numeral past u128, and the kernel does not wrap"
        ))
    })?;
    kernel::convert(&env, &lhs, &Term::lit(value))
}

/// The numeral after a numeral: the normal form of a successor of a literal is
/// the literal, so this is `convert` for the same reason `eval_lit` is.
pub fn succ_lit(n: u128) -> Result<Thm, Error> {
    let env = Env::nat();
    let value = n.checked_add(1).ok_or_else(|| {
        Error::Refused(format!("succ_lit: {n} + 1 is past u128, and the kernel does not wrap"))
    })?;
    kernel::convert(&env, &Term::succ(Term::lit(n)), &Term::lit(value))
}
