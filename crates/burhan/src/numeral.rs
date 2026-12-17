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


