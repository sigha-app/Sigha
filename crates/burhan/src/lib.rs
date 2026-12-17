//! burhan: a proof checker for natural-number arithmetic.
//!
//! Trust base: the `kernel` module only. `Thm` has private fields, so a theorem
//! can only come from a kernel rule, and every rule checks its own premises.
//! Semantics: unbounded naturals (u128 with checked arithmetic; a kernel step
//! that would overflow u128 is refused, never wrapped).
//! Not trusted: everything else, including the proof search, which is the caller,
//! and the chain reader, which only recomputes steps the kernel can check.
//!
//! Definitions (`defs`) are notation, not truth: a table of `name | parameters |
//! body` is checked for arity, free variables, self-reference and cycles, every
//! application is unfolded before a rule sees the term, and `mk` refuses a
//! theorem that still names one. the kernel's rule list does not grow. A `def` in a
//! source file is the same notation written in the language: `elaborate` lowers
//! it to a table row and `prove::check_module` unfolds it before the prover runs.

pub mod affine;
pub mod artifact;
pub mod attempt;
pub mod bounds;
pub mod calc;
pub mod bits;
pub mod bridge;
pub mod catalogue;
pub mod induction;
pub mod compose;
pub mod compose_cli;
pub mod cells;
pub mod chain;
pub mod contracts;
pub mod data;
pub mod defs;
pub mod divmod;
pub mod dual;
pub mod elaborate;
pub mod eisenstein;
pub mod kernel;
pub mod numeral;
pub mod term_ops;
pub mod lattice;
pub mod library;
pub mod metric;
pub mod order;
pub mod show;
pub mod perm;
pub mod pow;
pub mod preimage;
pub mod script;
pub mod simplify;
mod recorder;
pub mod sum;
pub mod termination;
pub mod tiff;
pub mod trig;
pub mod tactics;
pub mod z;
pub mod zorder;
pub mod source;
pub mod environment;
pub mod gauss;
pub mod t2;
pub mod measure;

pub use kernel::{Error, Term, Prop, Thm};

