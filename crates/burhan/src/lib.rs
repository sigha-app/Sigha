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
//! theorem that still names one. `peano::TRUSTED` does not grow. A `def` in a
//! source file is the same notation written in the language: `elaborate` lowers
//! it to a table row and `prove::check_module` unfolds it before the prover runs.

pub mod affine;
pub mod artifact;
pub mod attempt;
pub mod bounds;
pub mod c3;
pub mod calc;
pub mod bits;
pub mod bridge;
pub mod catalogue;
pub mod compose;
pub mod compose_cli;
pub mod cells;
pub mod chain;
pub mod close;
pub mod close_dag;
pub mod contracts;
pub mod counterexample;
pub mod data;
pub mod defs;
pub mod divmod;
pub mod dual;
pub mod elaborate;
pub mod eisenstein;
pub mod eisenstein_nt;
pub mod kernel;
pub mod numeral;
pub mod term_ops;
pub mod kraft;
pub mod lattice;
pub mod library;
pub mod machine;
pub mod metric;
pub mod neg;
pub mod order;
pub mod parity;
pub mod peano;
pub mod perm;
pub mod pi;
pub mod pow;
pub mod prove;
pub mod pua_policy;
pub mod script;
mod recorder;
pub mod sum;
pub mod subtract;
pub mod tiff;
pub mod total;
pub mod trig;
pub mod triangle;
pub mod tropical;
pub mod tactics;
pub mod z;
pub mod zorder;
pub mod source;
pub mod environment;
pub mod fraction;
pub mod gauss;
pub mod grassmann;
pub mod t2;
pub mod tensor;
pub mod measure;

pub use kernel::{Error, Term, Prop, Thm};

