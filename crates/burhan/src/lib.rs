//! burhan: the library, the kernel, and the calculator.
//!
//! Everything that was not one of the three is gone: the matrix's cell tables, the
//! domain modules that held statements for it, the catalogue that indexed them, and
//! the measurement layer. What is left is the rules and the terms they act on
//! (`kernel`, `artifact`, `data`), the script language and the library that states
//! its rows (`source`, `script`, `elaborate`, `library`, `defs`, `claims`), and the
//! machine that runs steps and searches for them (`tactics`, `attempt`, `calc`,
//! `chain`, `induction`, `simplify`, `environment`).

pub mod artifact;
pub mod attempt;
pub mod calc;
pub mod canon;
pub mod claims;
pub mod chain;
pub mod confluence;
pub mod dag;
pub mod data;
pub mod decide;
pub mod defs;
pub mod eisenstein;
pub mod elaborate;
pub mod environment;
pub mod induction;
pub mod inventory;
pub mod kernel;
pub mod mitm;
pub mod lang;
pub mod shapes;
pub mod measure;
pub mod library;
mod recorder;

/// The derivation reader: the steps a tactic-built theorem carries, with the census of
/// the rules that made them. The recorder itself stays private - what a caller needs is
/// the reading, and a caller that could reach the step table could write to it.
pub use crate::recorder::{extract, Extracted, RecordedStep};
/// The derivation a theorem carries, as artifact text: one line per kernel step, with
/// the rule, the arguments, the premises and the conclusion. Read-only by construction -
/// a caller gets the text and not the step table - and it is the only way to see what a
/// proof did at the rule level, which is what a script has to be rebuilt from.
pub fn derivation(theorem: &kernel::Thm) -> Result<String, String> {
    recorder::emit(theorem).map_err(|error| format!("{error:?}"))
}

pub mod script;
pub mod show;
#[cfg(test)]
mod polyspec;
pub mod sos;
pub mod simplify;
pub mod source;
pub mod sym;
pub mod ops;
pub mod spot;
pub mod tactic_doc;
pub mod tactics;
pub mod term_ops;
pub mod witness;
