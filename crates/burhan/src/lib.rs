//! burhan: the library, the kernel, and the calculator.
//!
//! Everything that was not one of the three is gone: the matrix's cell tables, the
//! domain modules that held statements for it, the catalogue that indexed them, and
//! the measurement layer. What is left is the rules and the terms they act on
//! (`kernel`, `artifact`, `data`), the script language and the library that states
//! its rows (`source`, `script`, `elaborate`, `library`, `defs`, `cells`), and the
//! machine that runs steps and searches for them (`tactics`, `attempt`, `calc`,
//! `chain`, `induction`, `simplify`, `environment`).

pub mod artifact;
pub mod attempt;
pub mod bridge;
pub mod calc;
pub mod cells;
pub mod chain;
pub mod data;
pub mod defs;
pub mod elaborate;
pub mod eis;
pub mod environment;
pub mod induction;
pub mod kernel;
pub mod measure;
pub mod library;
mod recorder;
pub mod script;
pub mod show;
pub mod simplify;
pub mod source;
pub mod tactics;
pub mod term_ops;
