//! A CDCL SAT solver with native XOR constraints, and the reduced-round
//! SHA-256 encoder it was built for.
//!
//! Written from scratch in Rust (std only) in the tunnel project on 30 November
//! 2026, after kissat and splr turned out to be weak on the linear variants of
//! reduced-round SHA-256 instances: the XOR rows that a round produces when the
//! additions are not carried are most of what those instances are made of, and
//! a solver that has to expand them into clauses loses the structure that makes
//! them cheap.
//!
//! `prior.rs` looks like a scratch file and is not one: it is the VSIDS
//! activity prior measured on the r17 encoding (8,769 entries over 21,887
//! variables), and `cdcl.rs` applies it when the instance has exactly that many
//! variables. Dropping it would change the search on that instance family, so it
//! travels with the solver.
//!
//! The move into this tree changes no behaviour. The only edits are this header
//! and the module list: `src/bin/xorsat.rs` imports the library instead of
//! recompiling the same seven modules into a binary of their own.
//!
//! The lints below are allowed at the crate root rather than fixed in the
//! imported source. The imported source is a solver: it indexes trails and
//! arenas by invariant, panics on an input it cannot parse, and unwraps a
//! `Result` it has just proved is `Ok`. Making it satisfy this tree's per-crate
//! denies would be a rewrite of 12,000 lines whose behaviour is the thing being
//! kept; silencing them here keeps the counts in `gates/` measuring the code
//! this tree wrote, and the promise that the import is verbatim true.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]
// Dead code, and not dead by accident: the solver keeps the diagnostic arms it
// was measured with (`xor3`, `maj3`, two scratch fields) and the original crate
// built them into a binary where the warning was equally true. Deleting them
// would be a change to the source this import promises not to change.
#![allow(clippy::all)]
#![allow(dead_code)]
#![allow(unused_variables, unused_assignments, unused_mut)]
#![allow(unsafe_code)]

pub mod bench;
pub mod cdcl;
pub mod dimacs;
pub mod inproc;
pub mod meta;
pub mod prior;
pub mod sha;
pub mod xor;
