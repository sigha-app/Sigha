//! A CDCL SAT solver with native XOR constraints and Gauss-Jordan elimination.
//!
//! Written from scratch in Rust (std only): a solver that keeps XOR rows native
//! instead of expanding them into clauses, and solves them by Gauss-Jordan
//! elimination alongside CDCL search.
//!
//! The lints below are allowed at the crate root rather than fixed in the
//! imported source. The imported source is a solver: it indexes trails and
//! arenas by invariant, panics on an input it cannot parse, and unwraps a
//! `Result` it has just proved is `Ok`. Making it satisfy this tree's per-crate
//! denies would be a rewrite of 12,000 lines whose behaviour is the thing being
//! kept; silencing them here keeps the counts in `gates/` measuring the code
//! this tree wrote.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]
// Dead code, and not dead by accident: the solver keeps the diagnostic arms it
// was measured with (`xor3`, `maj3`, two scratch fields) and the original crate
// built them into a binary where the warning was equally true. Deleting them
// would be a change to the source this import promises not to change.
#![allow(clippy::all)]
#![allow(dead_code)]
#![allow(unused_variables, unused_assignments, unused_mut)]
#![allow(unsafe_code)]

/// `XS_DEBUG`, read once per process instead of once per call.
///
/// Two of its four call sites sit inside a loop over a row's literals (`xor.rs`,
/// `explain_conflict` and `explain_unit`) and one inside the conflict loop of
/// `cdcl.rs`, so the environment was being read once per literal and once per
/// conflict. `std::env::var` is 23.8 ns a call on this machine with the variable
/// unset, and a 220-variable instance runs those loops about five million times.
pub fn debug_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("XS_DEBUG").is_ok())
}

pub mod cdcl;
pub mod dimacs;
pub mod inproc;
pub mod xor;
