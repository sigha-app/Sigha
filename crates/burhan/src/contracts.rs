//! The contracts the guards in the readers rest on.
//!
//! A guard in the codecs crate says "this value is at most 31" before a field
//! takes it. The arithmetic behind that sentence is a claim about naturals, and
//! this module is where it is proved: a value at most `bound` fits a field of
//! `bits`, which is `bounds::cast_fits` and nothing else.
//!
//! Each entry names the site it belongs to - `file::function`, the same key the
//! contracts table in `gates/contracts.tsv` uses - and the two numbers the guard
//! carries. `gates/contracts.tsv` checks that the guard in the source still says
//! those two numbers, and this module is what says they are enough: a contract
//! with no proof does not appear here, and a proof here with no row in the table
//! fails the gate.
//!
//! No rule is added. Every contract is `le_trans` and `lit_le` under
//! `bounds::cast_fits`, which is the shape `tests/bounds.rs` already holds.

use crate::bounds;
use crate::kernel::{Error, Prop, Thm};

/// One contract: where it is, the two numbers its guard carries, and the proof
/// that a value the guard admits fits the field it is going into.
pub struct Contract {
    /// `file::function`, the key `gates/contracts.tsv` uses.
    pub site: &'static str,
    /// The width of the field the value is cast into.
    pub bits: u32,
    /// The bound the guard admits, read off the guard itself.
    pub bound: u128,
    /// What the guard says about the value, as a `Prop` the kernel has.
    pub pre: Prop,
    /// `pre |- the value fits the field`.
    pub proof: Thm,
}




