//! The cell row, which now lives in `sigha-base` so that every table can see it.
//!
//! The row and the plan are one definition, in `sigha_base::cell`; this module is the name
//! `rutrix` knew them by, so that no caller of `rutrix::cell_row` has to change.

pub use sigha_base::cell::*;
