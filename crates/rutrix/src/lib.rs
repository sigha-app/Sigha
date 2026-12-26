//! The crate root: the modules the engine is made of.
//!
//! Nothing here is a document, a page or a table of cells. This crate is one model and the
//! arithmetic under it: `eis` is the ring and `algebra` the ring with an increment beside the
//! value, `gates` the same arithmetic as a circuit, `pattern` the state and the table,
//! `reference` the ladder every comparison is against, `inverse` the table asked the other
//! way, and `model_reference` the line that says which model a number is a number about.
//!
//! A context is carried by `transformer`, a byte-level decoder with a key-value cache. `cell`,
//! `cell_contract` and `cell_row` are the cell as a unit of computation, and `ratio` is the
//! policy ratio kept as a pair because the engine has no division.
//!
//! `tokenizer256` and `letters` are the bytes and the letters. `train` is the corpus the
//! measurements run on and nothing else.

/// One step of learning, so the trainer and the binary that talks take the same one.
/// The arithmetic as a circuit of gates, sixty-four lanes to a wire.
/// The cell store: `memory.bin`, mapped, a cell at a time.
#[allow(hidden_glob_reexports)]
pub mod store;
/// Four floors of seven hexagonal cells: the shape the user asked for, beside the model and not in it.
#[allow(hidden_glob_reexports)]
pub mod hex;

/// The corpus the measurements run on, and nothing else.
pub mod train;

// the paths the arms already use, kept as names on one model file
#[allow(hidden_glob_reexports)]
pub mod reference {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod letters {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod inverse {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod algebra {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod eis {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod cell_row {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod cell {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod cell_contract {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod gates {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod ratio {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod pattern {
    pub use crate::hex::*;
    #[allow(hidden_glob_reexports)]
    pub use crate::hex::{
        PatternLevel as Level, PatternReport as Report, PatternTable as Table,
        PATTERN_BUCKETS as BUCKETS, PATTERN_LANES as LANES, pattern_measure as measure,
    };
}
