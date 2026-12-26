//! The crate root: one model, and the corpus its measurements run on.
//!
//! `hex` is the whole engine in one file - the stack of floors and cells, the ring the arithmetic
//! is written on, the cells as a unit of computation, the readout, the reference ladder every
//! number is against, and the store that keeps a cell in `memory.bin`.
//!
//! `train` is the corpus and nothing else. The names the arms were written against - `letters`,
//! `eis`, `pattern` and the rest - are kept below as thin paths into `hex`, so no arm had to change
//! when the modules became one file.

pub mod hex;

/// The improvement loop: a change is proved, refuted, or unknown, and a refused one is a
/// verdict of its own. The ledger, the replay and the report are its own; nothing here asks a
/// prover.
pub mod learn;

/// The corpus the measurements run on, and nothing else.
pub mod train;

// the paths the arms already use, kept as names on one model file
#[allow(hidden_glob_reexports)]
pub mod store {
    pub use crate::hex::*;
}
#[allow(hidden_glob_reexports)]
pub mod reference {
    pub use crate::hex::*;
    // the byte fold the arms import from this path: it was `reference::fold` before the modules
    // became one file, and `hex` carries it as `fold_bytes` because the coordinate fold took the
    // shorter name.
    pub use crate::hex::fold_bytes as fold;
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
