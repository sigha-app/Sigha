//! The crate root: the modules the engine is made of.
//!
//! Nothing here is a document, a page or a table of cells. This crate is one model and
//! the arithmetic under it: `eis` is the ring, `matmul` the product, `attention`,
//! `block`, `norm`, `ops` and `sample` the stages, `model` the pass, `train` the step,
//! `tokenizer256` the bytes, and `forward`/`embed` the pass this tree is leaving behind.

pub mod attention;
pub mod block;
pub mod eis;
pub mod embed;
pub mod forward;
#[cfg(test)]
pub mod invariants;
pub mod matmul;
pub mod model;
pub mod norm;
/// The three operations that are arithmetic on a whole number.
pub mod ops;
pub mod sample;

/// The training step: the weights move, and the loss says which way.
pub mod train;
pub mod tokenizer256;
