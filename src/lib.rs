//! The crate root: the modules the engine is made of.
//!
//! Nothing here is a document, a page or a table of cells. This crate is one model and
//! the arithmetic under it: `eis` is the ring, `matmul` the product, `attention`,
//! `block`, `norm`, `ops` and `sample` the stages, `model` the pass, `fit` the step,
//! `tokenizer256` the bytes, and `dual`/`dyad`/`back`/`attn`/`grad` the slopes that pass
//! carries and their transposes.
//!
//! There is one pass that produces logits: [`crate::model::Model::forward`]. It used to be
//! two - a `forward` module with its own pass and a `train` module with a third - and two
//! passes that answer a number make the number unverifiable, which is why they are gone.

pub mod attention;
pub mod attn;
pub mod back;
pub mod block;
pub mod dual;
pub mod dyad;
pub mod eis;
pub mod embed;
pub mod fit;
pub mod grad;
#[cfg(test)]
pub mod invariants;
pub mod matmul;
pub mod model;
/// The three operations that are arithmetic on a whole number.
pub mod ops;
pub mod pass;
pub mod sample;
pub mod simd;

/// The training step: the weights move, and the loss says which way.
pub mod train;
pub mod tokenizer256;
