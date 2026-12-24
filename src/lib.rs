//! The crate root: the modules the engine is made of.
//!
//! Nothing here is a document, a page or a table of cells. This crate is one model and
//! the arithmetic under it: `eis` is the ring, `ops` and `sample` the stages, `model` the
//! pass, `fit` the step, `tokenizer256` the bytes, and `dual`/`dyad`/`back`/`attn`
//! the slopes that pass carries and their transposes. The old tree - `embed`, `attention`,
//! `block` and `matmul`, and the `forward` pass over them - is gone.
//!
//! Two passes produce logits today. [`crate::model::Model::forward`] is the one the binaries
//! run and the one every number in this tree is measured through. [`crate::pass::forward`]
//! is a second, scalar pass that keeps its intermediates in a [`crate::pass::Tape`]; it is
//! what the backward walks, and it has no caller outside the training step. A third,
//! `grad::forward`, was deleted: it answered the same numbers as the model's pass, nothing
//! called it, and a pass with no caller cannot be checked against anything.

pub mod algebra;
pub mod attn;
/// The model in bits: a second model, behind a feature, that the pass above never reads.
#[cfg(feature = "bits")]
pub mod bits;
/// The model on the lattice: three coordinates a lane, six bits a coordinate, a distance for a
/// readout, and the probability it implies. Behind its own feature, so a default build has
/// neither the module nor the branch.
#[cfg(feature = "lattice")]
pub mod lattice;
/// The same model with a value and an epsilon in every coordinate, behind the same feature.
#[cfg(feature = "lattice")]
pub mod lattice_dual;
pub mod back;
pub mod dual;
pub mod dyad;
pub mod eis;
pub mod fit;
#[cfg(test)]
pub mod invariants;
pub mod model;
/// The three operations that are arithmetic on a whole number.
pub mod ops;
pub mod pass;
pub mod sample;
pub mod scale;
pub mod simd;

/// The training step: the weights move, and the loss says which way.
pub mod train;
pub mod tokenizer256;
