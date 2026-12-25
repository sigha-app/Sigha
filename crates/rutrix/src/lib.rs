//! The crate root: the modules the engine is made of.
//!
//! Nothing here is a document, a page or a table of cells. This crate is one model and the
//! arithmetic under it: `eis` is the ring and `algebra` the ring with an increment beside the
//! value, `gates` the same arithmetic as a circuit, `pattern` the state and the table,
//! `reference` the ladder every comparison is against, `inverse` the table asked the other
//! way, and `model_reference` the line that says which model a number is a number about.
//!
//! A context is carried four ways: `recurrent` as a product of matrices, `stream` as a reader
//! that learns as it reads, `attention` as one head over the same context, and `transformer`
//! as a byte-level decoder with a key-value cache. `cell_attention`, `cell` and `cell_contract` are the
//! cell as a unit of computation, and `ratio` is the policy ratio kept as a pair because the
//! engine has no division.
//!
//! `bits`, `lattice` and `lattice_dual` are two further models behind features, and
//! `tokenizer256` and `letters` are the bytes and the letters. `train` is the corpus the
//! measurements run on and nothing else.

pub mod algebra;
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
pub mod eis;
/// The arithmetic as a circuit of gates, sixty-four lanes to a wire.
pub mod attention;
pub mod cell_attention;
pub mod cell_contract;
pub mod cell;
pub mod gates;
pub mod inverse;
pub mod letters;
pub mod stream;
pub mod transformer;
/// The model in bits: a pass that folds a window into a pattern, a table of the bytes that
/// followed it, and the readout that answers with one.
pub mod pattern;
/// The policy-to-reference ratio as a pair, with the band that bounds it.
pub mod ratio;
/// The model's number and the line that says which model it is a number about.
pub mod kn;
pub mod mcp;
pub mod model;
/// The model's number and the line that says which model it is a number about.
pub mod model_reference;
/// The reference ladder: three letters, two, one, then the unigram. Every number is against it.
pub mod reference;
/// The same model as a recurrence: a state that folds one byte at a time, and a readout that
/// tests a byte by computing where it would land.
pub mod recurrent;

/// The corpus the measurements run on, and nothing else.
pub mod train;
pub mod tokenizer256;
pub mod cell_row;
/// A model to a file and back, with the run's own draw beside the weights.
pub mod dump;
