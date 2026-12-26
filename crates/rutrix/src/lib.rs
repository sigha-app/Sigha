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

pub mod algebra;
/// One step of learning, so the trainer and the binary that talks take the same one.
pub mod step;
pub mod eis;
/// The arithmetic as a circuit of gates, sixty-four lanes to a wire.
pub mod cell_contract;
pub mod cell;
pub mod gates;
pub mod inverse;
pub mod letters;
/// The cell store: `memory.bin`, mapped, a cell at a time.
pub mod store;
/// Four floors of seven hexagonal cells: the shape the user asked for, beside the model and not in it.
pub mod hex;
/// Windows from a file no step reads, and the loss on them: the number a step's own loss is not.
pub mod heldout;
pub mod transformer;
/// The model in bits: a pass that folds a window into a pattern, a table of the bytes that
/// followed it, and the readout that answers with one.
pub mod pattern;
/// The policy-to-reference ratio as a pair, with the band that bounds it.
pub mod ratio;
/// The model's number and the line that says which model it is a number about.
pub mod mcp;
pub mod model;
/// The model's number and the line that says which model it is a number about.
pub mod model_reference;
/// The reference ladder: three letters, two, one, then the unigram. Every number is against it.
pub mod reference;

/// The corpus the measurements run on, and nothing else.
pub mod train;
pub mod tokenizer256;
pub mod cell_row;
/// The model as a library: a question in, an answer or the fact that there is none.
pub mod answer;
/// A model to a file and back, with the run's own draw beside the weights.
pub mod dump;
