//! The drawing vocabulary: the command list a window builds and the rasterisers that turn it
//! into pixels.
//!
//! It lived in a crate of its own, below both the window and the engine, because when it sat
//! inside the engine the window reached down for it and the engine reached up for the window's
//! renderers. It moved here for the reason the crate has its name: the vocabulary that draws is
//! what this crate is, and the two readers - the window and the root's own renderers - point at
//! one crate instead of two.

#![forbid(unsafe_code)]

pub mod draw;

/// The scanline rasterisers: edges, coverage, spans, blending.
pub mod scanline;
