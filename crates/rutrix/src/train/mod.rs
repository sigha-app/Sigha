//! Training engine: reverse-mode autograd over a per-step tape, an MLP with Adam,
//! function-preserving widening (Net2WiderNet-style neuron splitting), an MNIST
//! loader and the growing-network experiment.
//!
//! The matmuls are the same kernels the inference side uses ([`crate::gemm`]), so
//! training and inference share one GEMM implementation. No dependencies.
//!
//! Run it through the one binary: `cargo run --release -- train <cmd>`.

pub mod brain;
pub mod cascade;
pub mod data;
pub mod cli;
pub mod continual;
pub mod graph;
pub mod grow;
pub mod lm;
pub mod mnist;
pub mod nn;
pub mod policy;
pub mod optim;
pub mod rng;
pub mod spawn;
