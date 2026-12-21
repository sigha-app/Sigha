//! rutrix: a small, dependency-free kernel crate for CPU LLM inference.
//!
//! Two building blocks so far:
//!
//! * [`gemm`] - f32 matrix multiply `C[m x n] = A[m x k] * B[k x n]` with a naive reference,
//!   a packed/blocked scalar kernel and a 6x16 AVX2/FMA microkernel.
//! * [`q4`] - a 4-bit weight format (32 weights per block, one f16 scale: GGUF's Q4_0 layout) with quantize,
//!   dequantize, dot product and quantized matvec.
//!
//! Both are checked against each other and against an f64 reference in `tests/kernels.rs`.
//!
//! [`train`] is the training side: reverse-mode autograd, an MLP with Adam, MNIST, and
//! function-preserving network widening. It trains through the same [`gemm`] kernels, so
//! one binary does both (`cargo run --release` for the bench, `-- train ...` to train).

#[cfg(not(target_arch = "x86_64"))]
compile_error!("rutrix currently targets x86_64 only: the fast kernels are AVX2/FMA intrinsics.");

pub mod f16;
pub mod gemm;
pub mod gguf;
pub mod membw;
pub mod model;
pub mod ocr;
pub mod pool;
pub mod q4;
pub mod quant;
pub mod spec;
pub mod tok;
pub mod tok_vectors;
pub mod train;
pub mod vit;
pub mod vlimg;

/// True when this CPU reports AVX2 and FMA at runtime.
pub fn avx2_available() -> bool {
    gemm::avx2_available()
}
