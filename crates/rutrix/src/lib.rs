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

/// The commit this binary was built from, baked in by `build.rs`: a log line can say which
/// trainer wrote it, which a directory listing cannot.
pub const TRAINER_COMMIT: &str = env!("RUTRIX_COMMIT");

pub mod counting;
pub mod exact;
pub mod f16;
pub mod gemm;
pub mod laws;
pub mod lm_laws;
pub mod lm_int;
pub mod lm_prim;
pub mod gguf;
pub mod kquant;
pub mod membw;
pub mod model;
pub mod ocr;
pub mod pool;
pub mod q4;
pub mod quant;
pub mod spec;
pub mod tok;
pub mod token_model;
pub mod tok_vectors;
pub mod train;
pub mod vit;
pub mod vlimg;

/// True when this CPU reports AVX2 and FMA at runtime.
pub fn avx2_available() -> bool {
    gemm::avx2_available()
}

/// The declaration the laws walker reads, and nothing else: `law!(catchall)` is a
/// no-op that marks the `_` arm it sits in. The engine carries its own copy
/// because it has no dependencies, and it is the framework's definition
/// (`crates/rutrix-guardmax/src/lib.rs`) arm for arm; `cargo xtask laws --check`
/// fails if the two stop matching, so a copy that drifts is caught, not forgotten.
#[macro_export]
macro_rules! law {
    (catchall) => {
        const _: () = ();
    };
}
pub mod lm_v11;
