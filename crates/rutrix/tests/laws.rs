//! The numbers the hot path quantizes with, and what is checked about each.
//!
//! The first two tests are the framework link: the library entries are about this
//! crate's constants, so a constant that moves has to move a proof with it, and the
//! three entries are re-run through the kernel rather than trusted.
//!
//! The other three are the claims the proof language cannot state - it has no floats
//! and no division - written as tests that say exactly what they check:
//!
//! * `every_q4_weight_is_within_half_a_block_scale` checks the ROUNDING BOUND on a
//!   block whose values are known: the reconstruction error of every weight is at most
//!   half the block's scale, which is the property round-to-nearest has and truncation
//!   does not.
//! * `the_stored_scale_is_the_scale_the_weights_were_quantized_against` checks the F16
//!   ROUND-TRIP: the scale a block stores, decoded back to f32, is the divisor that
//!   reproduces every nibble. A quantizer that divided by the f32 scale and stored an
//!   f16 one would fail here.
//! * `the_simd_quantizer_rounds_like_the_scalar_one` checks the ROUNDING MODE: the AVX2
//!   path's codes are the ones `f32::round` gives, halves away from zero, so the two
//!   paths cannot drift apart on a tie.
//!
//! What none of them checks: the dot product against a real-valued reference beyond the
//! kernel's own tolerance, which is `crates/rutrix/tests/kernels.rs`'s job.

use rutrix::f16::f16_to_f32;
use rutrix::q4::{self, Q4_BLOCK};

#[test]
fn the_laws_state_this_crates_numbers() {
    rutrix::laws::constants_hold().unwrap();
}

#[test]
fn the_three_entries_close_in_the_kernel() {
    rutrix::laws::prove().unwrap();
}

#[test]
fn every_q4_weight_is_within_half_a_block_scale() {
    let w: Vec<f32> = (0..Q4_BLOCK * 4)
        .map(|i| ((i * 37 % 23) as f32 - 11.0) / 7.0)
        .collect();
    let blocks = q4::quantize(&w);
    let deq = q4::dequantize(&blocks);
    for (b, blk) in blocks.iter().enumerate() {
        let s = f16_to_f32(blk.scale);
        if s == 0.0 {
            continue;
        }
        for j in 0..Q4_BLOCK {
            let got = deq[b * Q4_BLOCK + j];
            let want = w[b * Q4_BLOCK + j];
            assert!(
                (want - got).abs() <= s / 2.0 + 1e-6,
                "block {b} weight {j}: {want} decoded to {got}, more than half of {s}"
            );
        }
    }
}

#[test]
fn the_stored_scale_is_the_scale_the_weights_were_quantized_against() {
    let w: Vec<f32> = (0..Q4_BLOCK * 4)
        .map(|i| ((i * 53 % 29) as f32 - 14.0) / 5.0)
        .collect();
    let blocks = q4::quantize(&w);
    for (b, blk) in blocks.iter().enumerate() {
        let s = f16_to_f32(blk.scale);
        if s == 0.0 {
            continue;
        }
        for j in 0..Q4_BLOCK {
            let nib = if j < 16 {
                blk.qs[j] & 0x0F
            } else {
                blk.qs[j - 16] >> 4
            };
            let q = nib as i32 - 8;
            assert!((-8..=7).contains(&q), "block {b}: nibble {nib} decodes to {q}");
            let want = (w[b * Q4_BLOCK + j] / s).round().clamp(-8.0, 7.0) as i32;
            assert_eq!(q, want, "block {b} weight {j}: stored {q}, the stored scale gives {want}");
        }
    }
}

#[test]
fn the_simd_quantizer_rounds_like_the_scalar_one() {
    if !rutrix::gemm::avx2_available() {
        eprintln!("skipping: this CPU reports no avx2+fma");
        return;
    }
    let x: Vec<f32> = (0..32 * 8)
        .map(|i| ((i * 53 % 97) as f32 - 48.0) / 13.0)
        .collect();
    let xq = q4::quantize_x(&x);
    for (b, blk) in x.as_chunks::<32>().0.iter().enumerate() {
        let s = xq.scales[b];
        if s == 0.0 {
            continue;
        }
        for j in 0..32 {
            let want = (blk[j] / s).round().clamp(-127.0, 127.0) as i8;
            assert_eq!(
                xq.qs[b * 32 + j], want,
                "block {b} weight {j}: the SIMD path gives {} and f32::round gives {want}",
                xq.qs[b * 32 + j]
            );
        }
    }
}
