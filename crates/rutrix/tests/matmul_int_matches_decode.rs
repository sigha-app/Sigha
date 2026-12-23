//! The batched verification pass and the decode matvec must compute the same dot.
//!
//! They did not, for a Q4 tensor that carries the four-row repack: `matmul_int` ran the
//! single-row kernel (`dot_q4xq8`) while the decode path ran `dot_rep4`, and the two sum in
//! different orders. On a dot of 130 they disagree by up to 1.5e-5, which is 1e-7 relative -
//! and that was enough to move the logits of one token by 0.166 after 24 layers, because the
//! hidden state carries the difference forward (3e-8 at layer 0, 4e-4 by layer 21).
//!
//! Speculative decoding reads exactly that: the draft proposes with the decode path and the
//! target verifies with the batched one, so a mismatch rejects proposals the model would have
//! made. Measured on the 0.5B file at `k=64`, `max_new=16`, draft = target: 49 of 63
//! proposals accepted before this, 63 of 63 after.

use rutrix::pool::Pool;
use rutrix::q4;
use rutrix::quant::QTensor;

fn lcg(seed: &mut u64) -> f32 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*seed >> 33) as f32 / (1u64 << 31) as f32) - 1.0
}

#[test]
fn the_batched_gemm_computes_what_the_decode_matvec_computes() {
    let (rows, cols) = (64usize, 256usize);
    let bpr = cols / 32;
    let mut s = 12345u64;
    let w: Vec<f32> = (0..rows * cols).map(|_| lcg(&mut s)).collect();
    let blocks = q4::quantize(&w);
    let rep = q4::repack4(&blocks, bpr);
    let t = QTensor::Q4 { blocks, cols, rep: Some(std::sync::Arc::new(rep)) };
    let a: Vec<f32> = (0..3 * cols).map(|_| lcg(&mut s) * 2.0).collect();
    let pool = Pool::new(2);
    let mut via_decode = vec![0.0f32; 3 * rows];
    for j in 0..3 {
        let x = &a[j * cols..(j + 1) * cols];
        let xq = q4::quantize_x(x);
        t.matvec_decode(&pool, &xq, x, &mut via_decode[j * rows..(j + 1) * rows]);
    }
    let mut via_batched = vec![0.0f32; 3 * rows];
    t.matmul_int(&a, 3, &mut via_batched, &pool);
    let mut worst = 0.0f32;
    for i in 0..3 * rows {
        worst = worst.max((via_decode[i] - via_batched[i]).abs());
    }
    assert_eq!(
        worst, 0.0,
        "the batched GEMM and the decode matvec disagree by {worst:e}: a speculative \
         verification pass rejects proposals the draft model made"
    );
}
