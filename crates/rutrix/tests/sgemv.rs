//! `sgemv_avx2` is one FMA per weight; the scalar fallback is two roundings per weight.
//!
//! On a machine with AVX2 the two can disagree in the last bits, and the row path feeds
//! its output straight into an argmax - so the checks here are a tolerance against a
//! wider sum, and an argmax that has to match. The shapes are deliberately not multiples
//! of sixteen: the tail of the vector is the part a lane-wise loop gets wrong.

use rutrix::gemm::sgemv_avx2;

/// The same product summed in f64, one weight at a time: the anchor both paths answer to.
fn wider(w: &[f32], x: &[f32], fan_in: usize, fan_out: usize) -> Vec<f32> {
    (0..fan_out)
        .map(|j| {
            let mut acc = 0.0f64;
            for i in 0..fan_in {
                acc += w[i * fan_out + j] as f64 * x[i] as f64;
            }
            acc as f32
        })
        .collect()
}

fn pseudo(seed: u64, n: usize) -> Vec<f32> {
    let mut s = seed | 1;
    (0..n)
        .map(|_| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 40) as f32 / (1u64 << 24) as f32) - 0.5
        })
        .collect()
}

#[test]
fn the_row_matches_a_wider_sum_at_every_tail() {
    // fan_in not a multiple of 16 in any case, and fan_out not one either.
    for (fan_in, fan_out) in [(7usize, 5usize), (13, 9), (33, 17), (100, 7), (129, 33)] {
        let w = pseudo(fan_in as u64 * 31 + fan_out as u64, fan_in * fan_out);
        let x = pseudo(fan_in as u64 * 17 + 3, fan_in);
        let mut out = vec![0.0f32; fan_out];
        sgemv_avx2(&w, &x, &mut out, fan_in);
        let want = wider(&w, &x, fan_in, fan_out);
        let scale = want.iter().fold(0.0f32, |m, v| m.max(v.abs())).max(1.0);
        for (j, (got, expect)) in out.iter().zip(want.iter()).enumerate() {
            assert!(
                (got - expect).abs() <= 1e-5 * scale,
                "sgemv {fan_in}x{fan_out}: row {j} is {got} and the wider sum is {expect}"
            );
        }
    }
}

#[test]
fn the_row_picks_the_same_argmax_as_the_plain_sum() {
    // What the generation path does with the row is take the largest entry, so that is
    // the thing the two paths have to agree on - a last-bit difference that moves the
    // argmax is a different token, not a rounding note.
    for (fan_in, fan_out) in [(33usize, 200usize), (129, 64), (17, 1000)] {
        let w = pseudo(fan_in as u64 * 7 + fan_out as u64, fan_in * fan_out);
        let x = pseudo(fan_in as u64 * 13 + 1, fan_in);
        let mut out = vec![0.0f32; fan_out];
        sgemv_avx2(&w, &x, &mut out, fan_in);
        let want = wider(&w, &x, fan_in, fan_out);
        let top = |v: &[f32]| {
            let mut best = 0usize;
            for (i, &value) in v.iter().enumerate() {
                if value > v[best] {
                    best = i;
                }
            }
            best
        };
        assert_eq!(
            top(&out),
            top(&want),
            "sgemv {fan_in}x{fan_out}: the row picks {} and the plain sum picks {}",
            top(&out),
            top(&want)
        );
    }
}
