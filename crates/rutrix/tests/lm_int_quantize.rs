//! A row's exponent is clamped at `S`, and the integers stored for that row are not.
//!
//! `QMat::quantize` picks the largest exponent that keeps a row inside `i8`, then stores
//! `min(ex, S)` because the forward reads a weight back as `(w << S) >> e` and that is exact
//! only while `e <= S`. The quantizer keeps using the unclamped exponent for its scale, so a
//! row whose largest weight is small enough to push `ex` past `S` is stored as `v * 2^ex` and
//! read back as `v * 2^ex`, while the reader believes it is reading `v * 2^S`: the row comes
//! back `2^(ex-S)` times too large.

use rutrix::lm_int::QMat;
use rutrix::lm_laws::S;

#[test]
fn a_row_whose_exponent_is_clamped_still_reads_back_as_its_weights() {
    let w: Vec<f32> = vec![0.0005, -0.001, 0.002, -0.0001];
    let m = QMat::quantize(&w, 1, w.len(), 127);
    let e = m.e[0] as u32;
    assert_eq!(e, S, "the stored exponent is clamped at the activation's own scale");

    for (c, &v) in w.iter().enumerate() {
        let back = ((m.at(0, c) as i64) << S) >> e;
        let want = (v * (1i64 << S) as f32).round() as i64;
        assert!(
            (back - want).abs() <= 1,
            "column {c}: {v} was quantized to {} and reads back as {back} units of 2^-{S}, which is {}; the value is {want} units",
            m.at(0, c),
            back as f32 / (1i64 << S) as f32
        );
    }
}
