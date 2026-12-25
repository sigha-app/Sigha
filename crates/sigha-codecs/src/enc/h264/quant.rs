use crate::media::video::h264::transform;

pub fn scan_order() -> [usize; 16] {
    let mut out = [0usize; 16];
    for scan in 0..16 {
        let mut basis = [0i32; 16];
        basis[scan] = 1;
        let raster = transform::inverse_scan_4x4(&basis);
        let pos = raster.iter().position(|&v| v == 1).expect("a basis vector survives the scan");
        out[pos] = scan;
    }
    out
}

pub fn pos_class(i: usize) -> usize {
    let (x, y) = (i % 4, i / 4);
    match (x % 2, y % 2) {
        (0, 0) => 0,
        (1, 1) => 1,
        _ => 2,
    }
}

pub fn decoder_scale(m: usize, class: usize) -> i32 {
    
    let pos = match class {
        0 => 0,
        1 => 5,
        _ => 1,
    };
    let mut block = [0i32; 16];
    block[pos] = 1;
    transform::dequantise(&mut block, m as i32, &transform::scaling_for(true));
    block[pos]
}

/// The forward multipliers: the decoder's scale table, inverted.
///
/// `quantise` divides by `2^(15 + qp/6)` and the decoder multiplies by the scale
/// `dequantise` applies, so the two tables are reciprocal and cannot be chosen
/// apart. For each of the six rows and the three position classes
///
///     MF(m, c) * V(m, c) * g(c) = 2^21
///
/// holds, where `V(m, c)` is `decoder_scale` - what the decoder's own
/// dequantisation gives one level against the flat list, so the multiplier is
/// read off the decoder instead of typed beside it - and `g(c)` is the weight
/// that makes the pair reciprocal: 16 on (even, even), 25 on (odd, odd) and 20
/// on the mixed class, the products of 4 on an even index and 5 on an odd one.
pub fn forward_table() -> [[i32; 4]; 6] {
    const EVEN: i64 = 4;
    const ODD: i64 = 5;
    const FIXED: i64 = 1 << 21;
    let mut table = [[0i32; 4]; 6];
    for (m, row) in table.iter_mut().enumerate() {
        for (class, slot) in row.iter_mut().take(3).enumerate() {
            let weight = match class {
                0 => EVEN * EVEN,
                1 => ODD * ODD,
                _ => EVEN * ODD,
            };
            let scale = i64::from(decoder_scale(m, class)) * weight;
            *slot = i32::try_from((FIXED + scale / 2) / scale)
                .expect("a forward multiplier fits in the sixteen bits the standard gives it");
        }
    }
    table
}

pub fn forward_transform(block: &[i32; 16]) -> [i32; 16] {
    let mut tmp = [0i32; 16];
    for y in 0..4 {
        let d = [block[y * 4], block[y * 4 + 1], block[y * 4 + 2], block[y * 4 + 3]];
        let e = [d[0] + d[3], d[1] + d[2], d[1] - d[2], d[0] - d[3]];
        tmp[y * 4] = e[0] + e[1];
        tmp[y * 4 + 1] = 2 * e[3] + e[2];
        tmp[y * 4 + 2] = e[0] - e[1];
        tmp[y * 4 + 3] = e[3] - 2 * e[2];
    }
    let mut out = [0i32; 16];
    for x in 0..4 {
        let d = [tmp[x], tmp[4 + x], tmp[8 + x], tmp[12 + x]];
        let e = [d[0] + d[3], d[1] + d[2], d[1] - d[2], d[0] - d[3]];
        out[x] = e[0] + e[1];
        out[4 + x] = 2 * e[3] + e[2];
        out[8 + x] = e[0] - e[1];
        out[12 + x] = e[3] - 2 * e[2];
    }
    out
}

pub fn quantise(w: &[i32; 16], qp: i32, mf: &[[i32; 4]; 6]) -> [i32; 16] {
    let qp = qp.clamp(0, 51);
    let m = (qp % 6) as usize;
    let qbits = 15 + qp / 6;
    let f = (1 << qbits) / 3;
    let mut out = [0i32; 16];
    for i in 0..16 {
        let scale = mf[m][pos_class(i)];
        let v = w[i];
        let magnitude = ((v.unsigned_abs() as i64 * scale as i64 + f as i64) >> qbits) as i32;
        out[i] = if v < 0 { -magnitude } else { magnitude };
    }
    out
}

pub fn quantise_ac(w: &[i32; 16], qp: i32, mf: &[[i32; 4]; 6]) -> [i32; 16] {
    let mut levels = quantise(w, qp, mf);
    levels[0] = 0;
    levels
}

pub fn forward_hadamard_luma(dc: &mut [i32; 16]) {
    for y in 0..4 {
        let d = [dc[y * 4], dc[y * 4 + 1], dc[y * 4 + 2], dc[y * 4 + 3]];
        let e = [d[0] + d[2], d[0] - d[2], d[1] - d[3], d[1] + d[3]];
        let f = [e[0] + e[3], e[1] + e[2], e[1] - e[2], e[0] - e[3]];
        for x in 0..4 {
            dc[y * 4 + x] = f[x];
        }
    }
    for x in 0..4 {
        let d = [dc[x], dc[4 + x], dc[8 + x], dc[12 + x]];
        let e = [d[0] + d[2], d[0] - d[2], d[1] - d[3], d[1] + d[3]];
        let f = [e[0] + e[3], e[1] + e[2], e[1] - e[2], e[0] - e[3]];
        for y in 0..4 {
            dc[y * 4 + x] = f[y];
        }
    }
}

pub fn forward_hadamard_chroma(dc: &mut [i32; 4]) {
    let (c00, c01, c10, c11) = (dc[0], dc[1], dc[2], dc[3]);
    let (t00, t01, t10, t11) = (c00 + c10, c01 + c11, c00 - c10, c01 - c11);
    dc[0] = t00 + t01;
    dc[1] = t00 - t01;
    dc[2] = t10 + t11;
    dc[3] = t10 - t11;
}

fn div_round(numerator: i64, denominator: i64) -> i32 {
    let d = denominator.max(1);
    let n = numerator;
    let half = d / 2;
    let v = if n >= 0 { (n + half) / d } else { -((-n + half) / d) };
    v as i32
}

pub fn quantise_dc_luma(w00: &[i32; 16], qp: i32) -> [i32; 16] {
    let qp = qp.clamp(0, 51);
    let m = (qp % 6) as usize;
    let q = qp / 6;
    let v = decoder_scale(m, 0) as i64;
    let mut h = *w00;
    forward_hadamard_luma(&mut h);
    let denom = v * (1i64 << q);
    let mut out = [0i32; 16];
    for i in 0..16 {
        out[i] = div_round(h[i] as i64, denom);
    }
    out
}

pub fn quantise_dc_chroma(w00: &[i32; 4], qp: i32) -> [i32; 4] {
    let qp = qp.clamp(0, 51);
    let m = (qp % 6) as usize;
    let q = qp / 6;
    let v = decoder_scale(m, 0) as i64;
    let mut h = *w00;
    forward_hadamard_chroma(&mut h);
    let denom = v * (1i64 << q);
    let mut out = [0i32; 4];
    for i in 0..4 {
        out[i] = div_round(2 * h[i] as i64, denom);
    }
    out
}

pub fn reconstruct(levels_raster: &[i32; 16], qp: i32, pred: &[i32; 16], ac_only: bool) -> [i32; 16] {
    let mut block = *levels_raster;
    let scaling = transform::scaling_for(true);
    if ac_only {
        transform::dequantise_ac(&mut block, qp, &scaling);
    } else {
        transform::dequantise(&mut block, qp, &scaling);
    }
    transform::inverse_transform(&mut block);
    for i in 0..16 {
        block[i] += pred[i];
    }
    block
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The eighteen multipliers the table used to state, so the rule that
    /// replaced it is checked against the numbers and not against itself.
    const STATED: [[i32; 4]; 6] = [
        [13107, 5243, 8066, 0],
        [11916, 4660, 7490, 0],
        [10082, 4194, 6554, 0],
        [9362, 3647, 5825, 0],
        [8192, 3355, 5243, 0],
        [7282, 2893, 4559, 0],
    ];

    /// The table is the decoder's scale inverted, at the numbers the standard
    /// states: every one of the eighteen comes out where it was, and the fourth
    /// column, which no position class reaches, stays zero.
    #[test]
    fn the_forward_table_is_the_decoder_scale_inverted() {
        assert_eq!(forward_table(), STATED);
        for (m, row) in STATED.iter().enumerate() {
            for (class, &mf) in row.iter().take(3).enumerate() {
                let weight = match class {
                    0 => 16i64,
                    1 => 25,
                    _ => 20,
                };
                let product = i64::from(mf) * i64::from(decoder_scale(m, class)) * weight;
                // The multiplier is a whole number, so the product lands within
                // half of one step from the fixed point it was rounded to.
                let scale = i64::from(decoder_scale(m, class)) * weight;
                assert!(
                    (product - (1 << 21)).abs() <= scale / 2,
                    "row {m} class {class}: the pair multiplies to {product}, not to 2^21"
                );
            }
        }
    }
}
