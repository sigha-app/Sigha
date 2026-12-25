#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Neighbours {
    pub top: bool,
    pub left: bool,
    pub top_left: bool,
}

impl Neighbours {
    
    pub const NONE: Neighbours = Neighbours { top: false, left: false, top_left: false };
    pub const ALL: Neighbours = Neighbours { top: true, left: true, top_left: true };
}

#[derive(Debug, Clone, Copy)]
pub struct Samples4x4 {
    pub top: [i32; 8],
    pub left: [i32; 5],
    pub top_left: i32,
    pub have: Neighbours,
    
    pub top_right: bool,
}

fn clip(v: i32) -> i32 {
    v.clamp(0, 255)
}

fn fill(s: &Samples4x4) -> ([i32; 8], [i32; 5], i32) {
    let mut top = s.top;
    let mut left = s.left;
    let mut top_left = s.top_left;
    match (s.have.top, s.have.left) {
        (true, true) => {
            if !s.top_right {
                for i in 4..8 {
                    top[i] = top[3];
                }
            }
        }
        (true, false) => {
            left = [top[0]; 5];
            top_left = top[0];
            if !s.top_right {
                for i in 4..8 {
                    top[i] = top[3];
                }
            }
        }
        (false, true) => {
            top = [left[0]; 8];
            top_left = left[0];
        }
        (false, false) => {
            top = [128; 8];
            left = [128; 5];
            top_left = 128;
        }
    }
    (top, left, top_left)
}

/// The chroma DC prediction: one rule for the four sub-blocks, not four cases
/// each.
///
/// Every sub-block predicts the rounded mean of the neighbour samples it is
/// given, and which segments those are follows from the block's edge instead of
/// being a case of its own. A sub-block takes the top four of its own column and
/// the left four of its own row. With both neighbours there, the top-right
/// sub-block takes the top alone and the bottom-left one the left alone - the
/// two segments that run along the block's edge - so the corner sub-block and
/// the interior one take eight samples and the other two take four. With one
/// neighbour every sub-block takes that one, and with neither the block predicts
/// 128.
pub fn predict_chroma_dc(
    top: &[i32],
    left: &[i32],
    have: Neighbours,
    out: &mut [i32],
    size: usize,
) {
    const NO_NEIGHBOUR: i32 = 128;
    for y_o in (0..size).step_by(4) {
        for x_o in (0..size).step_by(4) {
            // The segments this sub-block takes: its own four of the top row and
            // its own four of the left column, each counted when that neighbour
            // exists and the edge rule above gives it to this sub-block.
            let takes_top = have.top && (y_o == 0 || x_o > 0 || !have.left);
            let takes_left = have.left && (x_o == 0 || y_o > 0 || !have.top);
            let count = 4 * (usize::from(takes_top) + usize::from(takes_left));
            let mut sum = 0;
            if takes_top {
                sum += top[x_o..x_o + 4].iter().sum::<i32>();
            }
            if takes_left {
                sum += left[y_o..y_o + 4].iter().sum::<i32>();
            }
            let dc = if count == 0 {
                NO_NEIGHBOUR
            } else {
                (sum + count as i32 / 2) >> count.trailing_zeros()
            };
            for yy in 0..4 {
                for xx in 0..4 {
                    out[(y_o + yy) * size + x_o + xx] = dc;
                }
            }
        }
    }
}

/// The coefficient the plane prediction scales its weighted differences by.
///
/// The plane is `a + b*(x-centre) + c*(y-centre)`, and the sum is divided by 32
/// before it lands on a sample, so a ramp of one per sample has to come back as
/// one per sample. The weighted sum `h` over such a ramp is `2*s*Σ j²`, with `j`
/// running to half the block, so the coefficient that turns `h` into `b` is
/// `2^11 / (2*Σ j²)`: 2048/408 = 5.02 for the sixteen-sample block and
/// 2048/60 = 34.13 for the eight-sample one. That is where the 5 and the 34 come
/// from - one normalisation, rounded to the nearest whole number, which is why
/// both land on 2040 rather than 2048.
fn plane_coefficient(size: usize) -> i32 {
    let squares: i64 = (1..=size as i64 / 2).map(|j| j * j).sum();
    let coefficient = (2048 + squares) / (2 * squares);
    i32::try_from(coefficient).expect("a block is at most 32 samples on a side")
}

pub fn predict_block(
    mode: u32,
    size: usize,
    top: &[i32],
    left: &[i32],
    top_left: i32,
    have: Neighbours,
    out: &mut [i32],
) {
    // A prediction block is at most 32 samples on a side, so every size, half
    // size and loop counter below is inside i32.
    let size_i = i32::try_from(size).expect("a block is at most 32 samples on a side");
    let (top_v, left_v) = match (have.top, have.left) {
        (true, true) => (top[0], left[0]),
        (true, false) => (top[0], top[0]),
        (false, true) => (left[0], left[0]),
        (false, false) => (128, 128),
    };
    match mode {
        
        0 => {
            for y in 0..size {
                for x in 0..size {
                    out[y * size + x] = if have.top { top[x] } else { 128 };
                }
            }
        }
        
        1 => {
            for y in 0..size {
                for x in 0..size {
                    out[y * size + x] = if have.left { left[y] } else { 128 };
                }
            }
        }
        
        2 => {
            let v = match (have.top, have.left) {
                (true, true) => {
                    let sum: i32 = top[..size].iter().sum::<i32>()
                        + left[..size].iter().sum::<i32>();
                    (sum + size_i) / (2 * size_i)
                }
                (true, false) => {
                    let sum: i32 = top[..size].iter().sum();
                    (sum + size_i / 2) / size_i
                }
                (false, true) => {
                    let sum: i32 = left[..size].iter().sum();
                    (sum + size_i / 2) / size_i
                }
                (false, false) => 128,
            };
            out[..size * size].fill(v);
        }
        
        _ => {
            let half = size / 2;
            let half_i = i32::try_from(half).expect("half a block is at most 16 samples");
            if have.top && have.left && top.len() >= size && left.len() >= size {
                let p_top = |x: i32| -> i32 {
                    if x < 0 { top_left } else { top[x as usize] }
                };
                let p_left = |y: i32| -> i32 {
                    if y < 0 { top_left } else { left[y as usize] }
                };
                let mut h = 0i32;
                let mut v = 0i32;
                for i in 0..half_i {
                    let w = i + 1;
                    h += w * (p_top(half_i + i) - p_top(half_i - 2 - i));
                    v += w * (p_left(half_i + i) - p_left(half_i - 2 - i));
                }
                
                let a = 16 * (left[size - 1] + top[size - 1]);
                let coef = plane_coefficient(size);
                let b = (coef * h + 32) >> 6;
                let c = (coef * v + 32) >> 6;
                let centre = half_i - 1;
                for y in 0..size_i {
                    for x in 0..size_i {
                        
                        let pred = (a + b * (x - centre) + c * (y - centre) + 16) >> 5;
                        out[(y * size_i + x) as usize] = clip(pred);
                    }
                }
            } else {
                
                let v = (top_v + left_v) / 2;
                out[..size * size].fill(v);
            }
        }
    }
}

pub fn predict_4x4(mode: u32, s: &Samples4x4, out: &mut [i32; 16]) {
    let (top, left, tl) = fill(s);
    
    let pt = |x: i32| -> i32 {
        if x < 0 {
            tl
        } else {
            top[x as usize]
        }
    };
    let pl = |y: i32| -> i32 {
        if y < 0 {
            tl
        } else {
            left[y as usize]
        }
    };
    if mode == 2 {
        
        let v = match (s.have.top, s.have.left) {
            (true, true) => {
                (top[0] + top[1] + top[2] + top[3] + left[0] + left[1] + left[2] + left[3] + 4) >> 3
            }
            (true, false) => (top[0] + top[1] + top[2] + top[3] + 2) >> 2,
            (false, true) => (left[0] + left[1] + left[2] + left[3] + 2) >> 2,
            (false, false) => 128,
        };
        out.fill(v);
        return;
    }
    for y in 0..4i32 {
        for x in 0..4i32 {
            let pred = match mode {
                0 => pt(x),
                1 => pl(y),
                3 => {
                    
                    if x == 3 && y == 3 {
                        (pt(6) + 3 * pt(7) + 2) >> 2
                    } else {
                        (pt(x + y) + 2 * pt(x + y + 1) + pt(x + y + 2) + 2) >> 2
                    }
                }
                4 => {
                    
                    if x > y {
                        (pt(x - y - 2) + 2 * pt(x - y - 1) + pt(x - y) + 2) >> 2
                    } else if x < y {
                        (pl(y - x - 2) + 2 * pl(y - x - 1) + pl(y - x) + 2) >> 2
                    } else {
                        (pt(0) + 2 * tl + pl(0) + 2) >> 2
                    }
                }
                5 => {
                    
                    let z = 2 * x - y;
                    let h = y >> 1;
                    if z >= 0 && z % 2 == 0 {
                        (pt(x - h - 1) + pt(x - h) + 1) >> 1
                    } else if z > 0 {
                        (pt(x - h - 2) + 2 * pt(x - h - 1) + pt(x - h) + 2) >> 2
                    } else if z == -1 {
                        (pl(0) + 2 * tl + pt(0) + 2) >> 2
                    } else {
                        (pl(y - 1) + 2 * pl(y - 2) + pl(y - 3) + 2) >> 2
                    }
                }
                6 => {
                    
                    let z = 2 * y - x;
                    let h = x >> 1;
                    if z >= 0 && z % 2 == 0 {
                        (pl(y - h - 1) + pl(y - h) + 1) >> 1
                    } else if z > 0 {
                        (pl(y - h - 2) + 2 * pl(y - h - 1) + pl(y - h) + 2) >> 2
                    } else if z == -1 {
                        (pl(0) + 2 * tl + pt(0) + 2) >> 2
                    } else {
                        (pt(x - 1) + 2 * pt(x - 2) + pt(x - 3) + 2) >> 2
                    }
                }
                7 => {
                    
                    let h = y >> 1;
                    if y % 2 == 0 {
                        (pt(x + h) + pt(x + h + 1) + 1) >> 1
                    } else {
                        (pt(x + h) + 2 * pt(x + h + 1) + pt(x + h + 2) + 2) >> 2
                    }
                }
                8 => {
                    
                    let z = x + 2 * y;
                    let h = x >> 1;
                    if z % 2 == 0 && z < 6 {
                        (pl(y + h) + pl(y + h + 1) + 1) >> 1
                    } else if z < 5 {
                        (pl(y + h) + 2 * pl(y + h + 1) + pl(y + h + 2) + 2) >> 2
                    } else if z == 5 {
                        (pl(2) + 3 * pl(3) + 2) >> 2
                    } else {
                        pl(3)
                    }
                }
                _ => return,
            };
            out[(y * 4 + x) as usize] = clip(pred);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The four-case chain `predict_chroma_dc` was written as, kept here as the
    /// oracle: one branch per sub-block, with the three mean formulas repeated
    /// inside them. The rule that replaced it has to agree with this on every
    /// input, and this is the only place the old shape still exists.
    fn dc_by_case(top: &[i32], left: &[i32], have: Neighbours, out: &mut [i32], size: usize) {
        let default_dc = 128;
        for y_o in (0..size).step_by(4) {
            for x_o in (0..size).step_by(4) {
                let sum_top = || top[x_o] + top[x_o + 1] + top[x_o + 2] + top[x_o + 3];
                let sum_left = || left[y_o] + left[y_o + 1] + left[y_o + 2] + left[y_o + 3];
                let dc = if x_o == 0 && y_o == 0 {
                    if have.top && have.left {
                        (sum_top() + sum_left() + 4) >> 3
                    } else if have.top {
                        (sum_top() + 2) >> 2
                    } else if have.left {
                        (sum_left() + 2) >> 2
                    } else {
                        default_dc
                    }
                } else if y_o == 0 {
                    if have.top {
                        (sum_top() + 2) >> 2
                    } else if have.left {
                        (sum_left() + 2) >> 2
                    } else {
                        default_dc
                    }
                } else if x_o == 0 {
                    if have.left {
                        (sum_left() + 2) >> 2
                    } else if have.top {
                        (sum_top() + 2) >> 2
                    } else {
                        default_dc
                    }
                } else if have.top && have.left {
                    (sum_top() + sum_left() + 4) >> 3
                } else if have.top {
                    (sum_top() + 2) >> 2
                } else if have.left {
                    (sum_left() + 2) >> 2
                } else {
                    default_dc
                };
                for yy in 0..4 {
                    for xx in 0..4 {
                        out[(y_o + yy) * size + x_o + xx] = dc;
                    }
                }
            }
        }
    }

    fn neighbours(top: bool, left: bool) -> Neighbours {
        Neighbours { top, left, top_left: top && left }
    }

    /// The rule and the chain it replaced predict the same block, for every
    /// combination of neighbours a block can have, both block sizes, and a set
    /// of sample rows that reaches the rounding in both directions.
    #[test]
    fn the_dc_rule_agrees_with_the_four_case_chain() {
        let rows: [([i32; 8], [i32; 8]); 5] = [
            ([10, 20, 30, 40, 50, 60, 70, 80], [11, 21, 31, 41, 51, 61, 71, 81]),
            ([0; 8], [0; 8]),
            ([255; 8], [255; 8]),
            ([7, 200, 13, 240, 90, 1, 255, 128], [3, 77, 199, 42, 255, 0, 64, 17]),
            ([128; 8], [254, 1, 254, 1, 254, 1, 254, 1]),
        ];
        for size in [4usize, 8] {
            for (top, left) in rows {
                for have in [
                    neighbours(false, false),
                    neighbours(true, false),
                    neighbours(false, true),
                    neighbours(true, true),
                ] {
                    let mut rule = vec![0i32; size * size];
                    let mut chain = vec![0i32; size * size];
                    predict_chroma_dc(&top, &left, have, &mut rule, size);
                    dc_by_case(&top, &left, have, &mut chain, size);
                    assert_eq!(
                        rule, chain,
                        "size {size}, neighbours {have:?}, top {top:?}, left {left:?}"
                    );
                }
            }
        }
    }

    /// What each of the four sub-blocks takes, at the numbers a reader can
    /// check: with both neighbours there the corner and the interior block take
    /// eight samples and the other two take four, and with one neighbour every
    /// sub-block takes that one.
    #[test]
    fn the_dc_of_each_sub_block_is_the_mean_of_the_segments_it_takes() {
        let top = [10, 20, 30, 40, 50, 60, 70, 80];
        let left = [11, 21, 31, 41, 51, 61, 71, 81];
        let mut out = [0i32; 64];
        let quadrant = |out: &[i32]| [out[0], out[4], out[8 * 4], out[8 * 4 + 4]];
        predict_chroma_dc(&top, &left, neighbours(true, true), &mut out, 8);
        assert_eq!(quadrant(&out), [26, 65, 66, 66]);
        assert_eq!(out[1], 26, "a whole sub-block holds its own DC");
        assert_eq!(out[8 * 4 + 5], 66, "and so does the interior one");
        predict_chroma_dc(&top, &left, neighbours(true, false), &mut out, 8);
        assert_eq!(quadrant(&out), [25, 65, 25, 65]);
        predict_chroma_dc(&top, &left, neighbours(false, true), &mut out, 8);
        assert_eq!(quadrant(&out), [26, 26, 66, 66]);
        predict_chroma_dc(&top, &left, neighbours(false, false), &mut out, 8);
        assert_eq!(quadrant(&out), [128, 128, 128, 128]);
    }

    /// The plane prediction at a size the standard does not define it at, which
    /// is the case this change is: the eight-sample coefficient a four-sample
    /// block used to be given is 1.5 times the slope it needs, and the
    /// four-sample coefficient is 205.
    #[test]
    fn a_four_sample_plane_carries_its_ramp() {
        let size = 4usize;
        let top: Vec<i32> = (0..size).map(|x| 40 + 2 * x as i32).collect();
        let left = top.clone();
        let mut out = vec![0i32; size * size];
        predict_block(3, size, &top, &left, 40, Neighbours::ALL, &mut out);
        for k in 1..size {
            let step = out[k * size + k] - out[(k - 1) * size + (k - 1)];
            assert!(
                (step - 4).abs() <= 1,
                "the plane steps {step} where the ramp steps 4"
            );
        }
        // A flat block still predicts flat: the coefficient multiplies the
        // weighted differences, and a block with none has none.
        let flat = vec![40i32; size];
        predict_block(3, size, &flat, &flat, 40, Neighbours::ALL, &mut out);
        assert!(out.iter().all(|&v| v == 40), "a flat block predicts {out:?}");
    }


    /// The three coefficients are one normalisation: the weighted differences of
    /// a ramp come to `2*s*Σ j²`, and the coefficient that turns them back into
    /// a slope per sample is `2^11 / (2*Σ j²)`.
    #[test]
    fn the_plane_coefficient_is_the_inverse_of_the_weighted_sum() {
        assert_eq!(plane_coefficient(16), 5);
        assert_eq!(plane_coefficient(8), 34);
        assert_eq!(plane_coefficient(4), 205);
        for size in [4usize, 8, 16] {
            let squares: i64 = (1..=size as i64 / 2).map(|j| j * j).sum();
            let scaled = i64::from(plane_coefficient(size)) * 2 * squares;
            assert!(
                (scaled - 2048).abs() <= 32,
                "size {size}: the coefficient scales the sum to {scaled}, not to 2^11"
            );
        }
    }

}
