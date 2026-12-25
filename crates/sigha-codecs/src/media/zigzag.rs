//! The eight-by-eight scan, once.
//!
//! JPEG, MPEG-4 part 2 and the H.264 eight-by-eight transform read a block in
//! the same order: anti-diagonal by anti-diagonal, each taken in the opposite
//! direction to the one before it. Two of those files typed the sixty-four
//! positions out and the third generated them, so one order existed three times
//! with nothing comparing the copies - and a block read in the wrong order
//! decodes to a different picture with no error anywhere.
//!
//! `order` is the rule for any size; `ZIGZAG_8X8` is what it produces at eight,
//! as raster indices, for the decoders that index a block by scan position.

/// The positions of an `n`-by-`n` block in scan order: anti-diagonal by
/// anti-diagonal, each taken in the opposite direction to the one before it.
///
/// This is the rule behind T.81 Figure A.6, behind MPEG-4's scan, and behind
/// Table 8-13 of the H.264 specification, which are the same order.
pub fn order(n: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(n * n);
    for s in 0..(2 * n - 1) {
        let lo = s.saturating_sub(n - 1);
        let hi = s.min(n - 1);
        if s % 2 == 0 {
            for col in lo..=hi {
                out.push((s - col, col));
            }
        } else {
            for col in (lo..=hi).rev() {
                out.push((s - col, col));
            }
        }
    }
    out
}

/// `order(8)` as raster indices: entry `k` is the position of the `k`th
/// coefficient in the block the transform reads. JPEG writes its quantisation
/// tables in this order and reads its coefficients back in it, so a rebuild
/// that writes them in another order produces a file that decodes to a
/// different picture with no error anywhere.
pub const ZIGZAG_8X8: [usize; 64] = [
    0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5, 12, 19, 26, 33, 40, 48, 41, 34, 27, 20,
    13, 6, 7, 14, 21, 28, 35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51, 58, 59,
    52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55, 62, 63,
];

#[cfg(test)]
mod tests {
    use super::*;

    /// The table is the rule at eight, position for position: this is what ties
    /// the generated order to the sixty-four numbers the decoders read.
    #[test]
    fn the_table_is_the_rule_at_eight() {
        let rule: Vec<usize> = order(8).into_iter().map(|(row, column)| row * 8 + column).collect();
        assert_eq!(rule, ZIGZAG_8X8.to_vec());
    }

    /// A scan is a permutation of the block, it starts at the corner coefficient
    /// and ends at the far one, and it never visits a position twice - the
    /// properties a transcribed table is most likely to lose.
    #[test]
    fn the_scan_visits_every_position_once() {
        let mut seen = [false; 64];
        for &position in ZIGZAG_8X8.iter() {
            assert!(position < 64, "the scan leaves the block at {position}");
            assert!(!seen[position], "position {position} is scanned twice");
            seen[position] = true;
        }
        assert!(seen.iter().all(|&s| s), "a position is never scanned");
        assert_eq!(ZIGZAG_8X8[0], 0);
        assert_eq!(ZIGZAG_8X8[63], 63);
    }
}
