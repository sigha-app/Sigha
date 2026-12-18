//! The claims this crate makes about the numbers it reads, one row each.
//!
//! A claim here is a sentence about a value a reader takes from the stream: what
//! it is, the guard that bounds it, and the field that bound is small enough for.
//! `sigha_claims::claim!` expands it into a test that runs with this crate and a
//! `Claim` the gate reads, so the row and the arithmetic are one source.
//!
//! Each row says which of three kinds it is, in the line above it, and there is
//! no fourth: `proven:` names the theorem in `crates/burhan` that carries it,
//! `described:` names a measured row, and `unknown:` says what would have to be
//! known first. `cargo xtask claims` refuses a claim with none of the three.
//!
//! The bounds are the ones `gates/contracts.tsv` carries rows for, and the rows
//! name the same guard lines: a claim says what the function establishes, and a
//! row says what one guard carries. They are two sentences about one function,
//! not two copies of one sentence.

use sigha_claims::{claim, claim_floor, claims_list};

// A reference list length comes from a `num_ref_idx_active_minus1` field.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is the ceiling and the `claim!` test measures it
claim!(
    h264_ref_idx_count_fits_five_bits,
    site: "crates/sigha-codecs/src/media/video/h264/pps.rs::ref_idx_count | if minus1 > 31 {",
    claim: "a reference list length is a minus-one field the spec gives five bits, and the length it becomes is at most 32",
    limit: "`minus1 > 31` refuses before the one is added, and 31 is the largest five bits carry",
    ceiling: 31,
    fits: u8,
);

// A `log2_*_minus4` field is the spec's 4..=16 written as a minus four.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is the ceiling and the `claim!` test measures it
claim!(
    h264_log2_from_minus4_fits_four_bits,
    site: "crates/sigha-codecs/src/media/video/h264/sps.rs::log2_from_minus4 | if minus4 > 12 {",
    claim: "a log2 size is a minus-four field whose spec range is 4..=16, so the field itself is at most 12 and it needs four bits",
    limit: "`minus4 > 12` refuses before the four is added, so the size the reader returns is at most 16",
    ceiling: 12,
    fits: u8,
);

// A tile grid a PPS states, and the merge depth beside it.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is the ceiling and the `claim!` test measures it
claim!(
    hevc_tile_counts_fit_five_bits,
    site: "crates/sigha-codecs/src/media/video/hevc/pps.rs::parse | if num_tile_rows > MAX_TILE_ROWS {",
    claim: "a tile grid a PPS states is at most 20 columns by 22 rows, and both counts fit five bits",
    limit: "MAX_TILE_COLUMNS is 20 and MAX_TILE_ROWS is 22, each refused before the grid is built; `merge_minus2 > 2` is checked in the same function",
    ceiling: crate::media::video::hevc::pps::MAX_TILE_ROWS as u128,
    fits: u8,
);

// The two shift counts the level arithmetic takes, and the span it subtracts.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is the ceiling and the `claim!` test measures it
claim!(
    h264_cavlc_level_prefix_fits_six_bits,
    site: "crates/sigha-codecs/src/media/video/h264/cavlc.rs::level | if level_prefix > CAVLC_MAX_LEVEL_PREFIX {",
    claim: "a level prefix is at most 32 and a suffix length at most 6, so `level_prefix - 3` and the suffix are shift counts an i64 takes",
    limit: "CAVLC_MAX_LEVEL_PREFIX is 32 and CAVLC_MAX_SUFFIX_LENGTH is 6; the span a long prefix states is refused below 4096 so the subtraction cannot borrow",
    ceiling: crate::media::video::h264::cavlc::CAVLC_MAX_LEVEL_PREFIX as u128,
    fits: u8,
);

// The span a long level prefix states, which the level arithmetic subtracts from.
//
// unknown: the step the guard makes is not proved yet. The kernel can prove that
// 4095 is the top of twelve bits; what it does not have is the predecessor, and
// that is a definition and not a rule - `k` with `k + 1 = span` is a value the
// language already states with `exists` over `Add`, so the link between the guard
// and `span - 4096` is expressible without a subtraction in the trusted base.
// Writing that definition and its proof is the next piece of work; until then the
// step is read off the code and the row is `described`.
claim_floor!(
    h264_cavlc_level_span_floor,
    site: "crates/sigha-codecs/src/media/video/h264/cavlc.rs::level | if span < 4096 {",
    claim: "a level prefix span the arithmetic subtracts from is at least 4096, one past what twelve bits carry, so `span - 4096` is a natural and the subtraction cannot borrow",
    floor: 4096,
    refused: 4095,
    bits: 12,
    fits: u16,
    why: "`span < 4096` refuses every value a twelve-bit field carries, so what passes is at least one past that field's top",
);

// A coefficient level the transform carries.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is the ceiling and the `claim!` test measures it
claim!(
    h264_coeff_level_fits_sixteen_bits,
    site: "crates/sigha-codecs/src/media/video/h264/cavlc.rs::residual_block | if c.unsigned_abs() > MAX_COEFF_LEVEL {",
    claim: "a coefficient level is at most 32768 before it is written into the block, which sixteen bits carry",
    limit: "MAX_COEFF_LEVEL is 1 << 15, and a level past it is refused as malformed rather than truncated",
    ceiling: 32_768,
    fits: u16,
);

claims_list!(
    h264_ref_idx_count_fits_five_bits,
    h264_log2_from_minus4_fits_four_bits,
    hevc_tile_counts_fit_five_bits,
    h264_cavlc_level_prefix_fits_six_bits,
    h264_coeff_level_fits_sixteen_bits,
    h264_cavlc_level_span_floor,
);
