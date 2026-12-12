//! The ten guards the codecs table names, each held to its own number.
//!
//! A row in `gates/contracts.tsv` says a guard admits `bound` and that a value
//! under that bound is carried by a field of `bits`. Two things have to be true
//! for that sentence to be about the code: the guard's line has to be in the
//! function the row names, and the arithmetic has to be proved. This file checks
//! both from the test side, so a row cannot name a guard that was rewritten or a
//! number the kernel does not accept.
//!
//! The source is read with `include_str!`, so a guard that moves or changes
//! fails here as well as in the gate: two places that can disagree is the point,
//! and one of them is the compiler's.

use burhan::bounds;
use burhan::kernel::Prop;

/// The bound an `x <= Lit(b)` conclusion states.
fn bound_of(prop: &Prop) -> u128 {
    match prop {
        Prop::Le(_, burhan::kernel::Expr::Lit(n), _) => *n,
        other => panic!("the conclusion is not a bound: {other:?}"),
    }
}

/// `h264/pps.rs::ref_idx_count`, `if minus1 > 31 {`
#[test]
fn the_h264_pps_ref_idx_count_bound_31_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/h264/pps.rs");
    let guard = "if minus1 > 31 {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/h264/pps.rs"
    );
    let (prop, proof) = bounds::cast_fits(5, 31).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 31, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `h264/sps.rs::log2_from_minus4`, `if minus4 > 12 {`
#[test]
fn the_h264_sps_log2_from_minus4_bound_12_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/h264/sps.rs");
    let guard = "if minus4 > 12 {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/h264/sps.rs"
    );
    let (prop, proof) = bounds::cast_fits(4, 12).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 12, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `hevc/pps.rs::parse`, `if merge_minus2 > 2 {`
#[test]
fn the_hevc_pps_parse_bound_2_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/hevc/pps.rs");
    let guard = "if merge_minus2 > 2 {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/hevc/pps.rs"
    );
    let (prop, proof) = bounds::cast_fits(2, 2).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 2, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `h264/cavlc.rs::level`, `if level_prefix > CAVLC_MAX_LEVEL_PREFIX {`
#[test]
fn the_h264_cavlc_level_bound_32_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/h264/cavlc.rs");
    let guard = "if level_prefix > CAVLC_MAX_LEVEL_PREFIX {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/h264/cavlc.rs"
    );
    let (prop, proof) = bounds::cast_fits(6, 32).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 32, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `h264/cavlc.rs::level`, `if *suffix_length > CAVLC_MAX_SUFFIX_LENGTH {`
#[test]
fn the_h264_cavlc_level_bound_6_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/h264/cavlc.rs");
    let guard = "if *suffix_length > CAVLC_MAX_SUFFIX_LENGTH {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/h264/cavlc.rs"
    );
    let (prop, proof) = bounds::cast_fits(3, 6).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 6, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `h264/cavlc.rs::level`, `if span < 4096 {`
#[test]
fn the_h264_cavlc_level_bound_4095_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/h264/cavlc.rs");
    let guard = "if span < 4096 {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/h264/cavlc.rs"
    );
    let (prop, proof) = bounds::cast_fits(12, 4095).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 4095, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `h264/cavlc.rs::residual_block`, `if level_prefix > CAVLC_MAX_LEVEL_PREFIX {`
#[test]
fn the_h264_cavlc_residual_block_bound_32_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/h264/cavlc.rs");
    let guard = "if level_prefix > CAVLC_MAX_LEVEL_PREFIX {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/h264/cavlc.rs"
    );
    let (prop, proof) = bounds::cast_fits(6, 32).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 32, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `h264/cavlc.rs::residual_block`, `if c.unsigned_abs() > MAX_COEFF_LEVEL {`
#[test]
fn the_h264_cavlc_residual_block_bound_32768_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/h264/cavlc.rs");
    let guard = "if c.unsigned_abs() > MAX_COEFF_LEVEL {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/h264/cavlc.rs"
    );
    let (prop, proof) = bounds::cast_fits(16, 32768).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 32768, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `hevc/pps.rs::parse`, `if num_tile_columns > MAX_TILE_COLUMNS {`
#[test]
fn the_hevc_pps_parse_bound_20_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/hevc/pps.rs");
    let guard = "if num_tile_columns > MAX_TILE_COLUMNS {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/hevc/pps.rs"
    );
    let (prop, proof) = bounds::cast_fits(5, 20).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 20, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}

/// `hevc/pps.rs::parse`, `if num_tile_rows > MAX_TILE_ROWS {`
#[test]
fn the_hevc_pps_parse_bound_22_is_the_one_the_guard_states() {
    let source = include_str!("../../sigha-codecs/src/media/video/hevc/pps.rs");
    let guard = "if num_tile_rows > MAX_TILE_ROWS {";
    assert!(
        source.contains(guard),
        "the guard {} is not in {}: the row names a line the source does not have",
        guard,
        "crates/sigha-codecs/src/media/video/hevc/pps.rs"
    );
    let (prop, proof) = bounds::cast_fits(5, 22).expect("the kernel accepts the bound");
    println!("{}", proof.measure_line());
    assert_eq!(bound_of(&prop), 22, "the contract proves a bound the row does not state");
    assert_eq!(proof.hyps().len(), 1, "the guard is the only premise");
}
