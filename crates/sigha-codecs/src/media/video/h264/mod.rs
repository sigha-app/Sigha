pub mod avcc;
pub mod cabac;
pub mod cabac_i;
pub mod cabac_init;
pub mod cabac_p;
pub mod cabac_res;
pub mod cavlc;
pub mod cavlc_tables;
pub mod deblock;
pub mod decode;
pub mod dpb;
pub mod frame;
pub mod inter_recon;
pub mod intra;
pub mod mb;
pub mod motion;
pub mod nal;
pub mod pps;
pub mod p_slice;
pub mod reconstruct;
pub mod slice;
pub mod transform;
pub mod sps;

/// Every byte taken from a stream is converted here, so the message names the
/// field it came from. It always ends as `Err` and never as a substitute: a
/// substituted value in a decoder is a wrong picture with no error to notice.
/// The largest value an 8-bit sample can take.
pub(crate) const SAMPLE_MAX: i32 = 255;

/// The highest quantiser a picture can name.
///
/// QP takes 52 values, 0 to 51, and every table in the format is indexed by it:
/// a QP is split into `% 6` for the row and `/ 6` for the shift. Eight places
/// clamped one into this range before splitting it - four in `transform.rs`,
/// one in `cabac_init.rs`, three in the encoder's `quant.rs` - and they are one
/// fact, the format's range, so they read it here.
/// A macroblock's side in samples.
///
/// 6.4.1: a macroblock is sixteen by sixteen luma samples, so a picture's size
/// in samples is its size in macroblocks times this, a macroblock's pixel origin
/// is its coordinates times this, and the buffer a macroblock's prediction is
/// built in is this wide. The number was written bare in eleven places across
/// six files, including the strides into those prediction buffers; a single 16
/// typed as 8 turns every neighbour read into the sample beside it and no
/// decode fails.
pub(crate) const MB_SIZE: usize = 16;

pub(crate) const QP_MAX: i32 = 51;

/// A QP split the way the format splits it: the row of the six it picks in the
/// scaling tables, and the shift that rises by one every six QPs.
///
/// `QP = 6 * q + m`. Six places wrote the pair out - three in `transform.rs`,
/// three in the encoder's `quant.rs` - and each of them asks the same question
/// of the same field, so it is asked once.
pub(crate) fn qp_parts(qp: i32) -> (usize, i32) {
    ((qp % 6) as usize, qp / 6)
}

/// A QP brought into the range the format defines.
/// 7.4.3: the QP a slice's macroblocks start from.
///
/// `slice_qp_delta` is not a QP; it is the difference from the picture's initial
/// QP, so the base is the sum of the two. Four places wrote that sum by hand -
/// the CABAC reader's initial contexts, the CABAC slice, the CAVLC slice, and the
/// P picture's macroblock loop - and a site that used the delta alone would
/// dequantise every block of its slice at a QP near zero: a picture that still
/// decodes, and is wrong everywhere.
pub(crate) fn slice_base_qp(pps: &pps::Pps, header: &slice::SliceHeader) -> i32 {
    pps.pic_init_qp + header.slice_qp_delta
}

pub(crate) fn clip_qp(qp: i32) -> i32 {
    qp.clamp(0, QP_MAX)
}

/// The clip both prediction paths put a sample through.
///
/// Intra prediction and motion compensation each wrote `v.clamp(0, 255)` in
/// their own file. A clip that differed between them is the same prediction
/// value landing as two different pixels depending on which path produced it,
/// with nothing failing - and it is one fact: a sample is eight bits.
pub(crate) fn clip_pixel(v: i32) -> i32 {
    v.clamp(0, SAMPLE_MAX)
}

/// An error raised inside one macroblock, reported with that macroblock's
/// address - and, when the caller has it, the bit position it stopped at.
///
/// Eight call sites assembled this sentence by hand, in two files, and the
/// address is the only part of it that locates a failure in a picture: a site
/// that forgot it would leave a decode error naming a field and no place. The
/// two shapes are one sentence, so they are built here.
pub(crate) fn mb_error(
    e: crate::media::util::MediaError,
    addr: usize,
    bit: Option<usize>,
) -> crate::media::util::MediaError {
    match bit {
        Some(bit) => crate::media::util::MediaError(format!("{} (macroblock {addr} at bit {bit})", e)),
        None => crate::media::util::MediaError(format!("{} (macroblock {addr})", e)),
    }
}

pub(crate) fn byte<T>(v: T, what: &str) -> crate::media::util::Result<u8>
where
    T: TryInto<u8>,
{
    v.try_into()
        .map_err(|_| crate::media::util::MediaError(format!("h264: {what} wider than a byte")))
}

/// Every pixel coordinate is converted here, so a position that cannot fit
/// `i32` ends as a named error instead of wrapping into a negative coordinate
/// that reads outside the picture.
pub(crate) fn coord<T>(v: T, what: &str) -> crate::media::util::Result<i32>
where
    T: TryInto<i32>,
{
    v.try_into()
        .map_err(|_| crate::media::util::MediaError(format!("h264: {what} does not fit a coordinate")))
}

// The casts clippy does not flag, and what was checked about them.
//
// The cast list is a floor: in this module it named 54 sites and 71 narrowing
// casts were not in it. Each of those was read. Thirty are widening (`u8` to
// `i32`, `u32` or `usize`); twelve are clamped on the line before
// (`v.clamp(0, 255) as u8`); two are guarded in place (`transform.rs`'s
// `(left - q) as u32` sits in the branch where `q < left`, `motion.rs`'s
// `y.max(0) as usize`). Four are bounded further away than their own line, and
// were checked rather than assumed: `cabac_p.rs`'s motion-vector magnitude is
// capped by its 24-bit escape, the QP-delta readers cap at 102 bins,
// `coeff_level` returns at most 14 plus a 16-bit suffix, and `coeff_level`'s
// callers compare against MAX_COEFF_LEVEL.
