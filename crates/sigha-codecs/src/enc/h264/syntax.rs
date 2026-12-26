use super::bits::Rbsp;

/// How many bits the slice header carries `frame_num` and `pic_order_cnt_lsb`
/// in, as the SPS declares them.
///
/// The SPS states both widths as "minus four" and the slice header then carries
/// the fields in that many bits. Written as `w.ue(0)` in the SPS and `w.put(_,
/// 4)` in the slice, that was one fact in two places: a slice written with a
/// width its own SPS does not declare decodes every field after it from the
/// wrong bit, and nothing in the file says so.
/// Whether the picture is one frame rather than a pair of fields.
///
/// This encoder codes progressive frames and has no field mode, so the answer
/// is `true` by construction - and it is not a free choice: a decoder reads
/// this flag to know whether the picture is a frame, and `sps::parse` refuses a
/// stream that says otherwise, by name, rather than decoding fields as if they
/// were a frame.
const FRAME_MBS_ONLY: bool = true;

/// Whether a 4x4 block's motion vector is used directly by its neighbours.
///
/// Written because the syntax has the field; the decoder stores it and builds
/// nothing on it yet, so this is a value the stream carries and not a fact two
/// sides share.
const DIRECT_8X8_INFERENCE: bool = true;

const LOG2_MAX_FRAME_NUM_MINUS4: u32 = 0;
const LOG2_MAX_PIC_ORDER_CNT_LSB_MINUS4: u32 = 0;
const FRAME_NUM_BITS: u32 = 4 + LOG2_MAX_FRAME_NUM_MINUS4;
const PIC_ORDER_CNT_LSB_BITS: u32 = 4 + LOG2_MAX_PIC_ORDER_CNT_LSB_MINUS4;

pub struct Params {
    pub width: usize,
    pub height: usize,
    pub width_mbs: usize,
    pub height_mbs: usize,
}

const LEVELS: &[(u8, u64, u64)] = &[
    (10, 99, 1_485),
    (11, 396, 3_000),
    (12, 396, 6_000),
    (13, 396, 11_880),
    (20, 396, 11_880),
    (21, 792, 19_800),
    (22, 1_620, 20_250),
    (30, 1_620, 40_500),
    (31, 3_600, 108_000),
    (32, 5_120, 216_000),
    (40, 8_192, 245_760),
    (41, 8_192, 245_760),
    (42, 8_704, 522_240),
    (50, 22_080, 589_824),
    (51, 36_864, 983_040),
];

pub fn level_for(width_mbs: usize, height_mbs: usize, fps: u32) -> Option<u8> {
    let frame_mbs = (width_mbs * height_mbs) as u64;
    let per_second = frame_mbs * fps as u64;
    LEVELS
        .iter()
        .find(|&&(_, fs, mbps)| frame_mbs <= fs && per_second <= mbps)
        .map(|&(idc, _, _)| idc)
}

pub fn sps(p: &Params, level_idc: u8, num_ref_frames: u32) -> Vec<u8> {
    let mut w = Rbsp::new();
    w.put(66, 8);

    w.put(0xC0, 8);
    w.put(level_idc as u64, 8);
    w.ue(0);

    w.ue(LOG2_MAX_FRAME_NUM_MINUS4);
    w.ue(0);
    w.ue(LOG2_MAX_PIC_ORDER_CNT_LSB_MINUS4);
    w.ue(num_ref_frames);
    w.flag(false);
    w.ue((p.width_mbs - 1) as u32);
    w.ue((p.height_mbs - 1) as u32);
    w.flag(FRAME_MBS_ONLY);
    w.flag(DIRECT_8X8_INFERENCE);

    let crop_right = (p.width_mbs * 16 - p.width) / 2;
    let crop_bottom = (p.height_mbs * 16 - p.height) / 2;
    let cropped = crop_right > 0 || crop_bottom > 0;
    w.flag(cropped);
    if cropped {
        w.ue(0);
        w.ue(crop_right as u32);
        w.ue(0);
        w.ue(crop_bottom as u32);
    }
    w.flag(false);
    super::bits::nal(3, 7, &w.finish())
}

pub fn pps() -> Vec<u8> {
    let mut w = Rbsp::new();
    w.ue(0);
    w.ue(0);
    w.flag(false);
    w.flag(false);
    w.ue(0);
    w.ue(0);
    w.ue(0);
    w.flag(false);
    w.put(0, 2);
    w.se(0);
    w.se(0);
    w.se(0);
    w.flag(true);
    w.flag(false);
    w.flag(false);
    super::bits::nal(3, 8, &w.finish())
}

pub fn slice_header(w: &mut Rbsp, qp: i32, deblock: bool, idr_pic_id: u32, first_mb: u32) {
    w.ue(first_mb);
    // Every slice in this picture is an I slice, which is what the fifth of the
    // code says.
    w.ue(crate::media::video::h264::slice::slice_type_code(
        crate::media::video::h264::slice::SliceType::I,
        true,
    ));
    w.ue(0);
    w.put(0, FRAME_NUM_BITS);
    w.ue(idr_pic_id);
    w.put(0, PIC_ORDER_CNT_LSB_BITS);

    w.flag(false);
    w.flag(false);
    w.se(qp - 26);
    if deblock {
        w.ue(0);
        w.se(0);
        w.se(0);
    } else {
        w.ue(1);
    }
}

pub fn p_slice_header(
    w: &mut Rbsp,
    qp: i32,
    deblock: bool,
    frame_num: u32,
    poc_lsb: u32,
    first_mb: u32,
) {
    w.ue(first_mb);
    // A P slice, and the picture's slices are not all of one type.
    w.ue(crate::media::video::h264::slice::slice_type_code(
        crate::media::video::h264::slice::SliceType::P,
        false,
    ));
    w.ue(0);
    w.put(frame_num as u64, FRAME_NUM_BITS);

    w.put(poc_lsb as u64, PIC_ORDER_CNT_LSB_BITS);
    w.flag(false);
    w.flag(false);
    w.flag(false);
    w.se(qp - 26);
    if deblock {
        w.ue(0);
        w.se(0);
        w.se(0);
    } else {
        w.ue(1);
    }
}
