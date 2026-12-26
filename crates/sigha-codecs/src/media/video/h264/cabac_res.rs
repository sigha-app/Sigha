use super::cabac::{Cabac, Ctx};
use super::cabac_init::init_contexts;
use super::nal::Rbsp;
use super::pps::Pps;
use super::slice::SliceHeader;
use super::sps::Sps;
use crate::media::util::{err, Result};

const CBF_OFF: usize = 85;
const SIG_OFF: usize = 105;
const LAST_OFF: usize = 166;
const ABS_OFF: usize = 227;

const CBF_CAT: [usize; 5] = [0, 4, 8, 12, 16];
const SIG_CAT: [usize; 5] = [0, 15, 29, 44, 47];
const LAST_CAT: [usize; 5] = [0, 15, 29, 44, 47];
const ABS_CAT: [usize; 5] = [0, 10, 20, 30, 39];

// Development instrumentation for comparing this reader against the reference
// decoder's slice trace. Nothing here is read from the environment: the harness
// constructs it and passes it in, and the default is silent, so a released
// binary carries no switch that can change what it decodes.
#[derive(Clone, Copy, Debug, Default)]
pub struct Tuning {
    pub trace: bool,
    pub record: bool,
    pub mb_bits: bool,
    pub mb: bool,
    pub dc: bool,
    pub j: u32,
    pub inc0: bool,
    pub force_b0: Option<u32>,
    pub force_b2: Option<u32>,
    pub extra: u32,
    pub nochroma: bool,
    pub skip: u32,
    pub postj: u32,
    pub cbfd: i32,
    pub ignore_last: bool,
}

/// One bin as this decoder read it: the context state it was read against and
/// the arithmetic state after renormalisation. Recording them is what lets a
/// check compare a decode against a trace taken from another decoder, where
/// printing them and diffing text is the only alternative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bin {
    pub bypass: bool,
    pub state: u8,
    pub mps: u8,
    pub range: u16,
    pub offset: u16,
}

/// 9.3.2.7: mb_qp_delta's prefix is a truncated unary run whose limit is
/// 2 * max_qp, not a small fixed count. A delta of -7 is fourteen 1s followed
/// by the 0 that ends the run, so any limit below 2 * 51 refuses a legal
/// stream: the loop gives up on the fourteen 1s without ever reading the 0
/// that would have closed it. The tree is 8-bit luma, so max_qp is 51.
pub const MAX_QP: usize = 51;

/// The truncated unary run `mb_qp_delta` may take: two bins per step of the
/// delta, over the whole range the quantiser parameter has.
pub const MAX_QP_DELTA_BINS: usize = 2 * MAX_QP;

pub const CAT_LUMA_DC: usize = 0;
pub const CAT_LUMA_AC: usize = 1;
pub const CAT_LUMA_4X4: usize = 2;
pub const CAT_CHROMA_DC: usize = 3;
pub const CAT_CHROMA_AC: usize = 4;

pub const KIND_INTRA_16X16: u8 = 0;
pub const KIND_INTRA_NXN: u8 = 1;
pub const KIND_INTER: u8 = 2;
pub const KIND_SKIP: u8 = 3;

#[derive(Clone, Copy)]
pub struct MbState {
    pub kind: Option<u8>,
    // The intra 4x4 prediction mode of each of the sixteen luma blocks, which
    // is what the context of the next block's prev_intra4x4_pred_mode_flag is
    // derived from. 255 means the block has not been read.
    pub pred4x4: [u8; 16],
    pub luma_cbp: u32,
    pub chroma_cbp: u32,
    pub chroma_pred: u32,
    pub qp_delta: i32,
    pub dc: [bool; 3],
    pub mvdx: [u32; 16],
    pub mvdy: [u32; 16],
    /// The absolute motion vector difference this macroblock carries at each
    /// of its sixteen luma 4x4 cells, by component. The context of the next
    /// macroblock's difference is derived from the neighbour's difference at
    /// the cell that touches it, so the value has to be kept per cell: a
    /// macroblock split into two partitions has no single difference to hand
    /// to a neighbour that touches only one of them.
    pub mvd_abs: [[u32; 16]; 2],
}

pub fn zero_mb() -> MbState {
    MbState {
        kind: None,
        pred4x4: [255; 16],
        luma_cbp: 0,
        chroma_cbp: 0,
        chroma_pred: 0,
        qp_delta: 0,
        dc: [false; 3],
        mvdx: [0; 16],
        mvdy: [0; 16],
        mvd_abs: [[0; 16]; 2],
    }
}

/// 9.3.3.2.4: ctxIdx 276 is the terminate bin, shared by end_of_slice_flag and
/// the I_PCM bin of mb_type, and it is decoded by DecodeTerminate with no
/// context state at all. The standard's initialisation tables stop at 275 and
/// start again at 277, so it gives 276 no m and n for any slice type; the
/// pStateIdx 63 / valMPS 0 state its note names belongs to an implementation
/// that routes the bin through DecodeDecision instead. This build calls
/// terminate() on every path, so a decision asked for at 276 means the walk has
/// gone wrong, and handing back a state would hand back a picture with it.
pub const TERMINATE_CTX: usize = 276;

/// Refuses a decision read at a context no slice type initialises. Every path
/// passes through it, so the refusal cannot be written on one path and forgotten
/// on the others.
pub fn check_decision_ctx(ctx_idx: usize) -> Result<()> {
    if ctx_idx == TERMINATE_CTX {
        return err(
            "h264 cabac: ctxIdx 276 is the terminate bin (end_of_slice_flag and the I_PCM bin of mb_type); 9.3.3.2.4 decodes it without a context and the standard gives it no initialisation for any slice type, so this build refuses to read it as a decision",
        );
    }
    Ok(())
}

pub struct Reader<'a> {
    eng: Cabac<'a>,
    pub tuning: Tuning,
    ctx: [Ctx; 1024],
    pub width_mbs: usize,
    pub height_mbs: usize,
    pub mbs: Vec<MbState>,
    luma_cbf: Vec<Option<bool>>,
    cb_cbf: Vec<Option<bool>>,
    cr_cbf: Vec<Option<bool>>,
    bins: Vec<Bin>,
}

impl<'a> Reader<'a> {
    pub fn new(rbsp: Rbsp<'a>, sps: &Sps, pps: &Pps, header: &SliceHeader) -> Result<Reader<'a>> {
        let qp = pps.pic_init_qp + header.slice_qp_delta;
        let ctx = init_contexts(qp, header.cabac_init_idc, header.slice_type.is_intra())?;
        let width_mbs = sps.pic_width_in_mbs;
        let height_mbs = sps.pic_height_in_map_units;
        if width_mbs == 0 || height_mbs == 0 {
            return err("h264 cabac: this picture has no macroblocks");
        }
        let eng = Cabac::new(rbsp)?;
        Ok(Reader {
            eng,
            tuning: Tuning::default(),
            ctx,
            width_mbs,
            height_mbs,
            mbs: vec![zero_mb(); width_mbs * height_mbs],
            luma_cbf: vec![None; width_mbs * 4 * height_mbs * 4],
            cb_cbf: vec![None; width_mbs * 2 * height_mbs * 2],
            cr_cbf: vec![None; width_mbs * 2 * height_mbs * 2],
            bins: Vec::new(),
        })
    }

    /// The macroblock at these coordinates if it has been decoded. The grid is
    /// allocated for the whole picture, so a neighbour that belongs to another
    /// slice or has not been reached yet is present and empty, and reading it
    /// as decoded is how an unavailable neighbour came to be treated as an
    /// uncoded one.
    fn decoded(&self, x: usize, y: usize) -> Option<&MbState> {
        self.mb_at(x, y).filter(|m| m.kind.is_some())
    }

    pub fn bins(&self) -> &[Bin] {
        &self.bins
    }

    pub fn decision(&mut self, ctx_idx: usize) -> Result<u32> {
        check_decision_ctx(ctx_idx)?;
        let mut c = self.ctx[ctx_idx];
        let before = (c.state, c.mps);
        let bin = self.eng.decision(&mut c)?;
        self.ctx[ctx_idx] = c;
        if self.tuning.trace {
            let (offset, range) = self.eng.state();
            eprintln!(
                "  ctx {ctx_idx} state {:?} range {} offset {} -> bin {bin}",
                before, range, offset
            );
        }
        if self.tuning.record {
            let (offset, range) = self.eng.state();
            self.bins.push(Bin {
                bypass: false,
                state: before.0,
                mps: before.1,
                range: u16::try_from(range).map_err(|_| {
                    crate::media::util::MediaError("h264: CABAC range wider than 16 bits".into())
                })?,
                offset: u16::try_from(offset).map_err(|_| {
                    crate::media::util::MediaError("h264: CABAC offset wider than 16 bits".into())
                })?,
            });
        }
        Ok(bin)
    }

    pub fn bypass(&mut self) -> Result<u32> {
        let (offset, range) = self.eng.state();
        let bit = self.eng.tell();
        let bin = self.eng.bypass()?;
        if self.tuning.trace {
            let (o1, r1) = self.eng.state();
            eprintln!("  BYP bit {bit} range {range} offset {offset} -> {r1}/{o1} bin {bin}");
        }
        if self.tuning.record {
            let (o1, r1) = self.eng.state();
            self.bins.push(Bin {
                bypass: true,
                state: 0,
                mps: 0,
                range: u16::try_from(r1).map_err(|_| {
                    crate::media::util::MediaError("h264: CABAC range wider than 16 bits".into())
                })?,
                offset: u16::try_from(o1).map_err(|_| {
                    crate::media::util::MediaError("h264: CABAC offset wider than 16 bits".into())
                })?,
            });
        }
        Ok(bin)
    }

    pub fn terminate(&mut self) -> Result<bool> {
        let (o0, r0) = self.eng.state();
        let b = self.eng.terminate()?;
        if self.tuning.trace {
            let (o1, r1) = self.eng.state();
            eprintln!("  TERM range {r0} offset {o0} -> bit {} range {r1} offset {o1}", b as u32);
        }
        Ok(b)
    }

    pub fn tell(&self) -> usize {
        self.eng.tell()
    }

    pub fn mb_at(&self, x: usize, y: usize) -> Option<&MbState> {
        self.mbs.get(y * self.width_mbs + x)
    }

    // The neighbour rules for intra 4x4 prediction modes: the block to the left
    // in the same row, or the last block of the row in the macroblock to the
    // left; the block above in the same column, or the last row of the
    // macroblock above. An unavailable neighbour contributes nothing, which is
    // why the first macroblock reads every flag at ctxIdxInc 0 and a macroblock
    // with one neighbour does not.
    pub fn intra4x4_pred_inc(&self, x: usize, y: usize, blk: usize) -> usize {
        let (bx, by) = (blk % 4, blk / 4);
        let left = if bx > 0 {
            self.mb_at(x, y).map(|m| m.pred4x4[blk - 1])
        } else if x > 0 {
            self.mb_at(x - 1, y).map(|m| m.pred4x4[by * 4 + 3])
        } else {
            None
        };
        let top = if by > 0 {
            self.mb_at(x, y).map(|m| m.pred4x4[blk - 4])
        } else if y > 0 {
            self.mb_at(x, y - 1).map(|m| m.pred4x4[12 + bx])
        } else {
            None
        };
        let mut inc = 0usize;
        if let Some(v) = left
            && v != 255 && v != 2 {
                inc += 1;
            }
        if let Some(v) = top
            && v != 255 && v != 2 {
                inc += 1;
            }
        inc
    }

    pub fn intra4x4_neighbours(&self, x: usize, y: usize, blk: usize) -> (Option<u8>, Option<u8>) {
        // 6.4.3: a luma 4x4 block is numbered by its 8x8 group and then by its
        // place inside that group, so blk - 1 is the block to the left only
        // when the block sits in the right half of its group. The block index
        // of a position inside the macroblock is the group times four plus the
        // place in the group, which is what luma_blk_index undoes.
        let (bx, by) = Self::luma_blk_xy(blk);
        let left = if bx > 0 {
            self.mb_at(x, y).map(|m| m.pred4x4[Self::luma_blk_index(bx - 1, by)])
        } else if x > 0 {
            self.mb_at(x - 1, y).map(|m| m.pred4x4[Self::luma_blk_index(3, by)])
        } else {
            None
        };
        let top = if by > 0 {
            self.mb_at(x, y).map(|m| m.pred4x4[Self::luma_blk_index(bx, by - 1)])
        } else if y > 0 {
            self.mb_at(x, y - 1).map(|m| m.pred4x4[Self::luma_blk_index(bx, 3)])
        } else {
            None
        };
        let clean = |v: Option<u8>| v.filter(|q| *q != 255);
        (clean(left), clean(top))
    }

    /// The number a luma 4x4 block has when it sits at this position inside
    /// its macroblock: group first, place inside the group second.
    fn luma_blk_index(bx: usize, by: usize) -> usize {
        let g = 2 * (by / 2) + (bx / 2);
        let i = 2 * (by % 2) + (bx % 2);
        g * 4 + i
    }

    pub fn set_pred4x4(&mut self, x: usize, y: usize, blk: usize, v: u8) {
        if let Some(m) = self.mbs.get_mut(y * self.width_mbs + x) {
            m.pred4x4[blk] = v;
        }
    }

    // 6.4.3 / 7.3.5.3.3: the luma 4x4 blocks are numbered by 8x8 group, then by
    // position inside that group. blk / 4 is the group, blk % 4 the block within it.
    fn luma_blk_xy(blk: usize) -> (usize, usize) {
        let g = blk / 4;
        let i = blk % 4;
        (2 * (g % 2) + (i % 2), 2 * (g / 2) + (i / 2))
    }

    pub fn set_luma_cbf(&mut self, mbx: usize, mby: usize, blk: usize, v: bool) {
        let (bx, by) = Self::luma_blk_xy(blk);
        self.luma_cbf[(mby * 4 + by) * self.width_mbs * 4 + mbx * 4 + bx] = Some(v);
    }

    pub fn set_chroma_cbf(&mut self, plane: usize, mbx: usize, mby: usize, blk: usize, v: bool) {
        let (bx, by) = (blk % 2, blk / 2);
        let idx = (mby * 2 + by) * self.width_mbs * 2 + mbx * 2 + bx;
        if plane == 0 {
            self.cb_cbf[idx] = Some(v);
        } else {
            self.cr_cbf[idx] = Some(v);
        }
    }

    /// 9.3.3.1.1.9: what the next macroblock reads as condTermFlagN for its own
    /// DC block is this block's coded_block_flag, not "this macroblock has a
    /// chroma residual". chroma_cbp answers the second question and cannot
    /// stand in for the first, so the flag is recorded block by block.
    pub fn set_dc(&mut self, mbx: usize, mby: usize, plane: usize, v: bool) {
        if let Some(m) = self.mbs.get_mut(mby * self.width_mbs + mbx) {
            m.dc[plane] = v;
        }
    }

    /// 9.3.3.1.1.9, the whole rule in one place: condTermFlagN is 1 when the
    /// neighbouring block is not available and this macroblock is Intra, 0 when
    /// it is not available and this macroblock is Inter, and otherwise the
    /// neighbouring block's own coded_block_flag.
    ///
    /// `None` is "there is no neighbour block to read": past the first column or
    /// row of the block grid, or a neighbouring macroblock that is not in the
    /// grid or was not decoded as Intra. A macroblock that is not in the grid
    /// has not been decoded, which is the unavailable case, and it is not the
    /// same as one whose block is not coded.
    ///
    /// This used to be spelled out at every use - four `if mbx == 0`/`if gx == 0`
    /// branches and a `match self.mb_at` inside each of the two block helpers -
    /// so one rule had six copies and could drift between the DC and the block
    /// categories of the same macroblock.
    fn cond_term(neighbour: Option<usize>, intra: bool) -> usize {
        neighbour.unwrap_or(usize::from(intra))
    }

    fn luma_block_cbf(&self, nb: Option<(usize, usize)>, cur: (usize, usize), intra: bool) -> usize {
        let flag = nb.and_then(|(gx, gy)| {
            let available = (gx / 4, gy / 4) == cur || self.decoded(gx / 4, gy / 4).is_some();
            available.then(|| usize::from(self.luma_cbf[gy * self.width_mbs * 4 + gx] == Some(true)))
        });
        Self::cond_term(flag, intra)
    }

    fn chroma_block_cbf(&self, plane: usize, nb: Option<(usize, usize)>, cur: (usize, usize), intra: bool) -> usize {
        let flag = nb.and_then(|(gx, gy)| {
            let available = (gx / 2, gy / 2) == cur || self.decoded(gx / 2, gy / 2).is_some();
            let grid = if plane == 0 { &self.cb_cbf } else { &self.cr_cbf };
            available.then(|| usize::from(grid[gy * self.width_mbs * 2 + gx] == Some(true)))
        });
        Self::cond_term(flag, intra)
    }



    pub fn qp_delta_inc(&self, addr: usize) -> usize {
        if addr == 0 {
            return 0;
        }
        match self.mbs[addr - 1].kind {
            Some(_) if self.mbs[addr - 1].qp_delta != 0 => 1,
            _ => 0,
        }
    }

    pub fn skip_inc(&self, x: usize, y: usize, skip_kind: u8) -> usize {
        let mut inc = 0usize;
        for m in [
            if x > 0 { self.mb_at(x - 1, y) } else { None },
            if y > 0 { self.mb_at(x, y - 1) } else { None },
        ] {
            match m {
                Some(m) if m.kind == Some(skip_kind) => {}
                Some(_) => inc += 1,
                None => {}
            }
        }
        inc
    }

    pub fn mvd_inc(&self, x: usize, y: usize, part: usize, comp: usize) -> usize {
        let pick = |m: &MbState| -> u32 {
            if m.kind == Some(KIND_SKIP) || m.kind.is_none() {
                return 0;
            }
            
            if comp == 0 { m.mvdx[part.min(15)] } else { m.mvdy[part.min(15)] }
        };
        let a = if x > 0 { self.mb_at(x - 1, y).map(pick).unwrap_or(0) } else { 0 };
        let b = if y > 0 { self.mb_at(x, y - 1).map(pick).unwrap_or(0) } else { 0 };
        let sum = a + b;
        if sum < 3 {
            0
        } else if sum > 32 {
            2
        } else {
            1
        }
    }

    // 9.3.3.1.1.9 and Equation 9-19: condTermFlagN is 0 when the neighbour is
    // unavailable in an Inter macroblock or when its transform block is not
    // available, 1 when the neighbour is unavailable in an Intra macroblock or
    // is I_PCM, and otherwise the neighbour's coded_block_flag itself.
    // ctxIdxInc = condTermFlagA + 2*condTermFlagB.
    pub fn cbf_inc(&self, cat: usize, mbx: usize, mby: usize, blk: usize, plane: usize, intra: bool) -> usize {
        let a;
        let b;
        match cat {
            CAT_LUMA_DC => {
                let f = |m: &MbState| -> usize {
                    if m.kind == Some(KIND_INTRA_16X16) && m.dc[0] { 1 } else { 0 }
                };
                a = Self::cond_term(mbx.checked_sub(1).and_then(|x| self.decoded(x, mby)).map(f), intra);
                b = Self::cond_term(mby.checked_sub(1).and_then(|y| self.decoded(mbx, y)).map(f), intra);
            }
            CAT_CHROMA_DC => {
                let f = |m: &MbState| -> usize {
                    if m.chroma_cbp != 0 && m.dc[1 + plane] { 1 } else { 0 }
                };
                a = Self::cond_term(mbx.checked_sub(1).and_then(|x| self.decoded(x, mby)).map(f), intra);
                b = Self::cond_term(mby.checked_sub(1).and_then(|y| self.decoded(mbx, y)).map(f), intra);
            }
            CAT_LUMA_AC | CAT_LUMA_4X4 => {
                let (bx, by) = Self::luma_blk_xy(blk);
                let (gx, gy) = (mbx * 4 + bx, mby * 4 + by);
                a = self.luma_block_cbf(gx.checked_sub(1).map(|x| (x, gy)), (mbx, mby), intra);
                b = self.luma_block_cbf(gy.checked_sub(1).map(|y| (gx, y)), (mbx, mby), intra);
                if self.tuning.dc {
                    eprintln!("  nbr blk {blk} at ({bx},{by}) left ({},{}) {a} top ({},{}) {b}", gx as isize - 1, gy, gx, gy as isize - 1);
                }
            }
            _ => {
                let (bx, by) = (blk % 2, blk / 2);
                let (gx, gy) = (mbx * 2 + bx, mby * 2 + by);
                a = self.chroma_block_cbf(plane, gx.checked_sub(1).map(|x| (x, gy)), (mbx, mby), intra);
                b = self.chroma_block_cbf(plane, gy.checked_sub(1).map(|y| (gx, y)), (mbx, mby), intra);
            }
        }
        a + 2 * b
    }

    pub fn residual_block(
        &mut self,
        cat: usize,
        start: usize,
        end: usize,
        max: usize,
        cbf_inc: usize,
    ) -> Result<(Vec<i32>, bool)> {
        let mut coeff = vec![0i32; max.max(end + 1)];
        let skip: u32 = self.tuning.skip;
        let coded = if max != 64 {
            if skip & 2 != 0 {
                true
            } else {
                let d: i32 = self.tuning.cbfd;
                let base = i32::try_from(CBF_OFF + CBF_CAT[cat] + cbf_inc).map_err(|_| {
                    crate::media::util::MediaError("h264: cbf context index wider than i32".into())
                })?;
                let idx = base + if cat == CAT_LUMA_AC { d } else { 0 };
                let idx = idx as usize;
                let v = self.decision(idx)?;
                if self.tuning.dc {
                    eprintln!("  cbf cat {cat} ctx {idx} -> {v}");
                }
                v == 1
            }
        } else {
            true
        };
        if !coded {
            return Ok((coeff, false));
        }
        let mut sig = vec![false; coeff.len()];
        let mut num_coeff = end + 1;
        let mut i = start;
        loop {
            let ctx = if cat == CAT_CHROMA_DC {
                SIG_OFF + SIG_CAT[cat] + core::cmp::min(i, 2)
            } else {
                SIG_OFF + SIG_CAT[cat] + i
            };
            let s = self.decision(ctx)? == 1;
            sig[i] = s;
            if s {
                let lctx = if cat == CAT_CHROMA_DC {
                    LAST_OFF + LAST_CAT[cat] + core::cmp::min(i, 2)
                } else {
                    LAST_OFF + LAST_CAT[cat] + i
                };
                let last_bin = self.decision(lctx)?;
                if last_bin == 1 && !self.tuning.ignore_last {
                    num_coeff = i + 1;
                }
            }
            i += 1;
            if i >= num_coeff.wrapping_sub(1) {
                break;
            }
            if i >= sig.len() {
                return err("h264 cabac: a residual block ran past its last coefficient");
            }
        }
        if self.tuning.dc {
            eprintln!("  cat {cat} block: num_coeff {num_coeff}, sig {:?}", &sig[..num_coeff.min(sig.len())]);
        }
        let mut gt1 = 0u32;
        let mut eq1 = 0u32;
        let last = num_coeff - 1;
        if last < sig.len() {
            let level = self.coeff_level(cat, gt1, eq1)?;
            if level != 0 {
                gt1 += 1;
            } else {
                eq1 += 1;
            }
            let sign = self.bypass()?;
            coeff[last] = (level as i32 + 1) * (1 - 2 * sign as i32);
        }
        let mut i = num_coeff as i64 - 2;
        while i >= 0 {
            // The loop condition keeps `i` at zero or above.
            let iu = usize::try_from(i)
                .map_err(|_| crate::media::util::MediaError("h264: coefficient index is negative".into()))?;
            if sig.get(iu).copied().unwrap_or(false) {
                let level = self.coeff_level(cat, gt1, eq1)?;
                if level != 0 {
                    gt1 += 1;
                } else {
                    eq1 += 1;
                }
                let sign = self.bypass()?;
                coeff[iu] = (level as i32 + 1) * (1 - 2 * sign as i32);
            }
            i -= 1;
        }
        if self.tuning.dc && cat == CAT_LUMA_DC {
            eprintln!("  DC block coefficients {:?}", coeff);
        }
        Ok((coeff, true))
    }

    fn coeff_level(&mut self, cat: usize, gt1: u32, eq1: u32) -> Result<u32> {
        let off = ABS_OFF + ABS_CAT[cat];
        let mut value = 0u32;
        let mut i = 0usize;
        let mut bin = 1u32;
        while i < 14 && bin == 1 {
            let inc = if i == 0 {
                if gt1 != 0 {
                    0
                } else {
                    core::cmp::min(4, 1 + eq1)
                }
            } else {
                let cap = if cat == CAT_CHROMA_DC { 3 } else { 4 };
                5 + core::cmp::min(cap, gt1)
            };
            bin = self.decision(off + inc as usize)?;
            if bin == 1 {
                value += 1;
            }
            i += 1;
        }
        if bin == 0 {
            return Ok(value);
        }

        if self.tuning.j > 0 {
            let j: u32 = self.tuning.j;
            for _ in 0..j {
                self.bypass()?;
            }
            return Ok(value);
        }
        let mut suf_s = 0u32;
        let mut k = 0u32;
        loop {
            if self.bypass()? == 1 {
                suf_s = suf_s.wrapping_add(1 << k);
                k += 1;
                if k > 15 {
                    return err("h264 cabac: a coefficient level escaped past 15 suffix bits");
                }
            } else {
                let mut v = 0u32;
                for _ in 0..k {
                    v = (v << 1) | self.bypass()?;
                }
                suf_s = suf_s.wrapping_add(v);
                break;
            }
        }
        value = value.wrapping_add(suf_s);
        Ok(value)
    }
}


/// The context increments and the signed Exp-Golomb read, which the I-slice and
/// the P-slice decoders both asked the reader for.
///
/// Both wrote these four out in full - the coded-block-pattern bins, the
/// quantiser-delta bin, and `se` - against the same reader state. They belong to
/// the reader, which is the only thing they read, so they are written here once.
impl<'a> Reader<'a> {
    pub(crate) fn se(&mut self, inc: usize) -> Result<i32> {
        let mut value = 0u32;
        let mut i = 0usize;
        while i < super::cabac_res::MAX_QP_DELTA_BINS && self.decision(60 + if i == 0 { inc } else if i == 1 { 2 } else { 3 })? == 1 {
            value += 1;
            i += 1;
        }
        if i >= super::cabac_res::MAX_QP_DELTA_BINS {
            return err("h264 cabac: mb_qp_delta ran past 102 prefix bins");
        }
        let mapped = value;
        Ok(if mapped.is_multiple_of(2) { -((mapped / 2) as i32) } else { (mapped / 2) as i32 + 1 })
    }

    /// Table 9-34, in one place: coded_block_pattern, luma then chroma.
    ///
    /// The luma suffix is four context-coded bins, and the context of each one
    /// depends on the bins already read, so the running value is shifted left as
    /// each bit arrives. The chroma suffix is two bins, and the second sits four
    /// contexts higher (Equation 9-11) - reading it as a bypass bin costs a bin
    /// and desynchronises everything after it.
    ///
    /// This was written out three times - once on the Intra path, once on the
    /// Intra_4x4 branch of the P path, once on its Inter branch. What it returns
    /// decides how many residual blocks are read next, so a copy that drifted
    /// would not produce a wrong sample, it would leave the arithmetic decoder
    /// at a position the encoder never wrote.
    pub(crate) fn coded_block_pattern(&mut self, mbx: usize, mby: usize) -> Result<(u32, u32)> {
        let mut luma = 0u32;
        let mut decoded = 0u32;
        for bin in 0..4 {
            let inc = self.cbp_luma_inc(mbx, mby, bin, decoded);
            let bit = self.decision(73 + inc)?;
            if bit == 1 {
                luma |= 1 << bin;
            }
            decoded = (decoded << 1) | bit;
        }
        let chroma = if self.decision(77 + self.cbp_chroma_inc(mbx, mby, 0))? == 1 {
            1 + self.decision(77 + 4 + self.cbp_chroma_inc(mbx, mby, 1))?
        } else {
            0
        };
        Ok((luma, chroma))
    }

    pub(crate) fn cbp_luma_inc(&self, x: usize, y: usize, bin: usize, decoded: u32) -> usize {
        let (bx, by) = (bin % 2, bin / 2);
        let flag = |codes: Option<bool>| usize::from(codes == Some(false));
        let a = if bx == 1 {
            Some(decoded & 1 != 0)
        } else if x > 0 {
            self
                .mb_at(x - 1, y)
                .filter(|m| m.kind.is_some())
                .map(|m| (m.luma_cbp >> (by * 2 + 1)) & 1 != 0)
        } else {
            None
        };
        let b = if by == 1 {
            Some((decoded >> 1) & 1 != 0)
        } else if y > 0 {
            self
                .mb_at(x, y - 1)
                .filter(|m| m.kind.is_some())
                .map(|m| (m.luma_cbp >> (2 + bx)) & 1 != 0)
        } else {
            None
        };
        flag(a) + 2 * flag(b)
    }

    pub(crate) fn cbp_chroma_inc(&self, x: usize, y: usize, bin: usize) -> usize {
        let flag = |m: Option<&super::cabac_res::MbState>| -> usize {
            match m {
                Some(m) if m.kind.is_some() => {
                    let hit = if bin == 0 { m.chroma_cbp != 0 } else { m.chroma_cbp == 2 };
                    usize::from(hit)
                }
                _ => 0,
            }
        };
        let a = if x > 0 { self.mb_at(x - 1, y) } else { None };
        let b = if y > 0 { self.mb_at(x, y - 1) } else { None };
        flag(a) + 2 * flag(b)
    }
}

/// The sixteen Intra_4x4 prediction modes of one macroblock, Table 9-24 and
/// Equation 8-41.
///
/// `prev_intra4x4_pred_mode_flag` takes its context from whether the
/// neighbouring blocks' modes are DC, so the modes have to be kept as they are
/// read: reading every flag at one fixed context is right only for the first
/// macroblock, where no neighbour exists. Both slice decoders read these - the
/// I-slice one inline, the P-slice one through a function of its own - and a
/// mode assembled differently on one of them still stays in sync and predicts
/// from the wrong direction.
impl<'a> Reader<'a> {
    pub(crate) fn intra4x4_modes(&mut self, mbx: usize, mby: usize) -> Result<[u8; 16]> {
        let mut modes = [255u8; 16];
        for (blk, m) in modes.iter_mut().enumerate() {
            let (left, top) = self.intra4x4_neighbours(mbx, mby, blk);
            // Equation 8-39: the prediction is the smaller of the two neighbour
            // modes, and DC when either neighbour is missing. This has to agree
            // with reconstruct::predicted_mode to the letter: the three bits
            // below are only a mode once the reader and the reconstruction
            // subtract the same prediction.
            let pred = match (left, top) {
                (Some(a), Some(b)) => a.min(b),
                _ => 2,
            };
            // prev_intra4x4_pred_mode_flag. A wrong reading here costs three
            // bins and takes the rest of the slice out of step.
            let flag = self.decision(68)?;
            let (mode, raw) = if flag == 1 {
                (pred, 255u8)
            } else {
                // The three bins carry the value least significant first:
                // assembling them the other way round turns a mode into its bit
                // reverse, which stays in sync and silently predicts from the
                // wrong direction.
                let b0 = self.decision(69)?;
                let b1 = self.decision(69)?;
                let b2 = self.decision(69)?;
                // Equation 8-41: the three bits carry the mode with the
                // predicted value removed from the range, so a value at or above
                // the prediction is one higher than the bits say. Three bits, so
                // the value is 0..=7.
                let rem = u8::try_from((b2 << 2) | (b1 << 1) | b0).expect("three bits fit a byte");
                (if rem < pred { rem } else { rem + 1 }, rem)
            };
            self.set_pred4x4(mbx, mby, blk, mode);
            *m = raw;
        }
        Ok(modes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The run is twice the quantiser range, and the range is the 51 an 8-bit
    /// luma picture has: a change to either number has to come here and argue.
    #[test]
    fn the_delta_run_is_twice_the_quantiser_range() {
        assert_eq!(MAX_QP, 51, "the quantiser parameter an 8-bit luma picture has");
        assert_eq!(MAX_QP_DELTA_BINS, 102, "two bins for every step of it");
        assert_eq!(MAX_QP_DELTA_BINS, 2 * MAX_QP, "and the run is derived, not typed");
    }
}
