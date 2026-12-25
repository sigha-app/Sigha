// The H.264 CABAC range tables, Tables 9-44 and 9-45 of ITU-T Rec. H.264. The
// first three rows of RANGE_TAB_LPS were compared by value on 2026-12-10 and
// agree; the remaining rows are cited and not yet compared.

use super::nal::Rbsp;
use crate::media::util::{err, Result};

pub static RANGE_TAB_LPS: [[u8; 4]; 64] = [
    [128, 176, 208, 240],
    [128, 167, 197, 227],
    [128, 158, 187, 216],
    [123, 150, 178, 205],
    [116, 142, 169, 195],
    [111, 135, 160, 185],
    [105, 128, 152, 175],
    [100, 122, 144, 166],
    [95, 116, 137, 158],
    [90, 110, 130, 150],
    [85, 104, 123, 142],
    [81, 99, 117, 135],
    [77, 94, 111, 128],
    [73, 89, 105, 122],
    [69, 85, 100, 116],
    [66, 80, 95, 110],
    [62, 76, 90, 104],
    [59, 72, 86, 99],
    [56, 69, 81, 94],
    [53, 65, 77, 89],
    [51, 62, 73, 85],
    [48, 59, 69, 80],
    [46, 56, 66, 76],
    [43, 53, 63, 72],
    [41, 50, 59, 69],
    [39, 48, 56, 65],
    [37, 45, 54, 62],
    [35, 43, 51, 59],
    [33, 41, 48, 56],
    [32, 39, 46, 53],
    [30, 37, 43, 50],
    [29, 35, 41, 48],
    [27, 33, 39, 45],
    [26, 31, 37, 43],
    [24, 30, 35, 41],
    [23, 28, 33, 39],
    [22, 27, 32, 37],
    [21, 26, 30, 35],
    [20, 24, 29, 33],
    [19, 23, 27, 31],
    [18, 22, 26, 30],
    [17, 21, 25, 28],
    [16, 20, 23, 27],
    [15, 19, 22, 25],
    [14, 18, 21, 24],
    [14, 17, 20, 23],
    [13, 16, 19, 22],
    [12, 15, 18, 21],
    [12, 14, 17, 20],
    [11, 14, 16, 19],
    [11, 13, 15, 18],
    [10, 12, 15, 17],
    [10, 12, 14, 16],
    [9, 11, 13, 15],
    [9, 11, 12, 14],
    [8, 10, 12, 14],
    [8, 9, 11, 13],
    [7, 9, 11, 12],
    [7, 9, 10, 12],
    [7, 8, 10, 11],
    [6, 8, 9, 11],
    [6, 7, 9, 10],
    [6, 7, 8, 9],
    [2, 2, 2, 2],
];

pub use crate::media::video::cabac_state::{TRANS_IDX_LPS, TRANS_IDX_MPS};

/// One decided bin: where it sits, its state, which context it used, and its offset.
pub type Log = Vec<(usize, u8, u8, u32, u32)>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ctx {
    
    pub state: u8,
    
    pub mps: u8,
}

impl Ctx {
    
    pub fn new(state: u8, mps: u8) -> Ctx {
        Ctx { state, mps }
    }
}

pub struct Cabac<'a> {
    pub log: Option<Log>,
    rbsp: Rbsp<'a>,
    
    range: u32,
    
    offset: u32,
}

impl<'a> Cabac<'a> {
    
    pub fn new(mut rbsp: Rbsp<'a>) -> Result<Cabac<'a>> {
        let offset = rbsp.u(9)?;
        Ok(Cabac { rbsp, range: 510, offset, log: None })
    }

    pub fn tell(&self) -> usize {
        self.rbsp.tell()
    }

    pub fn range(&self) -> u32 {
        self.range
    }

    pub fn offset(&self) -> u32 {
        self.offset
    }

    pub fn state(&self) -> (u32, u32) {
        (self.offset, self.range)
    }

    pub fn log_ctx(&mut self, ctx: &mut Ctx, ctx_idx: usize) -> Result<u32> {
        let bin = self.decision(ctx)?;
        if let Some(ref mut log) = self.log
            && log.len() < 4096 {
                log.push((ctx_idx, ctx.state, ctx.mps, bin, self.offset));
            }
        Ok(bin)
    }

    /// Whether the offset lies in the upper part of the coder's interval.
    ///
    /// The coder splits what it has into two parts: the lower one is
    /// `[0, range)` and the upper one starts where the lower ends, so the offset
    /// is in the upper part exactly when it is at or past the range. What each
    /// caller does with that is its own question - a decision returns the least
    /// probable bin, a bypass returns one, a termination ends the stream, and a
    /// renormalisation refuses an offset that ran past the range it was given -
    /// which is why this is one comparison with four consequences and not four
    /// comparisons.
    fn offset_in_upper_part(&self) -> bool {
        self.offset >= self.range
    }

    pub fn decision(&mut self, ctx: &mut Ctx) -> Result<u32> {
        if ctx.state >= 64 || ctx.mps > 1 {
            return err("h264 cabac: context state out of range");
        }
        let q = ((self.range >> 6) & 3) as usize;
        let lps_range = RANGE_TAB_LPS[ctx.state as usize][q] as u32;
        self.range -= lps_range;
        let bin;
        if self.offset_in_upper_part() {
            
            bin = 1 - ctx.mps as u32;
            self.offset -= self.range;
            if ctx.state == 0 {
                ctx.mps = 1 - ctx.mps;
            }
            ctx.state = TRANS_IDX_LPS[ctx.state as usize];
            self.range = lps_range;
        } else {
            bin = ctx.mps as u32;
            ctx.state = TRANS_IDX_MPS[ctx.state as usize];
        }
        self.renormalise()?;
        Ok(bin)
    }

    pub fn bypass(&mut self) -> Result<u32> {
        self.offset <<= 1;
        self.offset |= self.bit()?;
        let bin = if self.offset_in_upper_part() {
            self.offset -= self.range;
            1
        } else {
            0
        };
        // 9.3.3.2.3: a bypass bin doubles the offset and subtracts the range.
        // It does not renormalise, and the range it leaves behind is the range
        // the next decision starts from.
        Ok(bin)
    }

    pub fn bypass_bits(&mut self, n: u32) -> Result<u32> {
        if n > 32 {
            return err("h264 cabac: bypass read longer than 32 bits");
        }
        let mut v = 0u32;
        for _ in 0..n {
            v = (v << 1) | self.bypass()?;
        }
        Ok(v)
    }

    pub fn terminate(&mut self) -> Result<bool> {
        self.range -= 2;
        if self.offset_in_upper_part() {
            Ok(true)
        } else {
            self.renormalise()?;
            Ok(false)
        }
    }

    fn bit(&mut self) -> Result<u32> {
        self.rbsp.u(1)
    }

    fn renormalise(&mut self) -> Result<()> {
        while self.range < 256 {
            self.range <<= 1;
            self.offset = (self.offset << 1) | self.bit()?;
        }
        if self.offset_in_upper_part() {
            
            return err("h264 cabac: offset ran past the range");
        }
        Ok(())
    }
}
