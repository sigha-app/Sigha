pub const F16_MAX: f32 = 65504.0;

pub fn f16_to_f32(h: u16) -> f32 {
    let sign = ((h >> 15) & 1) as u32;
    let exp = ((h >> 10) & 0x1F) as u32;
    let mant = (h & 0x3FF) as u32;

    if exp == 0 {
        
        let v = (mant as f32) * (1.0 / 16_777_216.0);
        return if sign == 1 { -v } else { v };
    }
    if exp == 0x1F {
        
        let bits = (sign << 31) | (0xFF << 23) | (mant << 13);
        return f32::from_bits(bits);
    }
    let bits = (sign << 31) | ((exp + 127 - 15) << 23) | (mant << 13);
    f32::from_bits(bits)
}

#[cfg(sigha_simd)]
#[inline]
#[target_feature(enable = "avx2,fma,f16c")]
/// # Safety
///
/// The caller must have checked that the processor has F16C: the intrinsic below is that
/// instruction, and on a processor without it the call is an invalid opcode.
pub unsafe fn hw(h: u16) -> f32 {
    use std::arch::x86_64::*;
    _mm_cvtss_f32(_mm_cvtph_ps(_mm_cvtsi32_si128(h as i32)))
}

pub fn f16_from_le(b: &[u8]) -> f32 {
    f16_to_f32(u16::from_le_bytes([b[0], b[1]]))
}

pub fn f16_from_f32(x: f32) -> u16 {
    let bits = x.to_bits();
    let sign = ((bits >> 16) & 0x8000) as u16;
    let exp32 = ((bits >> 23) & 0xFF) as i32;
    let mant = bits & 0x007F_FFFF;

    if exp32 == 0xFF {
        
        return sign | 0x7C00 | if mant != 0 { 0x0200 | ((mant >> 13) as u16) } else { 0 };
    }
    let exp16 = exp32 - 127 + 15;
    if exp16 >= 0x1F {
        return sign | 0x7C00; 
    }
    if exp16 <= 0 {
        
        if exp16 < -10 {
            return sign; 
        }
        let m = mant | 0x0080_0000; 
        let shift = (14 - exp16) as u32; 
        let half = 1u32 << (shift - 1);
        let rem = m & ((1u32 << shift) - 1);
        let mut q = m >> shift;
        if rem > half || (rem == half && q & 1 == 1) {
            q += 1; 
        }
        return sign | q as u16;
    }
    
    let mut e = exp16 as u32;
    let mut m = mant >> 13;
    let rem = mant & 0x1FFF;
    if rem > 0x1000 || (rem == 0x1000 && m & 1 == 1) {
        m += 1;
        if m == 0x400 {
            m = 0;
            e += 1;
            if e >= 0x1F {
                return sign | 0x7C00;
            }
        }
    }
    sign | ((e as u16) << 10) | m as u16
}

#[cfg(test)]
mod bounds {
    //! Arithmetic bounds of the f16 conversions, one test per row of the
    //! bounds list.

    use super::*;

    // R6: the quantiser clamps the f16 scale at F16_MAX = 65504 (q4.rs:41), so a
    // weight of any finite magnitude gets a finite scale. Without the `.min`
    // the scale would be inf and every code in the block would decode to inf.
    #[test]
    fn r6_f16_scale_saturates_instead_of_overflowing() {
        assert_eq!(f16_from_f32(1.0e30), 0x7C00, "past the f16 range must be inf");
        let b = crate::ocr::q4::quantize(&[1.0e30f32; 32]);
        assert_eq!(crate::ocr::q4::dequantize(&b)[0], 458_528.0, "7 * 65504");
    }

    // R7: f16_from_f32 flushes anything below 2^-25 to zero. That threshold is
    // the f16 subnormal grid, not the `exp16 < -10` cut at f16.rs:49-51: the
    // subnormal path already returns zero for every exp16 <= -10, so moving
    // that cut changes nothing (measured: -10 to -14 leaves every test green),
    // while moving the shift at f16.rs:56 by one does break this test. A weight
    // block whose largest magnitude is under 7 * 2^-25 = 2.086e-7 gets a scale
    // of 0 and decodes as all zeros with no warning.
    #[test]
    fn r7_f16_underflow_makes_a_block_silently_zero() {
        assert_eq!(f16_from_f32(2f32.powi(-26)), 0);
        assert_eq!(f16_from_f32(2f32.powi(-25)), 0);
        assert_eq!(f16_to_f32(f16_from_f32(2f32.powi(-24))), 2f32.powi(-24));
        let b = crate::ocr::q4::quantize(&[1.0e-8f32; 32]);
        assert_eq!(b[0].scale, 0);
        assert_eq!(crate::ocr::q4::dequantize(&b), vec![0.0f32; 32]);
    }
}
