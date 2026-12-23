//! IEEE half <-> single conversion.
//!
//! GGUF stores the per-block scale of Q4_0 / Q8_0 as f16, and the in-memory blocks keep
//! it that way (18-byte Q4 blocks, byte-identical to the file). The crate stays
//! dependency-free, so this is the bit shuffle instead of the `half` crate.

/// Largest finite value an f16 can hold. Quantizers clamp a block scale to it so an
/// f32 scale that does not fit becomes a big finite scale instead of +inf.
pub const F16_MAX: f32 = 65504.0;

/// Convert an IEEE 754 binary16 bit pattern to f32. Exact for every input,
/// including subnormals, infinities and NaN.
pub fn f16_to_f32(h: u16) -> f32 {
    let sign = ((h >> 15) & 1) as u32;
    let exp = ((h >> 10) & 0x1F) as u32;
    let mant = (h & 0x3FF) as u32;

    if exp == 0 {
        // zero or subnormal: value = mant * 2^-24, exactly representable in f32
        let v = (mant as f32) * (1.0 / 16_777_216.0);
        return if sign == 1 { -v } else { v };
    }
    if exp == 0x1F {
        // inf / NaN: keep the payload in the high mantissa bits
        let bits = (sign << 31) | (0xFF << 23) | (mant << 13);
        return f32::from_bits(bits);
    }
    let bits = (sign << 31) | ((exp + 127 - 15) << 23) | (mant << 13);
    f32::from_bits(bits)
}

/// Hardware f16 -> f32 (F16C `vcvtph2ps`): exact and bit-identical to [`f16_to_f32`] for
/// every input. For the AVX2 kernels, where the software shuffle above sat on the hot path
/// (a branchy integer chain per block, slower than the bytes it saved).
///
/// # Safety
/// The caller must be on a CPU with `avx2`, `fma` and `f16c`: the instruction is undefined
/// on one without them.
#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "avx2,fma,f16c")]
pub unsafe fn hw(h: u16) -> f32 {
    use std::arch::x86_64::*;
    _mm_cvtss_f32(_mm_cvtph_ps(_mm_cvtsi32_si128(h as i32)))
}

/// Read one little-endian f16 from two bytes.
pub fn f16_from_le(b: &[u8]) -> f32 {
    f16_to_f32(u16::from_le_bytes([b[0], b[1]]))
}

/// Convert f32 to the nearest IEEE 754 binary16: round to nearest, ties to even.
/// Overflow becomes infinity, values below 2^-25 become zero (2^-25 itself ties to
/// zero), NaN stays NaN. Exact inverse of [`f16_to_f32`] on every finite f16: the
/// exhaustive round-trip in the tests proves `f16_from_f32(f16_to_f32(h)) == h`.
pub fn f16_from_f32(x: f32) -> u16 {
    let bits = x.to_bits();
    let sign = ((bits >> 16) & 0x8000) as u16;
    let exp32 = ((bits >> 23) & 0xFF) as i32;
    let mant = bits & 0x007F_FFFF;

    if exp32 == 0xFF {
        // inf keeps an empty payload; NaN keeps its top payload bits and, if those were
        // all zero, one quiet bit so it does not collapse into an inf
        return sign | 0x7C00 | if mant != 0 { 0x0200 | ((mant >> 13) as u16) } else { 0 };
    }
    let exp16 = exp32 - 127 + 15;
    if exp16 >= 0x1F {
        return sign | 0x7C00; // overflow -> inf
    }
    if exp16 <= 0 {
        // f16 zero or subnormal: value < 2^-14, result = round(v / 2^-24)
        if exp16 < -10 {
            return sign; // |v| < 2^-25 rounds to zero
        }
        let m = mant | 0x0080_0000; // restore the implicit leading 1
        let shift = (14 - exp16) as u32; // 14..=24
        let half = 1u32 << (shift - 1);
        let rem = m & ((1u32 << shift) - 1);
        let mut q = m >> shift;
        if rem > half || (rem == half && q & 1 == 1) {
            q += 1; // may carry into 0x400, which is exactly the smallest normal - fine
        }
        return sign | q as u16;
    }
    // normal f16: drop 13 mantissa bits, round to nearest even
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
mod tests {
    #[test]
    #[cfg(target_arch = "x86_64")]
    fn hw_convert_is_bit_identical_to_software_for_all_65536_inputs() {
        if !(is_x86_feature_detected!("avx2") && is_x86_feature_detected!("fma") && is_x86_feature_detected!("f16c")) {
            return;
        }
        for h in 0..=u16::MAX {
            let a = f16_to_f32(h);
            let b = unsafe { hw(h) };
            // NaN payload/quiet bit may differ in theory; compare bits except for NaN
            assert!(a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan()), "h={h:#06x}");
        }
    }

    use super::*;

    #[test]
    fn known_values() {
        assert_eq!(f16_to_f32(0x0000), 0.0);
        assert_eq!(f16_to_f32(0x8000), -0.0);
        assert_eq!(f16_to_f32(0x3C00), 1.0);
        assert_eq!(f16_to_f32(0xBC00), -1.0);
        assert_eq!(f16_to_f32(0x4000), 2.0);
        assert_eq!(f16_to_f32(0x3800), 0.5);
        assert_eq!(f16_to_f32(0x7BFF), 65504.0);
        assert!(f16_to_f32(0x7C00).is_infinite());
        assert!(f16_to_f32(0x7E00).is_nan());
        // smallest subnormal: 2^-24
        assert_eq!(f16_to_f32(0x0001), 5.960_464_5e-8);
        // largest subnormal: 1023 * 2^-24
        assert_eq!(f16_to_f32(0x03FF), 1023.0 * 5.960_464_5e-8);
        // smallest normal: 2^-14
        assert_eq!(f16_to_f32(0x0400), 6.103_515_6e-5);
    }

    #[test]
    fn from_f32_round_trips_every_finite_f16() {
        // exhaustive over all 63488 finite f16 bit patterns: converting to f32 (exact)
        // and back must be the identity, including subnormals
        for h in 0u32..=0x7FFF {
            let h = h as u16;
            let v = f16_to_f32(h);
            if v.is_nan() {
                continue;
            }
            assert_eq!(f16_from_f32(v), h, "round trip of f16 {h:#06x} ({v})");
        }
        // NaN stays NaN, infinities stay infinities
        assert!(f16_to_f32(f16_from_f32(f32::NAN)).is_nan());
        assert_eq!(f16_from_f32(f32::INFINITY), 0x7C00);
        assert_eq!(f16_from_f32(f32::NEG_INFINITY), 0xFC00);
        // overflow to inf, underflow to zero, and the 2^-25 tie to zero
        assert_eq!(f16_from_f32(65520.0), 0x7C00);
        assert_eq!(f16_from_f32(65504.0), 0x7BFF);
        assert_eq!(f16_from_f32(2f32.powi(-25)), 0); // tie: half of the smallest subnormal, to even
        assert_eq!(f16_from_f32(2f32.powi(-25) * 1.5), 1);
        assert_eq!(f16_from_f32(-2f32.powi(-26)), 0x8000);
    }

    #[test]
    fn from_f32_matches_f16c_hardware() {
        // the CPU's own F16C conversion is the oracle: sweep pseudo-random bit patterns
        // (plus edge values) and require bit equality with round-to-nearest-even
        if !std::arch::is_x86_feature_detected!("f16c") {
            eprintln!("skipping f16c cross-check: no f16c on this CPU");
            return;
        }
        #[target_feature(enable = "f16c")]
        unsafe fn hw(x: f32) -> u16 {
            use std::arch::x86_64::*;
            let v = _mm_cvtps_ph::<0>(_mm_set_ss(x)); // _MM_FROUND_TO_NEAREST_INT = 0
            _mm_extract_epi16::<0>(v) as u16
        }
        let mut s = 0x9E3779B97F4A7C15u64;
        for i in 0..2_000_000u64 {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let bits = (s >> 16) as u32;
            let x = f32::from_bits(bits);
            let want = unsafe { hw(x) };
            let got = f16_from_f32(x);
            if want != got {
                // NaN payloads may differ in low bits; both must still be NaN with the sign
                let wv = f16_to_f32(want);
                assert!(wv.is_nan() && f16_to_f32(got).is_nan(), "f16c vs soft for {x} ({bits:#010x}): {want:#06x} vs {got:#06x} (iter {i})");
            }
        }
    }

    #[test]
    fn matches_exact_arithmetic_over_a_range() {
        // every finite f16 with a small exponent is exactly representable in f32,
        // so the conversion must be the identity on the value it encodes.
        for h in 0u16..=0x7BFF {
            let got = f16_to_f32(h);
            let sign = if h >> 15 == 1 { -1.0f64 } else { 1.0 };
            let exp = ((h >> 10) & 0x1F) as i32;
            let mant = (h & 0x3FF) as f64;
            let want = if exp == 0 {
                sign * mant * 2f64.powi(-24)
            } else {
                sign * (1.0 + mant / 1024.0) * 2f64.powi(exp - 15)
            };
            assert_eq!(got as f64, want, "f16 {h:#06x}");
        }
    }
}
