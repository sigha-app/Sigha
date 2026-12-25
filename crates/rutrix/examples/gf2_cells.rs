//! The carry-less multiply against the integer one, cell by cell, and where the carry actually is.
//!
//! Run: `cargo run --release --example gf2_cells`

use rutrix::cell_contract::{run, MUL8};

/// Multiplication in GF(2)[x]: shift and XOR, no carry ever.
fn carryless(left: u64, right: u64) -> u64 {
    let mut out = 0u64;
    for bit in 0..64 {
        if (right >> bit) & 1 == 1 {
            out ^= left << bit;
        }
    }
    out
}

/// The same product on the instruction the hardware has for it.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
unsafe fn carryless_hardware(left: u64, right: u64) -> u64 {
    use std::arch::x86_64::{_mm_clmulepi64_si128, _mm_cvtsi64_si128, _mm_cvtsi128_si64};
    let a = _mm_cvtsi64_si128(left as i64);
    let b = _mm_cvtsi64_si128(right as i64);
    _mm_cvtsi128_si64(_mm_clmulepi64_si128(a, b, 0x00)) as u64
}

fn main() {
    // the whole space of the multiplier cell
    let mut agree = 0usize;
    let mut differ = 0usize;
    let mut first_difference: Option<(u64, u64, u64, u64)> = None;
    for left in 0u64..=255 {
        for right in 0u64..=255 {
            let integer = run(MUL8, left | (right << 8)).expect("the multiplier runs");
            let polynomial = carryless(left, right);
            if integer == polynomial {
                agree += 1;
            } else {
                differ += 1;
                if first_difference.is_none() {
                    first_difference = Some((left, right, integer, polynomial));
                }
            }
        }
    }
    println!(
        "SPACE|the multiplier cell|agree {agree} of {}, differ {differ}|first difference {:?} as (left, right, integer, carry-less)|exact: every pair was checked",
        agree + differ,
        first_difference.unwrap()
    );

    // the sub space the model actually uses: the second operand is a feature, zero or one
    let mut used_agree = 0usize;
    for left in 0u64..=255 {
        for right in 0u64..=1 {
            if run(MUL8, left | (right << 8)).expect("the multiplier runs") == carryless(left, right) {
                used_agree += 1;
            }
        }
    }
    println!(
        "USED|the multiplier with a feature as the second operand|agree {used_agree} of 512|exact: a feature has at most one bit set, so no carry can happen"
    );

    // and the addition: carry-less addition is XOR, and that is a different sum
    let mut sum_agree = 0usize;
    for left in 0u64..=255 {
        for right in 0u64..=255 {
            if left + right == left ^ right {
                sum_agree += 1;
            }
        }
    }
    println!(
        "ADD|carry-less addition is XOR|agrees with the integer sum on {sum_agree} of 65536 pairs|exact: the two are the same only when no bit carries"
    );

    // what the packing would buy: sixty four multiply-adds at once in one word
    let weights: Vec<u64> = (0..153u64).map(|at| (at % 251) + 1).collect();
    let features: u64 = 0x0101_0101_0101_0101;
    let started = std::time::Instant::now();
    let mut sink = 0u64;
    for _ in 0..10000 {
        for weight in &weights {
            sink ^= carryless(*weight, features);
        }
    }
    let packed_ns = started.elapsed().as_secs_f64() * 1e9 / 10000.0;
    let started = std::time::Instant::now();
    let mut sink2 = 0u64;
    for _ in 0..10000 {
        for weight in &weights {
            for lane in 0..8u64 {
                let feature = (features >> (lane * 8)) & 0xff;
                sink2 = sink2.wrapping_add(run(MUL8, *weight | (feature << 8)).expect("the multiplier runs"));
            }
        }
    }
    let scalar_ns = started.elapsed().as_secs_f64() * 1e9 / 10000.0;
    #[cfg(target_arch = "x86_64")]
    {
        let started = std::time::Instant::now();
        let mut sink3 = 0u64;
        for _ in 0..10000 {
            for weight in &weights {
                sink3 ^= unsafe { carryless_hardware(*weight, features) };
            }
        }
        let hardware_ns = started.elapsed().as_secs_f64() * 1e9 / 10000.0;
        println!(
            "HARDWARE|153 products on the carry-less multiply instruction|{hardware_ns:.0} ns a row|against {scalar_ns:.0} for the integer multiply one at a time|the instruction is {:.1} times|sink {}|measured",
            scalar_ns / hardware_ns,
            sink3 % 7
        );
    }
    println!(
        "PACKING|153 products, sixty four lanes a word|{packed_ns:.0} ns a row|153 products one at a time|{scalar_ns:.0} ns a row|the packing is {:.1} times|sinks {} {}|measured",
        scalar_ns / packed_ns,
        sink % 7,
        sink2 % 7
    );
}
