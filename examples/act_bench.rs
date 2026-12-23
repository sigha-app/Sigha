//! The block with the polynomial activation against the direction one, and the ceiling each
//! one puts on the state.
//!
//! Measured at `D = 16`, `rdtsc`, best of 50:
//!
//! | block | cycles |
//! |---|---|
//! | polynomial activation (`t + t*t >> shift`) | 1472 |
//! | direction activation (sector + linear size) | 1482 |
//!
//! The square costs nothing measurable - a factor of 1.00. And the ceiling:
//!
//! | state coefficient | polynomial | direction |
//! |---|---|---|
//! | 7 | takes | takes |
//! | 100 | refuses | takes |
//! | 15844 | refuses | takes |
//! | 36000 | refuses | takes |
//! | 1000000 | refuses | takes |
//!
//! The polynomial's limit is between 7 and 100 at 127-magnitude weights and `D = 16`; the
//! direction's is where the linear magnitude leaves `i64`.
//! scratch: the block with the polynomial activation against the direction one.
use std::hint::black_box;
use rutrix::block::{block_direction, block_with_shift, ACT_SHIFT};
use rutrix::eis::Eis;

const D: usize = 16;

#[cfg(target_arch = "x86_64")]
fn cycles() -> u64 {
    // SAFETY: a counter read, no memory touched.
    unsafe { std::arch::x86_64::_rdtsc() }
}
#[cfg(not(target_arch = "x86_64"))]
fn cycles() -> u64 {
    0
}

fn best(reps: u32, mut f: impl FnMut() -> i64) -> f64 {
    let mut b = f64::MAX;
    for _ in 0..reps {
        f();
        let c = cycles();
        black_box(f());
        b = b.min(cycles().wrapping_sub(c) as f64);
    }
    b
}

fn spread(s: &mut u64, range: i64) -> i16 {
    *s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
    (((*s >> 33) % (2 * range as u64 + 1)) as i64 - range) as i16
}

fn main() {
    let mut s = 9u64;
    let x: Vec<Eis> = (0..D).map(|_| Eis::new(spread(&mut s, 6) as i64, spread(&mut s, 6) as i64)).collect();
    let w: Vec<Eis> = (0..D * D).map(|_| Eis::new(spread(&mut s, 127) as i64, spread(&mut s, 127) as i64)).collect();
    assert!(block_with_shift(&x, &w, ACT_SHIFT).is_some());
    assert!(block_direction(&x, &w).is_some());
    let a = best(50, || block_with_shift(&x, &w, ACT_SHIFT).map(|o| o[0].a).unwrap_or(0));
    println!("block, polynomial act   {a:>8.1} cycles");
    let b = best(50, || block_direction(&x, &w).map(|o| o[0].a).unwrap_or(0));
    println!("block, direction act    {b:>8.1} cycles   ({:.2}x)", a / b);

    // The ceiling the polynomial puts on the state, and the one the direction puts.
    for c in [7i64, 100, 15_844, 36_000, 1_000_000] {
        let big = vec![Eis::new(c, -c); D];
        let poly = block_with_shift(&big, &w, ACT_SHIFT).is_some();
        let dir = block_direction(&big, &w).is_some();
        println!("coefficient {c:>9}: polynomial {poly:>5}, direction {dir:>5}");
    }
}
