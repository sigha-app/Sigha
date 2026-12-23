//! The two products, at the three shapes the model builds, so the fast path has a number.
//!
//! Measured on this tree, `rdtsc`, best of 200:
//!
//! | shape | `matmul` (checked, `i32` lanes) | `matmul_i16` (`dot_i16`) |
//! |---|---|---|
//! | 16x16 (wq, wk, wv, wo) | 654 | 234 (2.79x) |
//! | 64x16 (wu) | 2,416 | 754 (3.20x) |
//! | 16x64 (wd) | 2,706 | 2,102 on `i32` lanes (1.29x): the activation reaches 43,549, past `i16` |
//!
//! Four of the first and one of the second are 1,690 cycles a position against 5,032, and
//! the six products are 4,334 against 7,676. The pass at `n = 32` is 244,326 against
//! 338,228: **-27.8%**.
use std::hint::black_box;
use rutrix::model::Model;

#[cfg(target_arch = "x86_64")]
fn cycles() -> u64 {
    // SAFETY: a counter read. No memory is touched and nothing is written.
    unsafe { std::arch::x86_64::_rdtsc() }
}
#[cfg(not(target_arch = "x86_64"))]
fn cycles() -> u64 {
    0
}

/// The best of `reps`, because the best is the run the machine did not interrupt.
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

fn main() {
    let m = Model::seeded(7, 256, 1);
    let b = &m.blocks[0];
    let x16: Vec<i64> = (0..16).map(|k| 100 + k).collect();
    let x64: Vec<i64> = (0..64).map(|k| 100 + k).collect();
    let l16: Vec<i16> = x16.iter().map(|&v| v as i16).collect();

    let slow = best(200, || b.wq.matmul(&x16).map(|o| o[0]).unwrap_or(0));
    let fast = best(200, || b.wq.matmul_i16(&l16).map(|o| o[0]).unwrap_or(0));
    println!("16x16   checked {slow:>8.1}   i16 {fast:>8.1}   {:.2}x", slow / fast);

    let slow = best(200, || b.wu.matmul(&x16).map(|o| o[0]).unwrap_or(0));
    let fast = best(200, || b.wu.matmul_i16(&l16).map(|o| o[0]).unwrap_or(0));
    println!("64x16   checked {slow:>8.1}   i16 {fast:>8.1}   {:.2}x", slow / fast);

    let slow = best(200, || b.wd.matmul(&x64).map(|o| o[0]).unwrap_or(0));
    let wide: Vec<i32> = x64.iter().map(|&v| i32::try_from(v).unwrap_or(0)).collect();
    let fast = best(200, || b.wd.matmul_i32(&wide).map(|o| o[0]).unwrap_or(0));
    println!("16x64   checked {slow:>8.1}   i32 {fast:>8.1}   {:.2}x", slow / fast);
}
