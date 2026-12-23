//! What the forward pass costs, and where the cycles are, so a change has a number.
//!
//! Measured at seed 7, one block, `rdtsc`, best of 50:
//!
//! | n | 1 | 2 | 4 | 8 | 16 | 32 |
//! |---|---|---|---|---|---|---|
//! | cycles | 18,188 | 27,606 | 46,498 | 84,278 | 162,932 | 337,734 |
//!
//! The terms at `n = 32`, and the share of the pass each one is:
//!
//! | where | cycles | share |
//! |---|---|---|
//! | the six products, 32 positions x 6 x 656 | 125,952 | 37% |
//! | the mixer, 528 pairs over two heads | 197,000 | 58% |
//! | the readout, 256 addresses | 13,700 | 4% |
//! | the norm and the activation, 32 positions | 2,240 | 0.7% |
//!
//! One `QMat` product of sixteen rows against sixteen numbers is **656 cycles**, and the
//! block `block.rs` prices - one product of sixteen points, the norm, the activation and the
//! residual - is **1,500**. The six products are the reason a block is not the number a
//! readout is compared against: the pass runs six of them at every position, so at `n = 32`
//! they are 125,952 cycles, and the readout, once a pass, is 13,700.
//!
//! What this file was written to price, and what it found: taking every allocation out of
//! the pass - flat buffers, a product written into a buffer, the small stages on the stack,
//! 292 allocations down to 4 - made it **20.8% slower** (408,074 cycles), and the activation
//! alone written in place moved it by 0.27% (337,734 to 336,838, inside the spread of two
//! runs of one tree). The allocator is not where this pass spends its cycles.
//!
//! `_rdtsc` is used here and nowhere in `src/`: a counter read is the only way to price a
//! change, and this file is a benchmark that CI builds and never runs.
use rutrix::block::{ACT_SHIFT, block_with_shift};
use rutrix::eis::Eis;
use rutrix::model::{Model, Trace};
use std::hint::black_box;

/// The seed the invariants are stated at.
const SEED: u64 = 7;
/// The vocabulary the model holds.
const VOCAB: usize = 256;
/// One block, so the number is the block's and not a stack of them.
const BLOCKS: usize = 1;
/// The model's width.
const D: usize = 16;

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

/// A number from a seeded recurrence, so the benchmark reads values the model would hold.
fn spread(s: &mut u64, range: i64) -> i64 {
    *s = s
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    ((*s >> 33) % (2 * range as u64 + 1)) as i64 - range
}

fn main() {
    let m = Model::seeded(SEED, VOCAB, BLOCKS);

    // The pass at each length: the shape says whether the cost is per position or per pair.
    let mut last = 0.0;
    for n in [1usize, 2, 4, 8, 16, 32] {
        let tokens: Vec<u32> = (0..n as u32).collect();
        let run = best(50, || {
            let mut trace = Trace::default();
            m.forward(&tokens, &mut trace).map(|l| l[0]).unwrap_or(0)
        });
        println!(
            "n = {n:>2}   forward {run:>10.1}   step from the last {:>10.1}",
            run - last
        );
        last = run;
    }

    // One of the model's six products, against the block `block.rs` prices.
    let x: Vec<i64> = (0..D).map(|_| spread(&mut 9u64, 6)).collect();
    let one = best(50, || m.blocks[0].wq.matmul(&x).map(|o| o[0]).unwrap_or(0));
    println!("one QMat product, {D}x{D}   {one:>10.1} cycles");

    let mut s = 9u64;
    let xs: Vec<Eis> = (0..D)
        .map(|_| Eis::new(spread(&mut s, 6), spread(&mut s, 6)))
        .collect();
    let w: Vec<Eis> = (0..D * D)
        .map(|_| Eis::new(spread(&mut s, 127), spread(&mut s, 127)))
        .collect();
    let blk = best(50, || {
        block_with_shift(&xs, &w, ACT_SHIFT)
            .map(|o| o[0].a)
            .unwrap_or(0)
    });
    println!("block.rs block, {D} wide    {blk:>10.1} cycles");
}
