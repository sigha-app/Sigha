//! Where one position's cycles go, so the next change is aimed and not guessed.
//!
//! Measured on this tree, `rdtsc`, best of 200:
//!
//! | one position's part | cycles |
//! |---|---|
//! | the six products, 4 x 16x16 + 64x16 + 16x64 | 7,768 |
//! | eight `divmod`, the two heads' quotients | 158 |
//! | `turn_pairs` over sixteen numbers, four streams | 68 each |
//! | `isqrt` of the mean square | 52 |
//! | sixteen checked divisions, the norm | 30 |
//! | sixty-four activations | 32 |
//!
//! The products by shape: `16x16` is **666**, `64x16` is **2,432** and `16x64` is **2,672**,
//! so four of the first and one each of the other two are 7,768 of the 8,648 a position
//! costs. At `n = 32` that is 248,576 of a 325,666-cycle pass: **76%**, against 11% for the
//! mixer and 4% for the readout. The product is the pass.
use std::hint::black_box;
use rutrix::eis::Eis;
use rutrix::model::{Model, activation};
use rutrix::ops;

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
    let q = best(200, || b.wq.matmul(&x16).map(|o| o[0]).unwrap_or(0));
    let up = best(200, || b.wu.matmul(&x16).map(|o| o[0]).unwrap_or(0));
    let down = best(200, || b.wd.matmul(&x64).map(|o| o[0]).unwrap_or(0));
    println!("product 16x16 (wq, wk, wv, wo)   {q:>10.1}   x4 = {:.0}", q * 4.0);
    println!("product 64x16 (wu)               {up:>10.1}");
    println!("product 16x64 (wd)               {down:>10.1}");
    println!("six products, one position       {:>10.1}", q * 4.0 + up + down);

    // The rest of a position, at the numbers `bin/logits` prints on seed 7.
    let den = Eis::new(580_629_189, 0);
    let nums: Vec<Eis> = (0..8)
        .map(|k| Eis::new(100_000_000_000 + k * 7_000_003, -40_000_000_000 + k * 3_000_001))
        .collect();
    let eight = best(200, || {
        let mut acc = 0i64;
        for n in &nums {
            let (quotient, _) = n.divmod(den).expect("it divides");
            acc = acc.wrapping_add(quotient.a);
        }
        acc
    });
    println!("eight divmods, both heads        {eight:>10.1}");
    println!("isqrt(1.6e8)                     {:>10.1}", best(200, || ops::isqrt(160_000_000)));
    println!(
        "turn_pairs over sixteen          {:>10.1}",
        best(200, || {
            let mut v: Vec<i64> = (0..16).map(|k| 100 + k).collect();
            Eis::turn_pairs(&mut v).expect("pairs");
            v[0]
        })
    );
    println!(
        "sixty-four activations           {:>10.1}",
        best(200, || {
            let mut acc = 0i64;
            for k in 0..64 {
                acc = acc.wrapping_add(activation(1000 + k).unwrap_or(0));
            }
            acc
        })
    );
}
