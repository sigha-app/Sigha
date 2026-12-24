//! Scratch: does the determinant of the Gram matrix separate 256 addresses, and does the
//! norm's 193-218 survive it?
//!
//! A lane is three coordinates with `a + b + c = 0`, so a state and an address span a
//! parallelogram in that plane. Its squared area is `det G` for the two-vector Gram matrix:
//! `|x|^2 |a|^2 - <x, a>^2` - a whole number, no root and no division.

fn next(seed: &mut u64) -> i64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*seed >> 33) % 64) as i64 - 32
}

type Lane = (i64, i64, i64);

fn lane(a: i64, b: i64) -> Lane {
    (a, b, -a - b)
}

fn square(v: Lane) -> i64 {
    v.0 * v.0 + v.1 * v.1 + v.2 * v.2
}

fn dot(x: Lane, a: Lane) -> i64 {
    x.0 * a.0 + x.1 * a.1 + x.2 * a.2
}

/// The squared area the two lanes span.
fn det_gram(x: Lane, a: Lane) -> i64 {
    square(x) * square(a) - dot(x, a) * dot(x, a)
}

fn main() {
    let mut seed = 7u64;
    let mut addr = [lane(0, 0); 256];
    for slot in addr.iter_mut() {
        *slot = lane(next(&mut seed), next(&mut seed));
    }
    for _ in 0..4 {
        let state = lane(next(&mut seed), next(&mut seed));
        let dets: Vec<i64> = addr.iter().map(|a| -det_gram(state, *a)).collect();
        let mut distinct = dets.clone();
        distinct.sort_unstable();
        distinct.dedup();
        let mut sorted = dets.clone();
        sorted.sort_unstable_by(|x, y| y.cmp(x));
        let top = sorted[0];
        let shared = dets.iter().filter(|v| **v == top).count();
        println!(
            "state {:?}   distinct {} of 256   range {} .. {}   the top shared by {shared}",
            state,
            distinct.len(),
            sorted[255],
            sorted[0]
        );
    }
}
