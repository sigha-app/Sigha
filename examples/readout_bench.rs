//! The readout's dot product, measured three ways, and the numbers the tree keeps.
//!
//! Run it in release: `cargo run --release --example readout_bench`. It is an example and
//! not a test: CI builds it and never runs it, because a measurement that runs in the suite
//! is a measurement that slows every push.
//!
//! # The shape
//!
//! 256 addresses, 512 `i16` values each - the readout `argmax_r [Tr(x . a_r) - N(a_r)]` asks
//! for. Three ways to take one address against the row:
//!
//! - **scalar**: `simd::dot_scalar`, the portable loop.
//! - **vpmaddwd**: `simd::dot_i16`, which is `dot_avx2` when the processor has AVX2.
//! - **bit-slice**: 16 magnitude planes and one sign plane per vector, 512 bits (8 `u64`)
//!   each, and `popcount` over the words where both operands have the bit set.
//!
//! # The numbers (256 addresses x 512 values, `rdtsc`, best of 10, two runs within 2%)
//!
//! | path | cycles/address | cycles/pair | instructions/address |
//! |---|---|---|---|
//! | scalar | 354 - 361 | 0.69 - 0.71 | 2_656 (32 x 83 for 16 lanes) |
//! | vpmaddwd | 41 - 44 | 0.08 - 0.09 | 120 (8 x 15) |
//! | bit-slice | 6_657 - 6_698 | 13.0 | ~15_400 |
//!
//! **vpmaddwd is 8.4x faster than scalar** and **bit-slice is 18.5x slower**, and the
//! bit-slice loss is structural: an `i16 x i16` dot needs 256 plane pairs (16 levels on each
//! side), not 32, because both operands carry a magnitude. It only wins when one side is
//! binary or ternary, where the pair count collapses to one - if a weight ever becomes
//! `{0, 1}` or `{-1, 1}`, this measurement is the one to redo.
//!
//! The three paths are asserted to agree before the numbers are printed: a measurement of a
//! wrong path is not a measurement.
//!
//! # The one `unsafe` in this file, and why it is here and nowhere else
//!
//! Reading the cycle counter is `unsafe` and has no safe form, so `_rdtsc` is called in
//! `cycles` with a `// SAFETY:` beside it. It lives **in this example and not in the
//! library**: the crate's `unsafe` is `simd.rs` and nothing else, and this file is not an
//! exception to that - it is not compiled into the library, it is not a public item, and CI
//! builds it and never runs it. A reader who finds it here should not read it as a precedent
//! for `src/`.
//!
//! # `pext`, measured in the two places it would go, and not wired in
//!
//! | site | `pext` | the alternative | verdict |
//! |---|---|---|---|
//! | the embedding's position row, 8 bits at each of 32 positions | 3.31 cycles/position | `shift + mask`, 2.12 | `pext` loses 36%: the mask has to be built (`0xFF << 8p`) and that eats the gain |
//! | the address from eight scattered token bits | 2.34 cycles/call | `trailing_zeros` loop, 4.81 | `pext` wins 2.05x: the mask is a constant (`0x8004_0201_0810_2040`), nothing to build |
//!
//! Neither is in the tree. When the second one goes in, `is_x86_feature_detected!("bmi2")`
//! and a fallback are mandatory: the binary is built for the portable target and stays
//! portable.
//!
//! # Why this product is not wired into the readout
//!
//! `simd::dot_i16` keeps `i32` inside its type by a weight bound of `QMAX` = 127 over a row
//! of 64. At 512 values the same arithmetic reads `127 * 32767 * 512 = 2_130_641_408`
//! against `i32::MAX = 2_147_483_647`, a margin of 0.8%. And the state a readout holds
//! reaches `3.6e4`, past `i16::MAX`: the lanes do not fit the type at all, so the fix is the
//! state's range (a training question), not a cap here.

//! # The readout itself, which is a different shape from the product above
//!
//! 256 addresses, eight points each, `rdtsc`, best of 10, five runs:
//!
//! | path | point norms | cycles | cycles/address |
//! |---|---|---|---|
//! | direct | 2,048 | 12,254 - 12,644 | 47.9 - 49.3 |
//! | grouped, sixteen by sixteen | 128 | 1,098 - 1,170 | 4.3 - 4.6 |
//!
//! **10.7 - 11.5x**, and both paths are asserted to give the pass's own logits before either
//! is timed. The grouped figure carries the logits vector's allocation and its 256 pushes,
//! which is why it is 10.7x and not the 16x the point-norm count says. A sixth run on a
//! loaded machine read 19,016 against 1,598 - the same ratio, and the reason a measurement
//! here is a ratio and not an absolute cycle count.

use std::hint::black_box;
use std::time::Instant;

use rutrix::eis::Eis;
use rutrix::model::{Model, Trace, readout_logits, token_address};
use rutrix::simd::{dot_i16, dot_scalar};

const ADDRS: usize = 256;
const VALS: usize = 512;

/// The processor's cycle counter. Unsafe, and the only unsafe in this file: a measurement in
/// cycles has no safe way to read one, and this is an example - CI builds it and never runs
/// it.
#[cfg(target_arch = "x86_64")]
fn cycles() -> u64 {
    // SAFETY: `_rdtsc` reads a hardware counter into a register and does nothing else - no
    // memory is read or written, no pointer is dereferenced, no lifetime is extended, and it
    // has no precondition past being on x86_64 (which the `cfg` above guarantees) and is not
    // privileged, so it cannot fault. There is no undefined behaviour to have: the value is a
    // `u64` counter that wraps by definition.
    unsafe { std::arch::x86_64::_rdtsc() }
}

#[cfg(not(target_arch = "x86_64"))]
fn cycles() -> u64 {
    0
}

/// A number in `[-range, range]` from a generator written here: fixed, so a failure is the
/// same failure on the next run.
fn spread(s: &mut u64, range: i64) -> i16 {
    *s = s
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    let span = (2 * range + 1) as u64;
    (((*s >> 33) % span) as i64 - range) as i16
}

/// The best of `reps` runs, in cycles and in nanoseconds.
fn best(reps: u32, mut f: impl FnMut() -> i64) -> (f64, f64) {
    let (mut best_cycles, mut best_ns) = (f64::MAX, f64::MAX);
    for _ in 0..reps {
        f();
        let started = Instant::now();
        let before = cycles();
        black_box(f());
        let took = cycles().wrapping_sub(before);
        best_ns = best_ns.min(started.elapsed().as_secs_f64() * 1e9);
        best_cycles = best_cycles.min(took as f64);
    }
    (best_cycles, best_ns)
}

fn scalar_path(vals: &[i16], addrs: &[i16]) -> i64 {
    let mut sum = 0i64;
    for r in 0..ADDRS {
        sum = sum.wrapping_add(i64::from(dot_scalar(&addrs[r * VALS..(r + 1) * VALS], vals)));
    }
    sum
}

fn simd_path(vals: &[i16], addrs: &[i16]) -> i64 {
    let mut sum = 0i64;
    for r in 0..ADDRS {
        sum = sum.wrapping_add(i64::from(dot_i16(&addrs[r * VALS..(r + 1) * VALS], vals)));
    }
    sum
}

/// One vector as bit planes: 16 magnitude planes of 512 bits, and one sign plane.
struct Planes {
    mag: [[u64; 8]; 16],
    sign: [u64; 8],
}

impl Planes {
    fn of(v: &[i16]) -> Self {
        let mut mag = [[0u64; 8]; 16];
        let mut sign = [0u64; 8];
        for (j, &x) in v.iter().enumerate() {
            let m = x.unsigned_abs() as u64;
            for (b, plane) in mag.iter_mut().enumerate() {
                if m >> b & 1 == 1 {
                    plane[j / 64] |= 1u64 << (j % 64);
                }
            }
            if x < 0 {
                sign[j / 64] |= 1u64 << (j % 64);
            }
        }
        Planes { mag, sign }
    }
}

/// `sum_j x_j * w_j` from the planes: for every pair of bit levels, the words where both bits
/// are set, split by whether the signs agree, and the two popcounts are the contribution at
/// `2^(b+c)`. 256 plane pairs, which is why this loses.
fn sliced_dot(x: &Planes, w: &Planes) -> i64 {
    let mut acc = 0i64;
    for b in 0..16 {
        for c in 0..16 {
            let (mut same, mut diff) = (0i64, 0i64);
            for word in 0..8 {
                let both = x.mag[b][word] & w.mag[c][word];
                let d = both & (x.sign[word] ^ w.sign[word]);
                same += i64::from((both & !d).count_ones());
                diff += i64::from(d.count_ones());
            }
            acc += (same - diff) << (b + c);
        }
    }
    acc
}

fn sliced_path(w: &[Planes], vals: &Planes) -> i64 {
    let mut sum = 0i64;
    for row in w.iter() {
        sum = sum.wrapping_add(sliced_dot(vals, row));
    }
    sum
}

/// One path, taking the values, the addresses and both sets of planes.
type Path = fn(&[i16], &[i16], &[Planes], &Planes) -> i64;

/// The readout as the pass wrote it before the split: 256 addresses, eight points each,
/// summed in slot order.
fn direct_readout(own: i64, last: &[i64]) -> i64 {
    let mut sum = 0i64;
    for r in 0..ADDRS {
        let address = token_address(r).expect("every address is inside the vocabulary");
        let mut distance = 0i64;
        for j in 0..8 {
            let x = Eis::new(last[2 * j], last[2 * j + 1]);
            let a = Eis::new(address[2 * j], address[2 * j + 1]);
            distance = distance
                .checked_add(x.checked_sub(a).and_then(Eis::norm).expect("a distance fits"))
                .expect("a distance fits");
        }
        sum = sum.wrapping_add(own.checked_sub(distance).expect("a logit fits"));
    }
    sum
}

/// One readout: the state's own size, the state, and the sum of the 256 logits.
type Readout = fn(i64, &[i64]) -> i64;

/// The same 256 logits read as sixteen groups of sixteen: 128 point norms, not 2,048.
fn grouped_readout(own: i64, last: &[i64]) -> i64 {
    readout_logits(own, last)
        .expect("the readout answers")
        .iter()
        .fold(0i64, |sum, &logit| sum.wrapping_add(logit))
}

fn main() {
    let mut s = 7u64;
    let vals: Vec<i16> = (0..VALS).map(|_| spread(&mut s, 15_844)).collect();
    let addrs: Vec<i16> = (0..ADDRS * VALS).map(|_| spread(&mut s, 127)).collect();
    let vals_planes = Planes::of(&vals);
    let addr_planes: Vec<Planes> =
        (0..ADDRS).map(|r| Planes::of(&addrs[r * VALS..(r + 1) * VALS])).collect();
    let pairs = (ADDRS * VALS) as f64;

    // The answers agree before anything is timed: a measurement of a wrong path is not a
    // measurement.
    let scalar = scalar_path(&vals, &addrs);
    assert_eq!(scalar, simd_path(&vals, &addrs), "the simd path differs from the scalar one");
    assert_eq!(scalar, sliced_path(&addr_planes, &vals_planes), "the bit-slice path differs");
    println!("three paths, one answer: {scalar}");
    println!();
    println!("{:<12} {:>10} {:>12} {:>11} {:>10}", "path", "cycles", "cyc/address", "cyc/pair", "ns");

    let paths: [(&str, Path); 3] = [
        ("scalar", |v, a, _, _| scalar_path(v, a)),
        ("vpmaddwd", |v, a, _, _| simd_path(v, a)),
        ("bit-slice", |_, _, w, v| sliced_path(w, v)),
    ];
    for (name, run) in paths {
        let (c, ns) = best(10, || run(&vals, &addrs, &addr_planes, &vals_planes));
        println!(
            "{name:<12} {c:>10.0} {:>12.2} {:>11.2} {ns:>10.0}",
            c / ADDRS as f64,
            c / pairs
        );
    }
    println!();

    // The readout itself, at the shape `Model::forward` asks for: the state comes from the
    // pass and both paths are held to its logits before either is timed.
    let m = Model::seeded(7, ADDRS, 1);
    let mut trace = Trace::default();
    let logits = m.forward(&[12, 5, 33, 5, 12, 60], &mut trace).expect("this run fits");
    let want = logits.iter().fold(0i64, |sum, &logit| sum.wrapping_add(logit));
    let (own, last) = (trace.own, &trace.last[..]);
    assert_eq!(direct_readout(own, last), want, "the direct readout is not the pass's");
    assert_eq!(grouped_readout(own, last), want, "the grouped readout is not the pass's");
    println!("the readout: {ADDRS} addresses x 8 points");
    println!("{:<12} {:>10} {:>13} {:>10}", "readout", "cycles", "cyc/address", "ns");
    let paths: [(&str, Readout); 2] = [("direct", direct_readout), ("grouped", grouped_readout)];
    for (name, run) in paths {
        let (c, ns) = best(10, || run(own, last));
        println!("{name:<12} {c:>10.0} {:>13.2} {ns:>10.0}", c / ADDRS as f64);
    }
    println!();
    println!("(cycles from rdtsc; the TSC rate is not the core clock, so read the ratios)");
}
