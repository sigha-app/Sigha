//! The pass with power-of-two weights as a circuit: shifts and sums, and what the table costs.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::ops::Not;
use rutrix::gates::{add61, add_wrapping, clear_gates, gates, negate, over, Bits, Wire};
use rutrix::pattern::Pass;

const WIDTH: usize = 16;

fn constant(value: i64) -> Bits {
    let encoded = value.rem_euclid(61) as u64;
    std::array::from_fn(|slot| Wire::constant((encoded >> slot) & 1))
}

/// `a` times a signed power of two, in the box: a shift and a reduction, no multiplier.
fn shift(a: Bits, exponent: u32) -> Bits {
    let mut out = a;
    for _ in 0..exponent {
        out = add61(out, out);
    }
    out
}

/// `a` times a signed power of two.
fn signed_shift(a: Bits, weight: i64) -> Bits {
    let magnitude = shift(a, weight.unsigned_abs().trailing_zeros());
    if weight < 0 { negate(magnitude) } else { magnitude }
}

/// `(a1 + b1 w)(p + q w)` where `p` and `q` are signed powers of two.
fn eis_mul_power(a: (Bits, Bits), p: i64, q: i64) -> (Bits, Bits) {
    let a1p = signed_shift(a.0, p);
    let b1q = signed_shift(a.1, q);
    let a1q = signed_shift(a.0, q);
    let b1p = signed_shift(a.1, p);
    (add61(a1p, negate(b1q)), add61(add61(a1q, b1p), negate(b1q)))
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let pass = Pass::binary(3);
    let (addr, pos, closures) = pass.parts();

    clear_gates();
    let mut mismatched = 0usize;
    let mut windows = 0usize;
    for start in (0..4096).step_by(WIDTH) {
        let tokens: Vec<u32> = train[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        let mut key = 0u64;
        for coordinate in 0..3 {
            let mut state = (constant(0), constant(0));
            for (i, token) in tokens.iter().enumerate() {
                let point = addr[coordinate][usize::try_from(*token).expect("byte")];
                let position = pos[coordinate][i];
                // both are powers of two, so the product is a constant sum of shifts of one
                let term = (
                    constant(point.a * position.a - point.b * position.b),
                    constant(point.a * position.b + position.a * point.b - point.b * position.b),
                );
                state = (add61(state.0, term.0), add61(state.1, term.1));
            }
            let (first, second) = closures[coordinate];
            let state = eis_mul_power(state, first.a, first.b);
            let state = eis_mul_power(state, second.a, second.b);
            let a = state.0;
            let plus = add_wrapping(a, constant(32));
            let minus = add_wrapping(a, constant(35));
            let high = over(a, 31);
            let mut pattern = 0u64;
            for slot in 0..6 {
                let bit = high.and(minus[slot]).xor(high.not().and(plus[slot]));
                pattern |= (bit.0 & 1) << slot;
            }
            let b = state.1;
            let plus = add_wrapping(b, constant(32));
            let minus = add_wrapping(b, constant(35));
            let high = over(b, 31);
            let mut plain = 0u64;
            for slot in 0..6 {
                let bit = high.and(minus[slot]).xor(high.not().and(plus[slot]));
                plain |= (bit.0 & 1) << slot;
            }
            key |= (pattern << (12 * coordinate)) | (plain << (12 * coordinate + 6));
        }
        if key != pass.pattern(&tokens) {
            mismatched += 1;
        }
        windows += 1;
    }
    let arithmetic = gates();
    println!("windows {windows}, mismatched {mismatched}");
    println!("arithmetic gates a window: {}", arithmetic / windows);
    println!("arithmetic cycles a window at sixty-four lanes: {}", arithmetic / windows / 64);

    // the address table, gathered sixty-four windows at a time: a two hundred and fifty six to
    // one mux on every bit of every number, and there are twelve bits of an Eisenstein point
    let mut level = 256usize;
    let mut depth = 0usize;
    while level > 1 {
        level /= 2;
        depth += 1;
    }
    clear_gates();
    let select = std::array::from_fn::<Wire, 6, _>(|slot| Wire(0x1234_5678_9ABC_DEF1u64.wrapping_mul(slot as u64 + 3)));
    let mut table: Vec<Wire> = (0..256).map(|slot| Wire(1u64 << (slot % 64))).collect();
    let mut step = 0usize;
    while table.len() > 1 {
        let mut next = Vec::with_capacity(table.len() / 2);
        for pair in table.chunks(2) {
            let choose = select[step % 6];
            next.push(choose.and(pair[1]).xor(choose.not().and(pair[0])));
        }
        table = next;
        step += 1;
    }
    let one_bit = gates();
    let gather = one_bit * 12 * 3 * WIDTH;
    println!("mux256 of one bit: {one_bit} gates, depth {depth}");
    println!("the gather a window: {gather} gates");
    println!("the gather at sixty-four lanes: {} cycles a window", gather / 64);
    println!(
        "total a window: {} gates, {} cycles at sixty-four lanes",
        arithmetic / windows + gather,
        (arithmetic / windows + gather) / 64
    );
}
