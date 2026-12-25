//! The whole pass as a circuit of gates, counted, and checked against the arithmetic it replaces.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::ops::Not;
use rutrix::eis::Eis;
use rutrix::gates::{add61, clear_gates, gates, mul61, Bits, Wire};
use rutrix::pattern::Pass;

const WIDTH: usize = 16;

fn constant(value: i64) -> Bits {
    let encoded = value.rem_euclid(61) as u64;
    let mut out = [Wire::ZERO; 6];
    for (slot, wire) in out.iter_mut().enumerate() {
        *wire = Wire::constant((encoded >> slot) & 1);
    }
    out
}

fn variable(slot: usize) -> Bits {
    std::array::from_fn(|bit| Wire(0x9E37_79B9_7F4A_7C15u64.wrapping_mul((bit + slot + 1) as u64) | 1))
}

/// `-a` in the box.
fn negate(a: Bits) -> Bits {
    mul61(a, constant(-1))
}

/// An Eisenstein product in gates: `(a1 + b1 w)(a2 + b2 w)`.
fn eis_mul(a: (Bits, Bits), b: (Bits, Bits)) -> (Bits, Bits) {
    let ac = mul61(a.0, b.0);
    let bd = mul61(a.1, b.1);
    let ad = mul61(a.0, b.1);
    let bc = mul61(a.1, b.0);
    (add61(ac, negate(bd)), add61(add61(ad, bc), negate(bd)))
}

fn eis_add(a: (Bits, Bits), b: (Bits, Bits)) -> (Bits, Bits) {
    (add61(a.0, b.0), add61(a.1, b.1))
}

/// The settled number: the boxed value as it stands, centred, then `+ 32` and kept to six bits.
fn pattern_of(a: Bits) -> Bits {
    let plus = rutrix::gates::add_wrapping(a, constant(32));
    let minus = rutrix::gates::add_wrapping(a, constant(35));
    let over = rutrix::gates::over(a, 31);
    let mut out = [Wire::ZERO; 6];
    for slot in 0..6 {
        let left = over.and(minus[slot]);
        let right = over.not().and(plus[slot]);
        out[slot] = left.xor(right);
    }
    out
}

fn decode(bits: Bits) -> u64 {
    let mut value = 0u64;
    for (slot, wire) in bits.iter().enumerate() {
        assert!(wire.all() || wire.0 == 0, "a lane must be settled");
        value |= (wire.0 & 1) << slot;
    }
    value
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let pass = Pass::new(3);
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
                let term = eis_mul((constant(point.a), constant(point.b)), (constant(pos[coordinate][i].a), constant(pos[coordinate][i].b)));
                state = eis_add(state, term);
            }
            let (first, second) = closures[coordinate];
            let state = eis_mul(state, (constant(first.a), constant(first.b)));
            let state = eis_mul(state, (constant(second.a), constant(second.b)));
            let pattern = pattern_of(state.0);
            let pattern = decode(pattern);
            let plain = pattern_of(state.1);
            let plain = decode(plain);
            key |= (pattern << (12 * coordinate)) | (plain << (12 * coordinate + 6));
        }
        if key != pass.pattern(&tokens) {
            mismatched += 1;
        }
        windows += 1;
    }
    let counted = gates();
    println!("windows {windows}, mismatched {mismatched}");
    println!("gates for {windows} windows: {counted}");
    println!("gates a window: {}", counted / windows);
    println!("cycles a window at sixty-four lanes: {}", counted / windows / 64);
    println!("cycles a window at one lane: {}", counted / windows);
    let _ = (Eis::ZERO, variable(0));
}
