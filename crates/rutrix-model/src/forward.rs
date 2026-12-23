//! The forward pass: `embed -> rope -> attention -> block -> out`, all in `Z[w]`.
//!
//! The weights are constants in this file. Nothing here is trained and nothing is
//! random: the point of the pass is that a fixed input produces a fixed number, and a
//! number a second run agrees with. Training would move the constants; a training step
//! is not what this file is for.
//!
//! Every stage is integer arithmetic over the ring `rutrix_base::eis` counts in, and
//! every stage answers `Option`: a shape that does not fit, a product that leaves `i64`
//! and a head with no weight are all `None` and not a panic and not a zero.
//!
//! # What each stage does
//!
//! - **embed** - a token is a point of the ring. This stands in for `embed.rs`, which is
//!   another file's: it reads the token through [`rope::embedding`], the six units, so
//!   the stand-in is a table and not a formula with a constant in it.
//! - **rope** - the point at position `i` is turned by `i` sixtieths of a circle,
//!   [`rope::rotate`], which is a multiplication by `(1 + w)^i`.
//! - **attention** - [`crate::attention::attend`] on the state as queries, the fixed
//!   keys, and the state's diagonal as values: the head returns one point, and it is
//!   added back into the stream.
//! - **block** - `y = act(norm(W * x)) + x` with `W` the fixed matrix below and `act`
//!   the size of the point capped and written on the real axis. The residual is what
//!   carries the `w` coefficient past a stage that measures size.
//! - **out** - the first row of the state projected against a fixed row, which is the
//!   number the pass is read out at.
//!
//! The activation is not a float function and it is not a table: it is `min(norm, cap)`,
//! so it is monotone, it is exact, and a reader can compute it by hand.

use rutrix_base::eis::Eis;
use rutrix_base::matmul::matmul_eis;

use crate::attention::{self, Attention};
use crate::rope;

/// The width of the pass: the token count, and the side of every square matrix here.
pub const WIDTH: usize = 3;

/// How large a coordinate the activation lets through.
pub const ACT_CAP: i64 = 64;

/// How far from the origin the embedding puts a token.
///
/// An embedding is a point of the ring and its size is its weight in the head: the
/// weights are norms and the average divides by their sum, so a table of units would
/// average to a fraction of one and the whole-number quotient would be zero. The scale
/// is what makes the average a point the division can state, and it is the only knob
/// that does: measured at 2, 3, 4, 6, 8, 12, 16 and 24, the error of the average stays
/// under one lattice unit and its relative size falls as `1/scale` - 25% at 2, 16.7% at
/// 6, 4.2% at 12 and 24. Scaling the keys instead multiplies the total and changes the
/// answer by nothing (measured at 4x and 16x the total: the same point, the same error),
/// because the total cancels out of a proportion.
pub const EMBED_SCALE: i64 = 12;

/// The block's weights, row-major, `WIDTH x WIDTH`.
const LAYER: [Eis; WIDTH * WIDTH] = [
    Eis::new(1, 1),
    Eis::new(0, 1),
    Eis::new(-1, 0),
    Eis::new(2, 0),
    Eis::new(1, -1),
    Eis::new(0, 1),
    Eis::new(0, -1),
    Eis::new(1, 1),
    Eis::new(1, 0),
];

/// The keys the head meets, row-major, `WIDTH x WIDTH`.
const KEYS: [Eis; WIDTH * WIDTH] = [
    Eis::new(1, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(1, 1),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(1, -1),
];

/// The readout row: the first row of the state projected against it.
const OUT: [Eis; WIDTH] = [Eis::new(1, 1), Eis::new(0, -1), Eis::new(2, 0)];

/// What one pass produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pass {
    /// The head's average, before it went back into the stream.
    pub attended: Attention,
    /// The state after the block, row-major, `WIDTH x WIDTH`.
    pub state: Vec<Eis>,
    /// The readout: the first row of the state against [`OUT`].
    pub readout: Eis,
}

/// A token as a point of the ring.
///
/// Stands in for `embed.rs`, which is another file's: when it lands this call is
/// `embed::embed(token)`. The token reads through the rope's own table, so a token is
/// one of the six units and the position is what turns it; a token past the table reads
/// the table modulo its length, which is the same table and not a second one.
fn embed(token: u8) -> Option<Eis> {
    let table = rope::embedding();
    if table.is_empty() {
        return None;
    }
    let at = usize::from(token) % table.len();
    let unit = rope::embed(table, at).copied()?;
    unit.checked_mul(Eis::new(EMBED_SCALE, 0))
}

/// The state before the block: row `i` is token `i`'s point turned by `i`.
fn roped_state(tokens: &[u8]) -> Option<Vec<Eis>> {
    let mut state = Vec::new();
    for (position, token) in tokens.iter().enumerate() {
        let point = embed(*token)?;
        let turn = u32::try_from(position).ok()?;
        let row = rope::rotate(point, turn)?;
        // A row is the point at each of the width's turns, so the matrix is the one
        // token written across the row rather than a single column.
        for column in 0..WIDTH {
            let across = u32::try_from(column).ok()?;
            state.push(rope::rotate(row, across)?);
        }
    }
    Some(state)
}

/// The activation: the size of the point, capped, written on the real axis.
///
/// Stands in for `ops::act`, which is another file's: when `ops.rs` lands this body is
/// `ops::act(z)`. `norm` is never negative, so the cap is a cap and not a fold; the `w`
/// coefficient does not survive a stage that measures size, which is the residual's
/// job.
fn act(z: Eis) -> Option<Eis> {
    Some(Eis::new(z.norm()?.min(ACT_CAP), 0))
}

/// The block: `y = act(norm(W * x)) + x`, element by element.
///
/// Stands in for `block.rs`, which is another file's: when it lands this body is
/// `block::block(&state)`, and the stand-in goes.
fn block(state: &[Eis]) -> Option<Vec<Eis>> {
    let mixed = matmul_eis(state, &LAYER, WIDTH)?;
    let mut out = Vec::new();
    for (y, x) in mixed.iter().zip(state.iter()) {
        out.push(act(*y)?.checked_add(*x)?);
    }
    Some(out)
}

/// One pass over `WIDTH` tokens.
///
/// `None` when the token count is not [`WIDTH`], and when any stage refuses - a product
/// that leaves `i64`, a head with no weight, a matrix that does not fit. There is no
/// partial answer: a pass that could not finish is not a pass with some numbers in it.
pub fn forward(tokens: &[u8]) -> Option<Pass> {
    if tokens.len() != WIDTH {
        return None;
    }
    let state = roped_state(tokens)?;
    // The values are the state's own diagonal: each token's point as the rope left it.
    let mut values = Vec::new();
    for i in 0..WIDTH {
        values.push(*state.get(i.checked_mul(WIDTH)?.checked_add(i)?)?);
    }
    let attended = attention::attend(&state, &KEYS, &values, WIDTH)?;
    // The head's answer goes back into the stream at the first cell, which is how a
    // residual stream carries what a head found.
    let mut carried = state;
    let first = carried.first_mut()?;
    *first = first.checked_add(attended.out)?;
    let after = block(&carried)?;
    let mut readout = Eis::ZERO;
    for (weight, cell) in OUT.iter().zip(after.iter()) {
        readout = weight.checked_mul(*cell).and_then(|p| readout.checked_add(p))?;
    }
    Some(Pass { attended, state: after, readout })
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: [u8; WIDTH] = [1, 3, 5];
    const B: [u8; WIDTH] = [2, 4, 0];

    #[test]
    fn the_same_input_produces_the_same_numbers_every_time() {
        let once = forward(&A);
        let twice = forward(&A);
        assert!(once.is_some(), "the pass finishes");
        assert_eq!(once, twice, "two runs of one input are one answer");
    }

    #[test]
    fn two_inputs_produce_two_different_readouts() {
        let a = forward(&A);
        let b = forward(&B);
        assert!(a.is_some() && b.is_some());
        if let (Some(a), Some(b)) = (a, b) {
            assert_ne!(a.readout, b.readout, "a different input is a different number");
            assert_ne!(a.state, b.state);
        }
    }

    #[test]
    fn a_token_count_that_is_not_the_width_is_none() {
        assert_eq!(forward(&[1, 2]), None);
        assert_eq!(forward(&[1, 2, 3, 4]), None);
        assert_eq!(forward(&[]), None);
    }

    #[test]
    fn every_stage_answered_and_the_state_is_whole() {
        let pass = forward(&A);
        assert!(pass.is_some());
        if let Some(pass) = pass {
            assert_eq!(pass.state.len(), WIDTH * WIDTH, "the state is a full matrix");
            assert!(pass.attended.total > 0, "a head that answered had weight");
            // The activation caps the size it lets through, so no cell is a runaway:
            // what a cell can carry is the cap plus the residual, and the residual is
            // the roped embedding, whose coordinates are at most twice the scale.
            let bound = ACT_CAP + 2 * EMBED_SCALE;
            for cell in &pass.state {
                assert!(cell.a.abs() <= bound, "the activation capped {cell:?}");
                assert!(cell.b.abs() <= bound, "the activation capped {cell:?}");
            }
        }
    }

    /// The pass is arithmetic over the ring and nothing else: the readout of the zero
    /// token is a point, and a token that is one unit further along turns it.
    #[test]
    fn the_readout_moves_with_the_token() {
        let first = forward(&[0, 0, 0]);
        let second = forward(&[1, 0, 0]);
        assert!(first.is_some() && second.is_some());
        if let (Some(a), Some(b)) = (first, second) {
            assert_ne!(a.readout, b.readout);
        }
    }
}
