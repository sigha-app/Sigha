//! The forward pass: `embed -> rope -> attention -> block -> out`, all in `Z[w]`.
//!
//! The weights are constants in this file. Nothing here is trained and nothing is
//! random: the point of the pass is that a fixed input produces a fixed number, and a
//! number a second run agrees with. Training would move the constants; a training step
//! is not what this file is for.
//!
//! Every stage is integer arithmetic over the ring `crate::eis` counts in, and
//! every stage answers `Option`: a shape that does not fit, a product that leaves `i64`
//! and a head with no weight are all `None` and not a panic and not a zero.
//!
//! # What each stage does
//!
//! - **embed** - a token is a point of the ring: [`crate::embed::embed`], the rope's six
//!   units read at [`crate::embed::EMBED_SCALE`]. The table is one table, and this file
//!   keeps no second copy of it and no second copy of the scale.
//! - **rope** - the point at position `i` is turned by `i` sixtieths of a circle,
//!   `Eis::pow_omega(i)`, which is a multiplication by `(1 + w)^i`.
//! - **attention** - [`crate::attention::attend`] on the state as queries, the fixed
//!   keys, and the state's diagonal as values: the head returns one point, and it is
//!   added back into the stream.
//! - **block** - `y = act(norm(W * x)) + x` with `W` the fixed matrix below and `act`
//!   the polynomial [`crate::ops::quadratic_with_linear`]. The residual is what carries the `w` coefficient
//!   past a stage that measures size.
//! - **out** - the first row of the state projected against a fixed row, which is the
//!   number the pass is read out at.
//!
//! The activation is not a float function and it is not a table: it is `t + t*t/64`, a
//! polynomial, so it is exact and a reader can compute it by hand. Its slope is `1 +
//! t/32`, which is never zero, and that is what a gradient needs.
//!
//! It used to be `min(norm, cap)` with the cap at 64, and that cap sat below the size of
//! one embedded token - `EMBED_SCALE * EMBED_SCALE` is 144 - so every cell arrived at the
//! cap, every slope was zero, and the layer carried no gradient: 243 of 243 cells sat at
//! the cap and only the readout row trained. The cap is gone. The guard is the checked
//! arithmetic, which refuses instead of folding.

use crate::eis::Eis;
use crate::matmul::matmul_eis;

use crate::attention::{self, Attention};

/// The width of the pass: the token count, and the side of every square matrix here.
/// The width of the pass: the token count, and the side of every square matrix here.
///
/// Four and not three. `rope` turns a point by a cube root of unity, so three positions
/// `0, 1, 2` are a complete cycle and the three points sum to the origin whatever the tokens
/// are: `w^0 + w^1 + w^2 = 0`. Any window of three is balanced by construction, the head's
/// column sums come out equal, and its average is the plain mean of a set that sums to
/// zero - the head answered `(0, 0)` for every input. Four positions repeat one exponent
/// (`0, 1, 2, 3` is `{0, 1, 2, 0}`), the sum is `1` and not zero, and the symmetry is broken.
pub const WIDTH: usize = 4;

/// How far from the origin the embedding puts a token.
///
/// The number and the measurement behind it live in [`crate::embed`], which is the file
/// that writes it. This is a re-export and not a second constant: two copies of a scale
/// is how a scale and its user drift apart.
pub use crate::embed::EMBED_SCALE;

/// The block's weights, row-major, `WIDTH x WIDTH`.
const LAYER: [Eis; WIDTH * WIDTH] = [
    Eis::new(1, 1),
    Eis::new(0, 1),
    Eis::new(-1, 0),
    Eis::new(1, 1),
    Eis::new(2, 0),
    Eis::new(1, -1),
    Eis::new(0, 1),
    Eis::new(2, 0),
    Eis::new(0, -1),
    Eis::new(1, 1),
    Eis::new(1, 0),
    Eis::new(0, -1),
    Eis::new(1, 0),
    Eis::new(0, 1),
    Eis::new(1, 1),
    Eis::new(1, 0),
];

/// The keys the head meets, row-major, `WIDTH x WIDTH`.
/// The head's keys, one per token: units, so a score's size is the query's and the
/// direction is what the keys turn.
pub const KEYS: [Eis; WIDTH * WIDTH] = [
    Eis::new(1, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(1, 1),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, -1),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(0, 0),
    Eis::new(1, 0),
];

/// The readout row: the first row of the state projected against it.
const OUT: [Eis; WIDTH] = [Eis::new(1, 1), Eis::new(0, -1), Eis::new(2, 0), Eis::new(1, 0)];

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

/// A token as a point of the ring: [`crate::embed::embed`].
///
/// The call is the other file's and this is a name for it, because the pass reads better
/// with a verb than with a path. The table, the scale and the cycle past the table are all
/// [`crate::embed`]'s: a second copy of them is how the scale ended up in two files.
fn embed(token: u8) -> Option<Eis> {
    crate::embed::embed(token)
}

/// The state before the block: row `i` is token `i`'s point turned by `i`.
fn roped_state(tokens: &[u8]) -> Option<Vec<Eis>> {
    let mut state = Vec::new();
    for (position, token) in tokens.iter().enumerate() {
        let point = embed(*token)?;
        let turn = u32::try_from(position).ok()?;
        let row = point.checked_mul(Eis::pow_omega(turn)?)?;
        // A row is the point at each of the width's turns, so the matrix is the one
        // token written across the row rather than a single column.
        for column in 0..WIDTH {
            let across = u32::try_from(column).ok()?;
            state.push(row.checked_mul(Eis::pow_omega(across)?)?);
        }
    }
    Some(state)
}

/// The block: `y = act(norm(W * x)) + x`, with the activation [`crate::ops::quadratic_with_linear`].
///
/// The activation is the other file's function and this file keeps no copy of it: a
/// second copy of a function is how the cap lived past the day it stopped being true -
/// the copy here clamped at 64 while the size of one embedded token is 144, so every cell
/// arrived at the cap and the layer had no gradient. The mix is this pass's own shape: the
/// state is a `WIDTH x WIDTH` matrix, so the product is `matmul_eis`.
fn block(state: &[Eis]) -> Option<Vec<Eis>> {
    let mixed = matmul_eis(state, &LAYER, WIDTH)?;
    let mut out = Vec::new();
    for (y, x) in mixed.iter().zip(state.iter()) {
        let fired = crate::ops::quadratic_with_linear(y.norm()?, crate::block::ACT_SHIFT)?;
        out.push(Eis::new(fired, 0).checked_add(*x)?);
    }
    Some(out)
}

/// What the activation did to the state, before the residual carried it.
///
/// [`Pass::state`] is the activation plus the residual, so the state cannot say whether
/// the activation itself was flat. This runs the pass's own stages up to the block's mix
/// and reports the sizes the activation wrote.
///
/// `clamped` counts the cells a cap held down. The tree has no cap any more, so it is
/// zero by construction and it is printed anyway: a saturated stage prints its whole
/// width there, and that number is the one this file used to hide.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Activation {
    /// How many cells the activation wrote.
    pub cells: usize,
    /// The smallest size it let through.
    pub min: i64,
    /// The largest size it let through.
    pub max: i64,
    /// How many different sizes it wrote: one is a flat stage.
    pub distinct: usize,
    /// How many cells a cap held down.
    pub clamped: usize,
}

/// The activation's own numbers for a pass over `tokens`.
///
/// `None` when the pass refuses at any stage before the activation, which is the same
/// refusal [`forward`] gives.
pub fn activation(tokens: &[u8]) -> Option<Activation> {
    let (carried, _) = carried_state(tokens)?;
    let mixed = matmul_eis(&carried, &LAYER, WIDTH)?;
    let mut sizes = Vec::new();
    for z in &mixed {
        sizes.push(crate::ops::quadratic_with_linear(z.norm()?, crate::block::ACT_SHIFT)?);
    }
    let min = *sizes.iter().min()?;
    let max = *sizes.iter().max()?;
    let cells = sizes.len();
    // The list is sorted where it stands: `min` and `max` are taken above, and what is
    // left to read is how many values there are and how many of them are distinct.
    sizes.sort_unstable();
    sizes.dedup();
    Some(Activation { cells, min, max, distinct: sizes.len(), clamped: 0 })
}

/// The state's diagonal: each token's point as the rope left it, which is what the head
/// weighs as its values.
fn values_of(state: &[Eis]) -> Option<Vec<Eis>> {
    let mut values = Vec::new();
    for i in 0..WIDTH {
        values.push(*state.get(i.checked_mul(WIDTH)?.checked_add(i)?)?);
    }
    Some(values)
}

/// The stream the block reads, and the head's answer that went into it.
///
/// The values the head weighs are the state's diagonal before the answer is added, so the
/// head reads what the rope left and not what it found.
fn carried_state(tokens: &[u8]) -> Option<(Vec<Eis>, Attention)> {
    if tokens.len() != WIDTH {
        return None;
    }
    let state = roped_state(tokens)?;
    let values = values_of(&state)?;
    let attended = attention::attend(&state, &KEYS, &values, WIDTH)?;
    // The head's answer goes back into the stream at the first cell, which is how a
    // residual stream carries what a head found.
    let mut carried = state;
    let first = carried.first_mut()?;
    *first = first.checked_add(attended.out)?;
    Some((carried, attended))
}

/// The head's weights for a pass over `tokens`, row-major over the pairs.
///
/// The weights are the head's whole opinion: they are what the average is a proportion of,
/// so printing them is how a reader sees whether the head reads its input. Three different
/// inputs with one weight vector is a head that does not.
pub fn head_weights(tokens: &[u8]) -> Option<Vec<i64>> {
    if tokens.len() != WIDTH {
        return None;
    }
    let state = roped_state(tokens)?;
    let scored = attention::scores(&state, &KEYS, WIDTH)?;
    let (weights, _) = attention::weights(&scored)?;
    Some(weights)
}

/// One pass over `WIDTH` tokens.
///
/// `None` when the token count is not [`WIDTH`], and when any stage refuses - a product
/// that leaves `i64`, a head with no weight, a matrix that does not fit. There is no
/// partial answer: a pass that could not finish is not a pass with some numbers in it.
pub fn forward(tokens: &[u8]) -> Option<Pass> {
    let (carried, attended) = carried_state(tokens)?;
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

    const A: [u8; WIDTH] = [1, 3, 5, 7];
    const B: [u8; WIDTH] = [2, 4, 0, 6];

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
        assert_eq!(forward(&[1, 2, 3]), None);
        assert_eq!(forward(&[]), None);
    }

    #[test]
    fn every_stage_answered_and_the_state_is_whole() {
        let pass = forward(&A);
        assert!(pass.is_some());
        if let Some(pass) = pass {
            assert_eq!(pass.state.len(), WIDTH * WIDTH, "the state is a full matrix");
            assert!(pass.attended.total > 0, "a head that answered had weight");
            // The activation is a polynomial and not a clamp, so nothing is held down:
            // the cells vary, and none of them sits at a cap. A saturated stage would
            // write one size for every cell, and the distinct count is what catches it.
            let fired = activation(&A).expect("the activation answers");
            assert_eq!(fired.cells, WIDTH * WIDTH, "one size per cell");
            assert_eq!(fired.clamped, 0, "no cell is held at a cap");
            assert!(fired.distinct > 1, "the activation is not one value repeated: {fired:?}");
            assert!(fired.max > fired.min, "the sizes are not all equal: {fired:?}");
        }
    }

    /// The queries do not sum to the origin, and that is why the head can answer at all.
    ///
    /// A window of three positions is a complete cycle of the cube root of unity: the three
    /// points sum to the origin whatever the tokens are, so the head's columns come out
    /// equal and its average is the plain mean of a set that sums to zero - it answered
    /// `(0, 0)` for every input the tree had. Four positions repeat one exponent, the sum is
    /// not zero, and the columns can differ. This test is the one that keeps the window from
    /// going back to three.
    #[test]
    fn the_queries_do_not_sum_to_the_origin() {
        for tokens in [&A[..], &B[..], &[0u8, 0, 0, 0][..]] {
            let state = roped_state(tokens).expect("a roped state");
            let mut sum = Eis::ZERO;
            for i in 0..WIDTH {
                let query = state[i * WIDTH + i];
                sum = sum.checked_add(query).expect("a sum");
            }
            assert_ne!(sum, Eis::ZERO, "the queries at {tokens:?} sum to the origin");
        }
    }

    /// The pass is arithmetic over the ring and nothing else: the readout of the zero
    /// token is a point, and a token that is one unit further along turns it.
    #[test]
    fn the_readout_moves_with_the_token() {
        let first = forward(&[0, 0, 0, 0]);
        let second = forward(&[1, 0, 0, 0]);
        assert!(first.is_some() && second.is_some());
        if let (Some(a), Some(b)) = (first, second) {
            assert_ne!(a.readout, b.readout);
        }
    }
}
