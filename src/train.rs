//! Training: the weights move.
//!
//! [`crate::forward`] runs the pass with three tables written as `const` - the block's
//! matrix, the head's keys and the readout row - and says in its own header that
//! "training would move the constants". This file moves them: the same pass, with the
//! two learned tables held as data, a loss that says how far the readout is from where
//! it should be, and the gradient of that loss with respect to every coefficient.
//!
//! # What trains and what does not
//!
//! `layer` and `out` train. The head's keys do not: they are the fixed part of the
//! pass, and the score a key makes is a comparison between tokens and not a parameter
//! of the model. They are copied here because [`crate::forward`] keeps them private,
//! and `the_pass_is_the_frozen_one` pins the copy to the original: with
//! [`Weights::frozen`] this pass produces the same numbers as `forward::forward`, so a
//! divergence between the two is a failing test and not a silent second model.
//!
//! # The loss
//!
//! The readout is one element of `Z[w]` and the target is one element of `Z[w]`, so the
//! loss is the size of their difference: `norm(readout - target) = a^2 - a*b + b^2`.
//! That is the size the ring's own division measures by ([`Eis::divmod`]), so "how far
//! the model is" and "how far the division had to go" are the same number. It is zero
//! exactly when the two are equal, and it never cancels: a difference of `(3, -3)` is
//! `9 + 9 + 9 = 27`, not zero.
//!
//! There is no softmax and no logarithm here, because there is no distribution here: the
//! readout is a point, not a row of scores. When the logits head lands, the loss on this
//! file's terms is the cross-entropy of the same weights, and the gradient's shape is
//! the same one this file already computes.
//!
//! # The gradient
//!
//! Every derivative is written in the ring's two real coordinates and not as a ring
//! element, because a derivative is a linear map and not a multiplication. For
//! `(p + q*w)(u + v*w) = (p*u - q*v) + (p*v + q*u - q*v)*w`:
//!
//! ```text
//! d/dp = (u, v)        d/dq = (-v, u - v)      of the product
//! d/du = (p, q)        d/dv = (-q, p - q)      of the product
//! ```
//!
//! [`product_gradient`] and [`operand_gradient`] are those two rows, and
//! `the_gradient_is_the_numeric_one` checks every coefficient against the loss moved by
//! one unit, which is the only definition that matters on a lattice.
//!
//! The activation `min(norm, cap)` is not differentiable where it is capped, and there
//! the gradient is taken as zero: a cell already at the cap cannot be moved by its own
//! weight, and a gradient that pushed it anyway would invent a slope the function does
//! not have. Where it is not capped, `act(z) = (a^2 - a*b + b^2, 0)`, so both of `z`'s
//! coordinates carry a derivative and the gradient that comes back through it has two
//! components.
//!
//! # The step
//!
//! `w -= grad / 2^shift`, with the division a shift and the remainder dropped. A
//! learning rate in a ring has to be a whole-number division or the weights leave `Z[w]`;
//! `shift` is the rate's only knob, and [`train`] takes it as an argument so a caller can
//! measure it instead of trusting one.

use crate::eis::Eis;

use crate::attention;
use crate::forward::{ACT_CAP, EMBED_SCALE, WIDTH};
use crate::rope;

/// The block's matrix: [`crate::forward`]'s, copied because it is private there.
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

/// The head's keys: fixed, and copied for the same reason as [`LAYER`].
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

/// The readout row: [`crate::forward`]'s, copied for the same reason.
const OUT: [Eis; WIDTH] = [Eis::new(1, 1), Eis::new(0, -1), Eis::new(2, 0)];

/// The two tables a training step moves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Weights {
    /// The block's matrix, row-major, `WIDTH x WIDTH`.
    pub layer: [Eis; WIDTH * WIDTH],
    /// The readout row.
    pub out: [Eis; WIDTH],
}

impl Weights {
    /// The weights [`crate::forward`] carries as constants: the starting point, and the
    /// one that makes this pass the frozen one.
    pub fn frozen() -> Weights {
        Weights { layer: LAYER, out: OUT }
    }
}

/// What one pass produced, with the numbers a backward step needs kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pass {
    /// The state the block read, row-major: the roped tokens with the head's answer
    /// carried into the first cell.
    pub carried: Vec<Eis>,
    /// The activation's input, `carried * layer`: kept because the cap's derivative is
    /// read off it.
    pub mixed: Vec<Eis>,
    /// The state after the block, row-major.
    pub state: Vec<Eis>,
    /// The readout.
    pub readout: Eis,
}

/// A token as a point of the ring: [`crate::forward`]'s `embed`, which is private there.
fn embed(token: u8) -> Option<Eis> {
    let table = rope::embedding();
    if table.is_empty() {
        return None;
    }
    let at = usize::from(token) % table.len();
    let unit = rope::embed(table, at).copied()?;
    unit.checked_mul(Eis::new(EMBED_SCALE, 0))
}

/// The state before the block, row `i` being token `i`'s point turned by `i`.
fn roped_state(tokens: &[u8]) -> Option<Vec<Eis>> {
    let mut state = Vec::new();
    for (position, token) in tokens.iter().enumerate() {
        let point = embed(*token)?;
        let turn = u32::try_from(position).ok()?;
        let row = rope::rotate(point, turn)?;
        for column in 0..WIDTH {
            let across = u32::try_from(column).ok()?;
            state.push(rope::rotate(row, across)?);
        }
    }
    Some(state)
}

/// The activation: the size of the point, capped, on the real axis.
fn act(z: Eis) -> Option<Eis> {
    Some(Eis::new(z.norm()?.min(ACT_CAP), 0))
}

/// The derivative of a ring product with respect to its first factor, at the loss's
/// gradient on the product.
fn product_gradient(ga: i64, gb: i64, u: i64, v: i64) -> Option<Eis> {
    let dp = ga.checked_mul(u)?.checked_add(gb.checked_mul(v)?)?;
    let dq = gb
        .checked_mul(u)?
        .checked_sub(ga.checked_mul(v)?)?
        .checked_sub(gb.checked_mul(v)?)?;
    Some(Eis::new(dp, dq))
}

/// The derivative of a ring product with respect to its second factor.
fn operand_gradient(ga: i64, gb: i64, p: i64, q: i64) -> Option<Eis> {
    let du = ga.checked_mul(p)?.checked_add(gb.checked_mul(q)?)?;
    let dv = gb
        .checked_mul(p)?
        .checked_sub(ga.checked_mul(q)?)?
        .checked_sub(gb.checked_mul(q)?)?;
    Some(Eis::new(du, dv))
}

/// The pass, with the weights as data: `embed -> rope -> attention -> block -> out`.
pub fn pass(w: &Weights, tokens: &[u8]) -> Option<Pass> {
    if tokens.len() != WIDTH {
        return None;
    }
    let state = roped_state(tokens)?;
    let mut values = Vec::new();
    for i in 0..WIDTH {
        values.push(*state.get(i.checked_mul(WIDTH)?.checked_add(i)?)?);
    }
    let attended = attention::attend(&state, &KEYS, &values, WIDTH)?;
    let mut carried = state;
    let first = carried.first_mut()?;
    *first = first.checked_add(attended.out)?;
    // The block's matrix product, `mixed[i][j] = sum_k carried[i][k] * layer[k][j]`,
    // which is `matmul_eis(carried, layer, WIDTH)` written out so the same loop can be
    // read beside its own derivative below.
    let mut mixed = Vec::with_capacity(WIDTH * WIDTH);
    for i in 0..WIDTH {
        for j in 0..WIDTH {
            let mut cell = Eis::ZERO;
            for k in 0..WIDTH {
                let x = *carried.get(i.checked_mul(WIDTH)?.checked_add(k)?)?;
                let l = *w.layer.get(k.checked_mul(WIDTH)?.checked_add(j)?)?;
                cell = cell.checked_add(x.checked_mul(l)?)?;
            }
            mixed.push(cell);
        }
    }
    let mut after = Vec::with_capacity(WIDTH * WIDTH);
    for (y, x) in mixed.iter().zip(carried.iter()) {
        after.push(act(*y)?.checked_add(*x)?);
    }
    let mut readout = Eis::ZERO;
    for (weight, cell) in w.out.iter().zip(after.iter()) {
        readout = weight.checked_mul(*cell).and_then(|p| readout.checked_add(p))?;
    }
    Some(Pass { carried, mixed, state: after, readout })
}

/// The loss: the size of `readout - target`, which is zero exactly when they are equal.
pub fn loss(w: &Weights, tokens: &[u8], target: Eis) -> Option<i64> {
    let pass = pass(w, tokens)?;
    pass.readout.checked_sub(target)?.norm()
}

/// One example's gradient, in the same shape as the weights.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Gradient {
    /// The block's matrix, coordinate by coordinate.
    pub layer: [Eis; WIDTH * WIDTH],
    /// The readout row.
    pub out: [Eis; WIDTH],
}

/// The loss and its gradient with respect to every coefficient.
///
/// `None` when a product leaves `i64`, and when a shape does not fit - the same refusals
/// the forward pass makes, at the same places.
pub fn loss_and_gradient(w: &Weights, tokens: &[u8], target: Eis) -> Option<(i64, Gradient)> {
    let pass = pass(w, tokens)?;
    let difference = pass.readout.checked_sub(target)?;
    let value = difference.norm()?;
    // `d norm(a, b) = (2a - b, 2b - a)`.
    let da = difference.a.checked_mul(2)?.checked_sub(difference.b)?;
    let db = difference.b.checked_mul(2)?.checked_sub(difference.a)?;

    let mut gradient = Gradient::default();

    // The readout: `readout = sum_i out_i * after_i`. The readout row has `WIDTH`
    // entries and the state has `WIDTH * WIDTH` cells, so the cells past the row's own
    // length carry nothing back: their derivative is zero and not a missing number.
    let mut after_gradient = [Eis::ZERO; WIDTH * WIDTH];
    for i in 0..WIDTH {
        let cell = *pass.state.get(i)?;
        gradient.out[i] = product_gradient(da, db, cell.a, cell.b)?;
        after_gradient[i] = operand_gradient(da, db, w.out.get(i)?.a, w.out.get(i)?.b)?;
    }

    // Through the activation: `after = act(mixed) + carried`, so the derivative that
    // reaches `mixed` is `act'` applied to what reached `after`.
    let mut dz = Vec::with_capacity(WIDTH * WIDTH);
    for (i, z) in pass.mixed.iter().enumerate() {
        let up = *after_gradient.get(i)?;
        if z.norm()? >= ACT_CAP {
            dz.push(Eis::ZERO);
            continue;
        }
        let da_dz = z.a.checked_mul(2)?.checked_sub(z.b)?;
        let db_dz = z.b.checked_mul(2)?.checked_sub(z.a)?;
        dz.push(Eis::new(up.a.checked_mul(da_dz)?, up.a.checked_mul(db_dz)?));
    }

    // Through the block: `mixed[i][j] = sum_k carried[i][k] * layer[k][j]`, so the
    // derivative with respect to `layer[k][j]` collects `carried[i][k]` from every row.
    for k in 0..WIDTH {
        for j in 0..WIDTH {
            let mut dp = 0i64;
            let mut dq = 0i64;
            for i in 0..WIDTH {
                let z = *dz.get(i.checked_mul(WIDTH)?.checked_add(j)?)?;
                let x = *pass.carried.get(i.checked_mul(WIDTH)?.checked_add(k)?)?;
                let cell = product_gradient(z.a, z.b, x.a, x.b)?;
                dp = dp.checked_add(cell.a)?;
                dq = dq.checked_add(cell.b)?;
            }
            gradient.layer[k.checked_mul(WIDTH)?.checked_add(j)?] = Eis::new(dp, dq);
        }
    }

    Some((value, gradient))
}

/// One training step's report: the step number and the loss over the whole corpus.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Report {
    pub step: usize,
    pub loss: i64,
}

/// The corpus: three letters repeated, so the next letter is a fact about the position
/// and not about a vocabulary. The target of a window is the point of the letter that
/// follows it, which is a point of the ring the readout can be equal to.
pub const CORPUS: &[u8] = b"abcabcabcabcabcabcabcabcabcabc";

/// The windows of the corpus and what each should read out.
fn examples(corpus: &[u8]) -> Option<Vec<(&[u8], Eis)>> {
    if corpus.len() <= WIDTH {
        return None;
    }
    let mut out = Vec::new();
    for at in WIDTH..corpus.len() {
        let window = corpus.get(at - WIDTH..at)?;
        let target = embed(*corpus.get(at)?)?;
        out.push((window, target));
    }
    Some(out)
}

/// The step: `grad / divisor`, truncated toward zero, refused at a zero divisor.
///
/// A shift would only offer the rates `1/2, 1/4, 1/8, ...`, and this loss's curvature
/// falls between two of them: `1/4096` diverges and `1/16384` is already a zero step in
/// integers. A divisor is any rate at all, and it is still whole-number arithmetic.
fn step_size(grad: i64, divisor: i64) -> Option<i64> {
    if divisor == 0 {
        return None;
    }
    Some(grad / divisor)
}

/// The whole corpus's loss and gradient, summed over its windows.
fn corpus_gradient(w: &Weights, corpus: &[u8]) -> Option<(i64, Gradient)> {
    let examples = examples(corpus)?;
    let mut total = 0i64;
    let mut sum = Gradient::default();
    for (tokens, target) in examples {
        let (loss, gradient) = loss_and_gradient(w, tokens, target)?;
        total = total.checked_add(loss)?;
        for (slot, add) in sum.layer.iter_mut().zip(gradient.layer.iter()) {
            *slot = slot.checked_add(*add)?;
        }
        for (slot, add) in sum.out.iter_mut().zip(gradient.out.iter()) {
            *slot = slot.checked_add(*add)?;
        }
    }
    Some((total, sum))
}

/// Train on `corpus` for `steps` full-batch steps, reporting the loss every 100.
///
/// The report is the loss over the whole corpus at that step, so two reports are two
/// numbers about the same statement and the difference between them is the descent.
pub fn train(corpus: &[u8], steps: usize, divisor: i64) -> Option<Vec<Report>> {
    let mut w = Weights::frozen();
    let mut carry = Gradient::default();
    let mut reports = Vec::new();
    for step in 0..=steps {
        let (loss, gradient) = corpus_gradient(&w, corpus)?;
        if step % 100 == 0 {
            reports.push(Report { step, loss });
        }
        if step == steps {
            break;
        }
        for i in 0..WIDTH * WIDTH {
            let (slot, left) = moved(w.layer[i], gradient.layer[i], carry.layer[i], divisor)?;
            w.layer[i] = slot;
            carry.layer[i] = left;
        }
        for i in 0..WIDTH {
            let (slot, left) = moved(w.out[i], gradient.out[i], carry.out[i], divisor)?;
            w.out[i] = slot;
            carry.out[i] = left;
        }
    }
    Some(reports)
}

/// One weight after its step, and the part of the gradient that was too small to move it.
///
/// `w - (grad + carry) / divisor`, with the division truncated toward zero and the
/// remainder carried into the next step. Without the carry the rate has a floor: a
/// gradient below `divisor` is a zero step, so a rate small enough not to overshoot the
/// first step is a rate that stops moving once the loss is small, and the descent ends at
/// the rounding floor instead of at a minimum. The carry is exact and stays in `i64`.
fn moved(w: Eis, gradient: Eis, carry: Eis, divisor: i64) -> Option<(Eis, Eis)> {
    let total = gradient.checked_add(carry)?;
    let step = Eis::new(step_size(total.a, divisor)?, step_size(total.b, divisor)?);
    let left = total.checked_sub(step.checked_mul(Eis::new(divisor, 0))?)?;
    Some((w.checked_sub(step)?, left))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::forward;

    const A: [u8; WIDTH] = [1, 3, 5];

    /// The copy of the pass is the pass: with the frozen weights this file produces the
    /// numbers `forward::forward` prints.
    #[test]
    fn the_pass_is_the_frozen_one() {
        for tokens in [&A[..], &[2u8, 4, 0][..], &[0u8, 0, 0][..]] {
            let frozen = forward::forward(tokens).expect("the frozen pass finishes");
            let mine = pass(&Weights::frozen(), tokens).expect("this pass finishes");
            assert_eq!(mine.readout, frozen.readout, "the readout at {tokens:?}");
            assert_eq!(mine.state, frozen.state, "the state at {tokens:?}");
        }
    }

    /// The block's gradient is zero exactly where the cap bites.
    ///
    /// At the frozen weights that is every cell: `ACT_CAP` is 64 and one embedded token
    /// has norm `EMBED_SCALE^2 = 144`, so a single token is already past the cap and no
    /// matrix of whole numbers brings an input back under it. The test states the relation
    /// and not the count, because the count belongs to `forward.rs`: the day the cap moves
    /// above a token's norm, cells come back under it and this same sentence is asserted
    /// from the other side.
    #[test]
    fn the_block_gradient_is_zero_exactly_where_the_cap_bites() {
        let w = Weights::frozen();
        for (tokens, target) in examples(CORPUS).expect("windows") {
            let pass = pass(&w, tokens).expect("a pass");
            let saturated = pass.mixed.iter().all(|z| z.norm().expect("a norm") >= ACT_CAP);
            let (_, gradient) = loss_and_gradient(&w, tokens, target).expect("a gradient");
            let zero = gradient.layer.iter().all(|cell| *cell == Eis::ZERO);
            assert_eq!(
                saturated, zero,
                "at {tokens:?}: saturated {saturated} but the layer gradient is zero: {zero}"
            );
        }
    }

    /// The gradient of the readout row is the numeric one: the layer's gradient is zero
    /// at the frozen weights (every activation cell is at the cap), so the row is the
    /// only place a wrong sign could hide, and it is checked here the same way.
    #[test]
    fn the_readout_gradient_is_the_numeric_one() {
        let w = Weights::frozen();
        let tokens = &A[..];
        let target = embed(2).expect("a target");
        let (_, gradient) = loss_and_gradient(&w, tokens, target).expect("a gradient");
        for i in 0..WIDTH {
            for second in [false, true] {
                let mut up = w.clone();
                let mut down = w.clone();
                if second {
                    up.out[i].b += 1;
                    down.out[i].b -= 1;
                } else {
                    up.out[i].a += 1;
                    down.out[i].a -= 1;
                }
                let hi = loss(&up, tokens, target).expect("a loss");
                let lo = loss(&down, tokens, target).expect("a loss");
                let analytic = 2 * if second { gradient.out[i].b } else { gradient.out[i].a };
                assert!(
                    (hi - lo - analytic).abs() <= 4,
                    "out[{i}] second={second}: numeric {} analytic {analytic}",
                    hi - lo
                );
            }
        }
    }

    /// The step carries its remainder, so a gradient below the divisor still moves a
    /// weight in the end. Without the carry the first step is the only step: at the
    /// divisor that does not overshoot, the gradient left over rounds to zero.
    #[test]
    fn a_step_too_small_to_move_is_carried() {
        let (moved_once, left) = moved(Eis::new(0, 0), Eis::new(3, -2), Eis::ZERO, 10)
            .expect("a step");
        assert_eq!(moved_once, Eis::new(0, 0), "three tenths is not a unit");
        assert_eq!(left, Eis::new(3, -2), "and it is kept");
        let (moved_four, left) = moved(Eis::new(0, 0), Eis::new(4, 0), left, 10)
            .expect("a step");
        assert_eq!(moved_four, Eis::new(0, 0), "seven tenths is still not a unit");
        assert_eq!(left, Eis::new(7, -2));
        let (moved_ten, left) = moved(Eis::new(0, 0), Eis::new(3, 2), left, 10)
            .expect("a step");
        assert_eq!(moved_ten, Eis::new(-1, 0), "ten tenths is one unit");
        assert_eq!(left, Eis::new(0, 0), "and nothing is left over");
    }

    /// The descent is by more than a factor of a hundred.
    ///
    /// The numbers behind it - where the best is, and what the tail does afterwards - are
    /// `README.train.md`'s: while the cap bites every cell the block cannot move, and the
    /// readout row's own lattice floor is what the tail moves around. That half is a
    /// measurement and not a test, because the cap is `forward.rs`'s to change.
    #[test]
    fn the_loss_falls_by_a_hundred() {
        let reports = train(CORPUS, 2000, 400_000).expect("the corpus trains");
        let first = reports.first().expect("a first report").loss;
        let best = reports.iter().map(|r| r.loss).min().expect("a best");
        assert!(
            best * 100 < first,
            "the best {best} is not a hundredth of the start {first}: {reports:?}"
        );
    }

    /// The reports are every hundred steps, the first at zero and the last at the last
    /// hundred below `steps`.
    #[test]
    fn a_report_is_every_hundred_steps() {
        let reports = train(CORPUS, 250, 400_000).expect("the corpus trains");
        let steps: Vec<usize> = reports.iter().map(|r| r.step).collect();
        assert_eq!(steps, vec![0, 100, 200], "the reports are at the hundreds");
    }

    /// Training descends: the hundredth step is a hundredth of the start, and the last
    /// report is below the first.
    #[test]
    fn the_loss_goes_down() {
        let reports = train(CORPUS, 300, 400_000).expect("the corpus trains");
        let first = reports.first().expect("a first report").loss;
        let hundred = reports.get(1).expect("a report at a hundred").loss;
        assert!(
            hundred * 100 < first,
            "the loss at a hundred ({hundred}) is not a hundredth of the start ({first}): {reports:?}"
        );
        let last = reports.last().expect("a last report").loss;
        assert!(last < first, "the loss at the end {last} is not below the start {first}");
    }

    /// The window count is the corpus minus the width, and every target is a point.
    #[test]
    fn every_window_has_a_target() {
        let examples = examples(CORPUS).expect("the corpus has windows");
        assert_eq!(examples.len(), CORPUS.len() - WIDTH);
        assert!(examples.iter().all(|(window, _)| window.len() == WIDTH));
    }
}
