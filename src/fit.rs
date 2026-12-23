//! The training step: the embedding moves, and the corpus says whether it moved the right way.
//!
//! The loss is the pass's own number - `own - logit[target]`, the distance from the state to
//! the address of the token that should come next - summed over every window of the corpus.
//! It is an integer, so a step of one unit is a real difference and not an estimate of a
//! limit: `(L(w + 1) - L(w - 1)) / 2` is the exact slope of this function over that step,
//! and it is what [`gradient`] measures for each of the embedding's thirty-two numbers.
//!
//! # The governor
//!
//! A step is `w <- w - divmod(grad, rate).0`: the quotient is the nearest whole number to
//! `grad / rate`, so a large gradient takes a large step and a small one takes a small step,
//! and no step is ever a fraction. `rate` starts at the largest coordinate of the gradient
//! over [`TARGET`], which is the gradient's own scale and not the loss's - the two have no
//! reason to be proportional.
//!
//! A step is accepted only when the corpus's loss does not increase. If it does, `rate`
//! doubles and the step is tried again, eight times; a step whose eight attempts all fail is
//! a flat step, and it is counted and reported. A run that reports flat steps is telling the
//! truth about a rate that is too small, and a run whose loss is at [`crate::fit::floor`] at
//! step zero has a rate that is too small to move anything at all.

use crate::model::{Model, Trace, SLOTS, token_address};
use crate::eis::Eis;

/// How far a step is asked to move the widest coordinate, in the units the embedding counts
/// in: `rate = max |grad| / TARGET`, so the widest coordinate moves by `TARGET` and every
/// other one moves by its own share. The embedding's points are at most one hundred and
/// twenty-eight in magnitude, so a step of eight is a step and not a jump.
pub const TARGET: i64 = 8;

/// The state's own size at the last position of a window, averaged over the corpus.
///
/// A step's size has to be stated against something the model measures, and the state's own
/// norm is that thing: it is the scale everything in the pass is read at.
pub fn own_of(m: &Model, corpus: &[u8]) -> Option<i64> {
    let width = crate::model::WIDTH_TOKENS;
    if corpus.len() <= width {
        return None;
    }
    let mut total = 0i64;
    let mut n = 0i64;
    for start in 0..(corpus.len() - width) {
        let tokens: Vec<u32> = corpus[start..start + width].iter().map(|b| u32::from(*b)).collect();
        let mut trace = Trace::default();
        m.forward(&tokens, &mut trace)?;
        total = total.checked_add(trace.own)?;
        n += 1;
    }
    total.checked_div(n)
}

/// What a run spent, in the numbers a reader needs to judge it.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Report {
    /// How many steps were offered.
    pub steps: usize,
    /// How many were accepted: the corpus's loss did not increase.
    pub accepted: usize,
    /// How many were refused once and then accepted at a larger rate.
    pub refused: usize,
    /// How many were refused at every rate the governor has.
    pub flat: usize,
    /// The corpus's loss before the first step.
    pub first: i64,
    /// The corpus's loss after the last accepted step.
    pub last: i64,
    /// The state's own size at the start of the run, averaged over the windows.
    pub own: i64,
    /// How far that own size moved over the run: `own_end - own`.
    pub moved: i64,
}

/// The corpus's loss: the distance from each window's state to its target's address.
///
/// `None` when a window does not run, and when the sum leaves `i64`.
pub fn loss(m: &Model, corpus: &[u8]) -> Option<i64> {
    let width = crate::model::WIDTH_TOKENS;
    if corpus.len() <= width {
        return None;
    }
    let mut total = 0i64;
    for start in 0..(corpus.len() - width) {
        let tokens: Vec<u32> = corpus[start..start + width].iter().map(|b| u32::from(*b)).collect();
        let target = usize::from(corpus[start + width]);
        let mut trace = Trace::default();
        let logits = m.forward(&tokens, &mut trace)?;
        let logit = *logits.get(target)?;
        total = total.checked_add(trace.own.checked_sub(logit)?)?;
    }
    Some(total)
}

/// The hinge the run measures: for each window, how far the target's address is behind the
/// best of the others, and only the part of that above zero is a loss.
///
/// `D(x, a) = own - logit` for every token, and `own` is the same number for all of them, so
/// the difference the hinge needs is `logit[runner] - logit[target]` - no norm, no distance,
/// and no second pass. A window whose target already leads by the margin costs nothing and
/// its gradient is zero; that is the whole point of the change: a loss that can be lowered by
/// moving the state towards the middle of the addresses teaches the model to say nothing.
///
/// Answers `(loss, satisfied, windows)`: how much is owed, how many windows already lead by
/// the margin, and how many windows there are.
pub fn hinge(m: &Model, corpus: &[u8], margin: i64) -> Option<(i64, usize, usize)> {
    let width = crate::model::WIDTH_TOKENS;
    if corpus.len() <= width {
        return None;
    }
    let mut total = 0i64;
    let mut satisfied = 0usize;
    let mut windows = 0usize;
    for start in 0..(corpus.len() - width) {
        let tokens: Vec<u32> = corpus[start..start + width].iter().map(|b| u32::from(*b)).collect();
        let target = usize::from(corpus[start + width]);
        let mut trace = Trace::default();
        let logits = m.forward(&tokens, &mut trace)?;
        let best = *logits.get(target)?;
        let mut runner = i64::MIN;
        for (r, &v) in logits.iter().enumerate() {
            if r != target {
                runner = runner.max(v);
            }
        }
        let owe = runner.checked_sub(best)?.checked_add(margin)?;
        if owe <= 0 {
            satisfied += 1;
        } else {
            total = total.checked_add(owe)?;
        }
        windows += 1;
    }
    Some((total, satisfied, windows))
}

/// The weights a block has, by index: the six matrices a pass multiplies with.
///
/// `0..=3` are the four `D x D` projections, `4` is the feed-forward up and `5` the
/// feed-forward down. They are the numbers a pass cannot separate windows without, and the
/// embedding is a shift that moves all of them together.
pub fn block_weights(b: &crate::model::Block, which: usize) -> Option<&Vec<i16>> {
    match which {
        0 => Some(&b.wq.q),
        1 => Some(&b.wk.q),
        2 => Some(&b.wv.q),
        3 => Some(&b.wo.q),
        4 => Some(&b.wu.q),
        5 => Some(&b.wd.q),
        _ => None,
    }
}

/// The same six, mutably.
pub fn block_weights_mut(b: &mut crate::model::Block, which: usize) -> Option<&mut Vec<i16>> {
    match which {
        0 => Some(&mut b.wq.q),
        1 => Some(&mut b.wk.q),
        2 => Some(&mut b.wv.q),
        3 => Some(&mut b.wo.q),
        4 => Some(&mut b.wu.q),
        5 => Some(&mut b.wd.q),
        _ => None,
    }
}

/// The hinge's slope at every weight of the first block, measured one unit at a time.
///
/// Three thousand numbers, two evaluations each, over the corpus's windows: this is the
/// measurement the dual numbers are meant to replace, and it is here to answer one question
/// before they are written - whether a block has a direction that lowers the hinge at all.
pub fn block_gradient(m: &Model, corpus: &[u8], margin: i64) -> Option<Vec<(usize, usize, i64)>> {
    let mut out = Vec::new();
    let mut probe = m.clone_for_fit();
    for which in 0..6usize {
        let len = block_weights(probe.blocks.first()?, which)?.len();
        for idx in 0..len {
            let base = *block_weights(probe.blocks.first()?, which)?.get(idx)?;
            let up = i16::try_from(i64::from(base).checked_add(1)?).ok()?;
            *block_weights_mut(probe.blocks.first_mut()?, which)?.get_mut(idx)? = up;
            let loss_up = hinge(&probe, corpus, margin)?.0;
            let down = i16::try_from(i64::from(base).checked_sub(1)?).ok()?;
            *block_weights_mut(probe.blocks.first_mut()?, which)?.get_mut(idx)? = down;
            let loss_down = hinge(&probe, corpus, margin)?.0;
            *block_weights_mut(probe.blocks.first_mut()?, which)?.get_mut(idx)? = base;
            out.push((which, idx, loss_up.checked_sub(loss_down)?.checked_div(2)?));
        }
    }
    Some(out)
}

/// The hinge's slope at every weight of the first block, from one pass a window.
///
/// The same number [`block_gradient`] measures with two evaluations a weight: a window that is
/// behind by the margin has `d(owe)/d(logit[target]) = -1` and `d(owe)/d(logit[runner]) = +1`,
/// every other logit's cotangent is zero, so the window's cotangent is a vector with two
/// entries and [`crate::pass::backward`] answers all three thousand and seventy-two slopes
/// from it in one walk of the tape.
///
/// `None` when a window does not run, and at the first weight whose slope leaves the type.
pub fn backward_gradient(m: &Model, corpus: &[u8], margin: i64) -> Option<Vec<crate::pass::Grad>> {
    let width = crate::model::WIDTH_TOKENS;
    if corpus.len() <= width {
        return None;
    }
    let mut total: Vec<crate::pass::Grad> = Vec::new();
    for start in 0..(corpus.len() - width) {
        let tokens: Vec<u32> = corpus[start..start + width].iter().map(|b| u32::from(*b)).collect();
        let target = usize::from(corpus[start + width]);
        let tape = crate::pass::forward(m, &tokens)?;
        let mut runner = usize::MAX;
        let mut widest = i64::MIN;
        for (r, &v) in tape.logits.iter().enumerate() {
            if r != target && v > widest {
                widest = v;
                runner = r;
            }
        }
        if runner == usize::MAX {
            return None;
        }
        let best = *tape.logits.get(target)?;
        if widest.checked_sub(best)?.checked_add(margin)? <= 0 {
            continue;
        }
        let mut u = vec![0i64; tape.logits.len()];
        *u.get_mut(target)? = -1;
        *u.get_mut(runner)? = 1;
        let one = crate::pass::backward(&tape, &u)?;
        if total.is_empty() {
            total = vec![crate::pass::Grad::default(); one.len()];
        }
        if total.len() != one.len() {
            return None;
        }
        for (acc, v) in total.iter_mut().zip(one.iter()) {
            *acc = acc.plus(*v)?;
        }
    }
    Some(total)
}

/// The candidates of one step are evaluated in parallel lanes, not one after another.
///
/// The accepted step was the fifth attempt, which is five passes end to end. Two to four
/// candidates evaluated in one turn make the step two or three batches instead. The count is
/// bounded by registers and not by appetite: a candidate's state is two `ymm` registers, so
/// two is comfortable and four is tight, and eight is a claim nobody has measured.
///
/// Nothing here is written for it yet. What the design has to keep is that the evaluation
/// takes the state as a slice and not as one variable, so that the lanes are a second caller
/// and not a rewrite.
/// One step on the block's weights, at a rate.
pub fn block_step(m: &mut Model, grad: &[(usize, usize, i64)], rate: i64) -> Option<()> {
    for &(which, idx, g) in grad {
        let (q, _) = Eis::new(g, 0).divmod(Eis::new(rate, 0))?;
        let block = m.blocks.first_mut()?;
        let slot = block_weights_mut(block, which)?.get_mut(idx)?;
        let moved = i64::from(*slot).checked_sub(q.a)?;
        *slot = i16::try_from(moved).ok()?;
    }
    Some(())
}

/// The hinge's slope, measured the same way the distance's was: one unit up, one down.
pub fn hinge_gradient(m: &Model, corpus: &[u8], margin: i64) -> Option<Vec<(usize, usize, usize, i64)>> {
    let mut out = Vec::with_capacity(SLOTS * 4);
    let mut probe = m.clone_for_fit();
    for slot in 0..SLOTS {
        for side in 0..2usize {
            for coord in 0..2usize {
                let base = probe.embed.position[slot][side];
                probe.embed.position[slot][side] = shift_point(base, coord, 1)?;
                let up = hinge(&probe, corpus, margin)?.0;
                probe.embed.position[slot][side] = shift_point(base, coord, -1)?;
                let down = hinge(&probe, corpus, margin)?.0;
                probe.embed.position[slot][side] = base;
                out.push((slot, side, coord, up.checked_sub(down)?.checked_div(2)?));
            }
        }
    }
    Some(out)
}

/// The run on the hinge: the same governor, the loss that is owed only where a window is
/// still behind.
pub fn fit_hinge(m: &mut Model, corpus: &[u8], steps: usize, margin: i64) -> Option<Report> {
    let (first, _, _) = hinge(m, corpus, margin)?;
    let mut report = Report { steps, first, last: 0, own: own_of(m, corpus)?, ..Report::default() };
    let mut current = first;
    for _ in 0..steps {
        let grad = hinge_gradient(m, corpus, margin)?;
        let mut rate = rate_of(&grad)?;
        let mut accepted = false;
        for attempt in 0..8 {
            let mut trial = m.clone_for_fit();
            let Some(()) = step_at(&mut trial, &grad, rate) else {
                rate = rate.checked_mul(2)?;
                continue;
            };
            let Some((next, _, _)) = hinge(&trial, corpus, margin) else {
                rate = rate.checked_mul(2)?;
                continue;
            };
            if next < current {
                *m = trial;
                current = next;
                report.accepted += 1;
                if attempt > 0 {
                    report.refused += 1;
                }
                accepted = true;
                break;
            }
            rate = rate.checked_mul(2)?;
        }
        if !accepted {
            report.flat += 1;
        }
    }
    report.last = current;
    report.moved = own_of(m, corpus)?.checked_sub(report.own)?;
    Some(report)
}

/// The five numbers a block run is judged by, and the three windows closest to the margin.
///
/// Ignored: one measured gradient over three thousand weights is four and seven tenths of
/// a second, so fifty steps are minutes and not seconds. The run is chunked: `STEPS` says
/// how many steps this call takes and `/tmp/rutrix-block.txt` carries the weights from one
/// call to the next, with the count of steps already taken beside it.
///
/// `STEPS=50 rm -f /tmp/rutrix-block*.txt; cargo test --release --lib fifty_block_steps --
/// --ignored --nocapture`
#[test]
#[ignore]
fn fifty_block_steps() {
    let corpus = crate::train::scattered();
    let margin: i64 = std::env::var("MARGIN").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    let mut m = Model::seeded(7, 256, 1);
    let (mut done, mut accepted, mut flat) = (0usize, 0usize, 0usize);
    if let Ok(text) = std::fs::read_to_string("/tmp/rutrix-block.txt") {
        let nums: Vec<i64> = text.split_whitespace().filter_map(|w| w.parse().ok()).collect();
        if nums.len() == 32 + 3072 {
            for slot in 0..SLOTS {
                for side in 0..2 {
                    m.embed.position[slot][side] =
                        Eis::new(nums[slot * 4 + side * 2], nums[slot * 4 + side * 2 + 1]);
                }
            }
            let mut at = 32usize;
            for which in 0..6usize {
                let block = m.blocks.first_mut().expect("a block");
                let table = block_weights_mut(block, which).expect("a table");
                for slot in table.iter_mut() {
                    *slot = i16::try_from(*nums.get(at).expect("a weight")).expect("a weight");
                    at += 1;
                }
            }
        }
        if let Ok(count) = std::fs::read_to_string("/tmp/rutrix-block-done.txt") {
            let parts: Vec<i64> = count.split_whitespace().filter_map(|w| w.parse().ok()).collect();
            done = parts.first().copied().unwrap_or(0) as usize;
            accepted = parts.get(1).copied().unwrap_or(0) as usize;
            flat = parts.get(2).copied().unwrap_or(0) as usize;
        }
    }
    let steps: usize = std::env::var("STEPS").ok().and_then(|v| v.parse().ok()).unwrap_or(13);
    let (mut current, satisfied, windows) = hinge(&m, &corpus, margin).expect("a hinge");
    let (right, _) = correct(&m, &corpus).expect("a count");
    println!(
        "start of this chunk: done {done} · hinge {current} · satisfied {satisfied}/{windows} · accuracy {right}/{windows} · accepted {accepted} · flat {flat}"
    );
    for _step in 0..steps {
        let grad = block_gradient(&m, &corpus, margin).expect("a gradient");
        let mut rate = grad.iter().map(|&(_, _, g)| g.abs()).max().unwrap_or(1).max(1);
        let mut took = false;
        for _ in 0..8 {
            let mut trial = m.clone_for_fit();
            if block_step(&mut trial, &grad, rate).is_none() {
                rate = rate.saturating_mul(2);
                continue;
            }
            let Some((next, _, _)) = hinge(&trial, &corpus, margin) else {
                rate = rate.saturating_mul(2);
                continue;
            };
            if next < current {
                m = trial;
                current = next;
                accepted += 1;
                took = true;
                break;
            }
            rate = rate.saturating_mul(2);
        }
        if !took {
            flat += 1;
        }
        done += 1;
        println!("step {done}: hinge {current} · accepted {accepted} · flat {flat}");
    }
    let (sat, win) = hinge(&m, &corpus, margin).map(|(_, s, w)| (s, w)).expect("a hinge");
    let (acc, _) = correct(&m, &corpus).expect("a count");
    println!(
        "FIVE: hinge {current} · satisfied {sat}/{win} · accuracy {acc}/{win} · accepted {accepted} · flat {flat}"
    );

    let width = crate::model::WIDTH_TOKENS;
    let mut rows: Vec<(i64, Vec<u32>, usize, usize)> = Vec::new();
    for start in 0..(corpus.len() - width) {
        let tokens: Vec<u32> = corpus[start..start + width].iter().map(|b| u32::from(*b)).collect();
        let target = usize::from(corpus[start + width]);
        let mut trace = Trace::default();
        let logits = m.forward(&tokens, &mut trace).expect("a pass");
        let best = logits[target];
        let mut runner = usize::MAX;
        let mut at = i64::MIN;
        for (r, &v) in logits.iter().enumerate() {
            if r != target && v > at {
                at = v;
                runner = r;
            }
        }
        rows.push((at.checked_sub(best).unwrap_or(i64::MAX), tokens, target, runner));
    }
    rows.sort_by_key(|r| r.0);
    for (owe, tokens, target, runner) in rows.iter().take(3) {
        println!("closest: input {tokens:?} target {target} runner {runner} owe {owe}");
    }

    let mut out = String::new();
    for row in &m.embed.position {
        for point in row {
            out.push_str(&format!("{} {} ", point.a, point.b));
        }
    }
    for which in 0..6usize {
        let block = m.blocks.first().expect("a block");
        for &w in block_weights(block, which).expect("a table") {
            out.push_str(&format!("{w} "));
        }
    }
    std::fs::write("/tmp/rutrix-block.txt", out).expect("a checkpoint");
    std::fs::write("/tmp/rutrix-block-done.txt", format!("{done} {accepted} {flat}")).expect("a count");
}

/// The same model on a corpus that is not twenty-six windows long.
///
/// Twenty-six windows is a hundred and twenty-seven parameters a window for a model that has
/// three thousand of them, and a model that memorizes twenty-six windows has not been shown to
/// learn anything. This reads the tree's own sources as bytes - the vocabulary is two hundred
/// and fifty-six bytes, so any text is a corpus - and reports the same five numbers on it.
///
/// Ignored: a hinge over a hundred thousand windows is seconds per evaluation, and the measured
/// gradient over three thousand weights on it would be hours.
#[test]
#[ignore]
fn a_corpus_that_is_not_twenty_six_windows() {
    let mut corpus = Vec::new();
    for name in [
        "src/eis.rs",
        "src/model.rs",
        "src/fit.rs",
        "src/attn.rs",
        "src/grad.rs",
        "src/matmul.rs",
        "src/ops.rs",
        "src/train.rs",
    ] {
        if let Ok(text) = std::fs::read(name) {
            corpus.extend_from_slice(&text);
        }
    }
    let m = Model::seeded(7, 256, 1);
    let (h, sat, win) = hinge(&m, &corpus, 0).expect("a hinge");
    let (right, total) = correct(&m, &corpus).expect("a count");
    println!(
        "corpus {} bytes · windows {win} · hinge {h} · satisfied {sat}/{win} · accuracy {right}/{total}",
        corpus.len()
    );
}

/// The loss along one weight, five units each way.
///
/// The critic read this on wq, wk, wv and wd: a projection whose loss jumps and comes back
/// is a pass that rounds inside the attention, and a feed-forward whose loss is an arithmetic
/// progression is a pass that does not.
#[test]
#[ignore]
fn a_weight_moved_five_ways() {
    let corpus = crate::train::scattered();
    let m = Model::seeded(7, 256, 1);
    for which in [2usize, 5usize] {
        for idx in [0usize, 7usize] {
            let mut distance = Vec::new();
            let mut owed = Vec::new();
            for by in -5i64..=5 {
                let mut probe = m.clone_for_fit();
                let slot = block_weights_mut(probe.blocks.first_mut().expect("a block"), which)
                    .expect("a table")
                    .get_mut(idx)
                    .expect("a weight");
                *slot = i16::try_from(i64::from(*slot) + by).expect("a weight");
                distance.push(loss(&probe, &corpus).expect("a loss"));
                owed.push(hinge(&probe, &corpus, 0).expect("a hinge").0);
            }
            println!("table {which} weight {idx} distance {distance:?}");
            println!("table {which} weight {idx} hinge    {owed:?}");
        }
    }
}
/// One window moved a unit each way: the cliff, or not.
#[test]
#[ignore]
fn one_window_moved_each_way() {
    let corpus = crate::train::scattered();
    let width = crate::model::WIDTH_TOKENS;
    let tokens: Vec<u32> = corpus[0..width].iter().map(|b| u32::from(*b)).collect();
    let target = usize::from(corpus[width]);
    let mut m = Model::seeded(7, 256, 1);
    let owe = |m: &Model| -> i64 {
        let mut trace = Trace::default();
        let logits = m.forward(&tokens, &mut trace).expect("a pass");
        let best = logits[target];
        let mut runner = i64::MIN;
        for (r, &v) in logits.iter().enumerate() {
            if r != target {
                runner = runner.max(v);
            }
        }
        runner - best
    };
    let tape = crate::pass::forward(&m, &tokens).expect("a tape");
    let mut runner = usize::MAX;
    let mut widest = i64::MIN;
    for (r, &v) in tape.logits.iter().enumerate() {
        if r != target && v > widest {
            widest = v;
            runner = r;
        }
    }
    let mut u = vec![0i64; tape.logits.len()];
    u[target] = -1;
    u[runner] = 1;
    let one = crate::pass::backward(&tape, &u).expect("a backward");
    for (p, cell) in one.iter().enumerate().take(6) {
        let was = *block_weights(m.blocks.first().expect("a block"), 0).expect("a table").get(p).expect("a weight");
        *block_weights_mut(m.blocks.first_mut().expect("a block"), 0).expect("a table").get_mut(p).expect("a weight") = was + 1;
        let up = owe(&m);
        *block_weights_mut(m.blocks.first_mut().expect("a block"), 0).expect("a table").get_mut(p).expect("a weight") = was - 1;
        let down = owe(&m);
        *block_weights_mut(m.blocks.first_mut().expect("a block"), 0).expect("a table").get_mut(p).expect("a weight") = was;
        let e = cell.e;
        let slope = if e == 0 { cell.n } else { cell.n >> u32::try_from(e).expect("a scale") };
        println!("w{p}: down {down} up {up} secant {} backward {slope}", (up - down) / 2);
    }
}
/// The backward's slope is the measured slope: the same hinge, two derivations.
///
/// `block_gradient` moves one weight a unit each way and reads the difference over two;
/// `backward_gradient` walks the tape once a window. This reports how many of the three
/// thousand and seventy-two agree exactly, and how wide the ones that do not are.
#[test]
#[ignore]
fn the_backward_agrees_with_the_measured_gradient() {
    let corpus = crate::train::scattered();
    let m = Model::seeded(7, 256, 1);
    let measured = block_gradient(&m, &corpus, 0).expect("a measured gradient");
    let back = backward_gradient(&m, &corpus, 0).expect("a backward");
    assert_eq!(measured.len(), back.len(), "one number a weight");
    let mut exact = 0usize;
    let mut widest = 0i128;
    let mut widest_at = 0usize;
    for (p, &(_, _, g)) in measured.iter().enumerate() {
        let e = back[p].e;
        let left = i128::from(g) << u32::try_from(e).expect("a scale");
        let right = back[p].n;
        if left == right {
            exact += 1;
        } else {
            let d = left.checked_sub(right).expect("a difference").abs();
            if d > widest {
                widest = d;
                widest_at = p;
            }
        }
    }
    println!("exact {exact}/{} widest {widest} at {widest_at}", measured.len());
    for p in 0..6usize {
        let e = back[p].e;
        let left = i128::from(measured[p].2);
        let right = if e == 0 { back[p].n } else { back[p].n / (1i128 << u32::try_from(e).expect("a scale")) };
        println!("w{p}: measured {left} backward {right} e {e}");
    }
    let mut moved = 0usize;
    for g in back.iter() {
        if g.n != 0 {
            moved += 1;
        }
    }
    println!("the backward reaches {moved} weights");
}

/// How many windows the model answers correctly: the argmax of the logits is the target.
pub fn correct(m: &Model, corpus: &[u8]) -> Option<(usize, usize)> {
    let width = crate::model::WIDTH_TOKENS;
    if corpus.len() <= width {
        return None;
    }
    let mut right = 0usize;
    let mut total = 0usize;
    for start in 0..(corpus.len() - width) {
        let tokens: Vec<u32> = corpus[start..start + width].iter().map(|b| u32::from(*b)).collect();
        let target = usize::from(corpus[start + width]);
        let mut trace = Trace::default();
        let logits = m.forward(&tokens, &mut trace)?;
        let mut best = 0usize;
        for (i, &v) in logits.iter().enumerate() {
            if v > logits[best] {
                best = i;
            }
        }
        if best == target {
            right += 1;
        }
        total += 1;
    }
    Some((right, total))
}

/// The floor a model that learned nothing sits on: the point closest to all the addresses.
///
/// Computed from the addresses alone, so it is a property of the token space and not of a
/// run. A loss near it says the model is answering the same thing for every window.
pub fn floor() -> i64 {
    let addresses: Vec<[i64; crate::model::D]> =
        (0..crate::model::ADDRESSES).filter_map(token_address).collect();
    let mut total = 0i64;
    for j in 0..SLOTS {
        let points: Vec<(i64, i64)> = addresses.iter().map(|r| (r[2 * j], r[2 * j + 1])).collect();
        let mut best = i64::MAX;
        for a in -60..=60i64 {
            for b in -60..=60i64 {
                let mut sum = 0i64;
                for &(pa, pb) in &points {
                    let (da, db) = (a - pa, b - pb);
                    sum += da * da - da * db + db * db;
                }
                best = best.min(sum);
            }
        }
        total += best;
    }
    total
}

/// The exact slope of the loss at each of the embedding's thirty-two numbers.
///
/// One unit up and one unit down, and the difference over two: this function is an integer
/// function, so that quotient is its slope over the step and not an approximation of one.
pub fn gradient(m: &Model, corpus: &[u8]) -> Option<Vec<(usize, usize, usize, i64)>> {
    let mut out = Vec::with_capacity(SLOTS * 2 * 2);
    let mut probe = m.clone_for_fit();
    for slot in 0..SLOTS {
        for side in 0..2usize {
            for coord in 0..2usize {
                let base = probe.embed.position[slot][side];
                let up = shift_point(base, coord, 1)?;
                let down = shift_point(base, coord, -1)?;
                probe.embed.position[slot][side] = up;
                let loss_up = loss(&probe, corpus)?;
                probe.embed.position[slot][side] = down;
                let loss_down = loss(&probe, corpus)?;
                probe.embed.position[slot][side] = base;
                out.push((slot, side, coord, loss_up.checked_sub(loss_down)?.checked_div(2)?));
            }
        }
    }
    Some(out)
}

/// One coordinate of a point moved by `by`.
fn shift_point(p: Eis, coord: usize, by: i64) -> Option<Eis> {
    if coord == 0 {
        Some(Eis::new(p.a.checked_add(by)?, p.b))
    } else {
        Some(Eis::new(p.a, p.b.checked_add(by)?))
    }
}

/// The rate a step starts at: the largest coordinate of the gradient over [`TARGET`].
pub fn rate_of(grad: &[(usize, usize, usize, i64)]) -> Option<i64> {
    let mut widest = 0i64;
    for &(_, _, _, g) in grad {
        widest = widest.max(g.abs());
    }
    Some(widest.checked_div(TARGET)?.max(1))
}

/// One step at one rate: every coordinate of the embedding moved by `divmod(grad, rate)`.
fn step_at(m: &mut Model, grad: &[(usize, usize, usize, i64)], rate: i64) -> Option<()> {
    for &(slot, side, coord, g) in grad {
        let (q, _) = Eis::new(g, 0).divmod(Eis::new(rate, 0))?;
        let moved = shift_point(m.embed.position[slot][side], coord, q.a.checked_neg()?)?;
        m.embed.position[slot][side] = moved;
    }
    Some(())
}

/// The run: `steps` steps on the corpus, each accepted only if the loss did not increase.
pub fn fit(m: &mut Model, corpus: &[u8], steps: usize) -> Option<Report> {
    let mut report = Report { steps, first: loss(m, corpus)?, last: 0, own: own_of(m, corpus)?, ..Report::default() };
    let mut current = report.first;
    for _ in 0..steps {
        let grad = gradient(m, corpus)?;
        let mut rate = rate_of(&grad)?;
        let mut accepted = false;
        for attempt in 0..8 {
            let mut trial = m.clone_for_fit();
            // A step that leaves the types the pass can state is a step that was not taken:
            // it counts as a refusal at this rate and the ladder doubles it, which is what
            // the ladder is for. A run is not aborted by one step that was too large.
            let Some(()) = step_at(&mut trial, &grad, rate) else {
                rate = rate.checked_mul(2)?;
                continue;
            };
            let Some(next) = loss(&trial, corpus) else {
                rate = rate.checked_mul(2)?;
                continue;
            };
            if next < current {
                *m = trial;
                current = next;
                report.accepted += 1;
                if attempt > 0 {
                    report.refused += 1;
                }
                accepted = true;
                break;
            }
            rate = rate.checked_mul(2)?;
        }
        if !accepted {
            report.flat += 1;
        }
    }
    report.last = current;
    report.moved = own_of(m, corpus)?.checked_sub(report.own)?;
    Some(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The corpus every number in this file is stated on: a corpus with no pattern, so
    /// its twenty-six windows are twenty-six different inputs and not three.
    fn corpus() -> Vec<u8> {
        crate::train::scattered()
    }

    /// The hinge is the loss that only counts a window still behind: a window whose target
    /// already leads by the margin owes nothing, and the loss is the part above zero.
    #[test]
    fn the_hinge_is_zero_when_the_target_leads() {
        let m = Model::seeded(7, 256, 1);
        let (loss, satisfied, windows) = hinge(&m, &corpus(), 0).expect("a hinge");
        assert_eq!(windows, 26, "twenty-six windows");
        assert_eq!(satisfied, 0, "no window's target leads at the seeded model");
        assert!(loss > 0, "and every window owes something: {loss}");
        // A margin so negative that every window clears it makes the whole loss zero: that
        // is the side of the hinge where nothing is owed.
        let (none_owed, all, _) = hinge(&m, &corpus(), -1_000_000_000_000).expect("a hinge");
        assert_eq!(all, 26, "a margin every window clears");
        assert_eq!(none_owed, 0, "and a loss of nothing owed");
        // And a margin nothing clears owes every window something.
        let (all_owed, none, _) = hinge(&m, &corpus(), 1_000_000_000_000).expect("a hinge");
        assert_eq!(none, 0, "a margin no window clears");
        assert!(all_owed > 0, "and every window owes: {all_owed}");
    }

    /// The hinge's run: a step is taken only when the loss falls, so the run improves and
    /// then stops - the plateau is not the governor wandering, it is every step refused.
    #[test]
    fn the_run_improves_and_then_stops() {
        let mut short = Model::seeded(7, 256, 1);
        let twenty = fit_hinge(&mut short, &corpus(), 20, 0).expect("twenty steps");
        let mut long = Model::seeded(7, 256, 1);
        let two_hundred = fit_hinge(&mut long, &corpus(), 200, 0).expect("two hundred steps");
        assert!(two_hundred.last < twenty.last, "more steps did not reach a lower hinge");
        assert_eq!(twenty.accepted, 20, "twenty steps all lowered the loss");
        assert_eq!(twenty.flat, 0, "and none was flat");
        assert!(two_hundred.flat > 0, "the run stops taking steps before it stops asking");
        assert_eq!(two_hundred.accepted + two_hundred.flat, 200);
        assert_eq!(twenty.first, 147_230_280, "the hinge at the seeded model");
        assert_eq!(twenty.last, 12_884_880, "after twenty steps");
        assert_eq!(two_hundred.last, 4_725_048, "after two hundred");
    }

    /// The plateau, measured by hand because a thousand steps is a minute of test time: after
    /// forty-three accepted steps nothing moves the hinge again, and nine hundred and fifty-
    /// seven steps are refused in a row. Run it with `cargo test --release -- --ignored`.
    #[test]
    #[ignore = "a thousand steps is a minute; the numbers are in the commit message"]
    fn a_thousand_steps_land_where_two_hundred_do() {
        let mut m = Model::seeded(7, 256, 1);
        let report = fit_hinge(&mut m, &corpus(), 1000, 0).expect("a thousand steps");
        assert_eq!(report.last, 4_725_048);
        assert_eq!(report.accepted, 43);
        assert_eq!(report.flat, 957);
    }

    /// The polarization form is exact: `N(x - a)` is `N(x) + N(a)` less the bilinear term,
    /// on every point, with no remainder.
    #[test]
    fn the_distance_is_the_bilinear_form() {
        use crate::eis::Eis;
        for &(xa, xb) in &[(3i64, -5i64), (100, 7), (-40, 33), (0, 0), (7, 7)] {
            for &(ca, cb) in &[(0i64, 0i64), (12, 12), (36, 0), (24, 36), (6, 6)] {
                let x = Eis::new(xa, xb);
                let a = Eis::new(ca, cb);
                let left = x.checked_sub(a).expect("a difference").norm().expect("a norm");
                let (wa, wb) = (2 * ca - cb, 2 * cb - ca);
                let right = x.norm().expect("a norm") + a.norm().expect("a norm") - (xa * wa + xb * wb);
                assert_eq!(left, right, "N({xa}+{xb}w - {ca}-{cb}w)");
            }
        }
    }

    /// The floor is a property of the addresses and not of a run: the point closest to all
    /// two hundred and fifty-six of them, eight slots of forty-six thousand and eighty.
    #[test]
    fn the_floor_is_the_same_number_every_time() {
        assert_eq!(floor(), 368_640);
    }

    /// A step is accepted only when the corpus's loss does not increase, so a run's last
    /// loss is never above its first, and every step is either accepted or flat.
    #[test]
    fn a_step_that_raises_the_loss_is_not_taken() {
        let mut m = Model::seeded(7, 256, 1);
        let report = fit(&mut m, &corpus(), 5).expect("five steps fit");
        assert_eq!(report.steps, 5);
        assert_eq!(report.accepted + report.flat, report.steps, "every step is one or the other");
        assert!(report.last <= report.first, "the loss did not increase");
        assert!(report.accepted > 0, "at least one step moved");
        // The pinned run: the seeded model's loss and where twenty steps leave it.
        assert_eq!(report.first, 295_725_372_870, "the corpus at the seeded model");
        assert_eq!(report.last, 127_103_914_084, "after five accepted steps");
        assert_eq!(report.accepted, 5);
        assert_eq!(report.flat, 0);
    }

    /// The gradient is the slope of the loss over one unit, so moving the widest coordinate
    /// against it lowers the loss at the rate the governor is asked for.
    #[test]
    fn the_gradient_points_downhill() {
        let m = Model::seeded(7, 256, 1);
        let grad = gradient(&m, &corpus()).expect("a gradient");
        assert_eq!(grad.len(), SLOTS * 4, "two sides, two coordinates, eight slots");
        let mut widest = 0i64;
        for &(_, _, _, g) in &grad {
            widest = widest.max(g.abs());
        }
        assert!(widest > 0, "a gradient of zeros is not a gradient");
        assert!(rate_of(&grad).is_some(), "the rate is stated");
        let before = loss(&m, &corpus()).expect("a loss");
        let mut after = m.clone_for_fit();
        step_at(&mut after, &grad, rate_of(&grad).expect("a rate")).expect("a step");
        assert!(loss(&after, &corpus()).expect("a loss") < before, "the step lowered the loss");
    }

    /// The floor is far below where a seeded model sits: a run that ends near it has learned
    /// nothing, and the gap is the room a trainer has to show it learned something.
    #[test]
    fn the_floor_is_far_below_the_start() {
        let m = Model::seeded(7, 256, 1);
        let start = loss(&m, &corpus()).expect("a loss");
        assert!(start > 1000 * floor(), "the start is a thousand floors up: {start}");
    }
}
