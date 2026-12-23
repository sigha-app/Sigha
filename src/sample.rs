//! FROM LOGITS TO ONE TOKEN, IN THE INTEGERS.
//!
//! `argmax` was the only reader the tree had, and a reader that always takes the largest
//! logit is a model that repeats itself: the same prompt gives the same token every time,
//! whatever the gap between the first two logits. This module is the other readers - the
//! whole order, and one draw from it.
//!
//! NO FLOAT, AND NO DIVISION OF A PROBABILITY. A distribution here is whole weights and
//! their sum: `p_i * S = w_i` is the proportion, `S` is the sum of the weights, and the
//! draw is a number in `[0, S)` walked against the running sum. Nothing is normalised
//! into a fraction, so nothing is lost to rounding, and the same logits give the same
//! weights on every machine.
//!
//! TEMPERATURE CHANGES THE WEIGHTS AND NOT A DECIMAL. `w_i = (logit_i - min) / T`: the
//! logits are shifted so the smallest is zero - which is what makes the weights whole and
//! the smallest logit's weight zero - and the spread is divided by `T`. A large `T`
//! flattens every weight toward zero, which is the flat distribution the limit is; a small
//! one keeps the largest logits apart. `T = 0` is not a division by zero: it is the
//! question "no randomness at all", and the answer is `argmax`.

/// The index of the largest logit, and the smallest index when two are equal.
///
/// The tie rule is written down and not left to the fold: a reader that keeps the first
/// maximum gets the smallest index, and one that keeps the last gets the largest, and two
/// readers that disagree about the same logits are two models. `None` is the empty slice,
/// because a slice with no logits has no index to answer with.
pub fn argmax(logits: &[i64]) -> Option<usize> {
    let mut best: Option<(usize, i64)> = None;
    for (index, &value) in logits.iter().enumerate() {
        match best {
            // Strictly greater: an equal value leaves the earlier index in place, which
            // is the smallest index among the maxima.
            Some((_, top)) if value <= top => {}
            _ => best = Some((index, value)),
        }
    }
    best.map(|(index, _)| index)
}

/// The `k` largest indices, largest first, ties by index.
///
/// `k` past the length is the whole list and not an error: a caller that asks for the ten
/// best of six gets six, because "the ten best" of six is six and a refusal would be a
/// rule about the caller's arithmetic. The order is the logit's, and the index breaks the
/// tie, so the answer is a function of the logits and of nothing else.
pub fn top_k(logits: &[i64], k: usize) -> Vec<usize> {
    let mut order: Vec<usize> = (0..logits.len()).collect();
    order.sort_by(|&left, &right| {
        logits[right].cmp(&logits[left]).then(left.cmp(&right))
    });
    order.truncate(k);
    order
}

/// The whole weights of the distribution: `w_i = (logit_i - min) / temperature`.
///
/// The shift by the smallest logit is what keeps every weight whole and non-negative, and
/// the division by the temperature is what flattens the spread. `temperature = 0` is read
/// as `1` here - the weights of "no flattening" - and [`sample`] answers `argmax` for it
/// before this function is reached, because zero temperature is not a distribution.
///
/// An empty slice has no weights. A slice whose logits are all equal has one weight per
/// index and every one of them is zero, which [`sample`] reads as the uniform
/// distribution: a proportion of nothing over nothing is not a proportion, and the
/// uniform draw is what "all the logits are the same" means.
pub fn weights(logits: &[i64], temperature: u32) -> Vec<u64> {
    let Some(&lowest) = logits.iter().min() else {
        return Vec::new();
    };
    let divisor = u64::from(temperature.max(1));
    logits
        .iter()
        .map(|&logit| {
            // `saturating_sub` and not `-`: two logits at the ends of `i64` would
            // otherwise overflow in a release build and wrap to a negative spread.
            let spread = logit.saturating_sub(lowest);
            u64::try_from(spread).unwrap_or(u64::MAX) / divisor
        })
        .collect()
}

/// One index drawn in proportion to [`weights`], from `seed`.
///
/// The draw is one number from the generator, taken modulo the sum of the weights, and
/// the walk is the running sum: index `i` is drawn when the number falls inside its own
/// weight. Nothing is divided, so the distribution is exact - a weight of three against a
/// total of ten is drawn three times in ten, not 0.3 times in one.
///
/// `temperature = 0` is [`argmax`] and not a division by zero: the caller asked for the
/// token with no randomness in it, and that token is the largest logit's.
///
/// An empty slice is `None`. All the weights zero - which is what equal logits give - is
/// the uniform distribution over the indices, and a single non-zero logit whose weight is
/// positive is drawn every time, because every other weight is zero and the number can
/// only fall inside its own.
pub fn sample(logits: &[i64], seed: u64, temperature: u32) -> Option<usize> {
    if logits.is_empty() {
        return None;
    }
    if temperature == 0 {
        return argmax(logits);
    }
    let mut weights = weights(logits, temperature);
    let mut total: u64 = weights.iter().fold(0u64, |sum, &w| sum.saturating_add(w));
    if total == 0 {
        // Equal logits: every index has the same weight, and the weights that say so are
        // one each. This is the uniform draw and not a special case bolted on: it is the
        // same walk, over a total that is the number of indices.
        weights = vec![1u64; weights.len()];
        total = u64::try_from(weights.len()).unwrap_or(u64::MAX);
    }
    let mut state = if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed };
    let mut ticket = next(&mut state) % total;
    let mut last = 0usize;
    for (index, &weight) in weights.iter().enumerate() {
        if weight == 0 {
            continue;
        }
        last = index;
        if ticket < weight {
            return Some(index);
        }
        ticket -= weight;
    }
    // `ticket` is below the total and the total is the sum of the weights, so the walk
    // above returns before this line. The line is here because a function that returns
    // `Option` has to say what it returns when the walk finds nothing, and the honest
    // answer to "the walk found nothing" is the last index that carried weight.
    Some(last)
}

/// One number from the xorshift64* generator, and the state moved on.
///
/// The generator is written here and not taken from a crate: the tree carries no
/// third-party code, and a sampling seed is not a place to start. It is not a
/// cryptographic generator and nothing here claims it is - it is a fixed, portable,
/// integer sequence, so the same seed is the same token on every machine.
fn next(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    x.wrapping_mul(0x2545_F491_4F6C_DD1D)
}

#[cfg(test)]
mod tests {
    use super::{argmax, sample, top_k, weights};

    /// A logit row the tests share: a clear winner, a runner-up, and a flat tail.
    fn row() -> Vec<i64> {
        let mut logits = vec![0i64; 64];
        logits[7] = 900;
        logits[11] = 400;
        logits[40] = 200;
        logits[3] = 100;
        logits
    }

    #[test]
    fn argmax_is_the_largest_and_the_smallest_index_on_a_tie() {
        assert_eq!(argmax(&[1, 5, 3]), Some(1));
        assert_eq!(argmax(&[5, 1, 5]), Some(0), "the tie goes to the smaller index");
        assert_eq!(argmax(&[4, 4, 4]), Some(0));
        assert_eq!(argmax(&[]), None, "no logits, no index");
        assert_eq!(argmax(&[-3, -1, -2]), Some(1), "the negatives are still ordered");
    }

    #[test]
    fn top_k_is_largest_first_and_ties_by_index() {
        assert_eq!(top_k(&[10, 30, 20], 2), vec![1, 2]);
        assert_eq!(top_k(&[5, 5, 1], 2), vec![0, 1], "the tie goes to the smaller index");
        assert_eq!(top_k(&[10, 30, 20], 9), vec![1, 2, 0], "k past the length is the whole list");
        assert_eq!(top_k(&[], 3), Vec::<usize>::new());
        assert_eq!(top_k(&[1, 2], 0), Vec::<usize>::new());
    }

    #[test]
    fn the_weights_are_whole_and_the_temperature_flattens_them() {
        let logits = [0i64, 8, 4];
        assert_eq!(weights(&logits, 1), vec![0, 8, 4]);
        assert_eq!(weights(&logits, 4), vec![0, 2, 1], "a larger temperature flattens");
        assert_eq!(weights(&logits, 0), vec![0, 8, 4], "zero is read as one here");
        assert_eq!(weights(&[7, 7, 7], 3), vec![0, 0, 0], "equal logits have no spread");
        assert_eq!(weights(&[], 2), Vec::<u64>::new());
    }

    #[test]
    fn zero_temperature_is_the_argmax_and_not_a_division() {
        let logits = row();
        assert_eq!(sample(&logits, 1, 0), argmax(&logits));
        assert_eq!(sample(&logits, 999_999, 0), argmax(&logits), "the seed changes nothing at zero");
    }

    #[test]
    fn the_same_seed_draws_the_same_token_a_hundred_times() {
        let logits = row();
        let first = sample(&logits, 42, 3);
        assert!(first.is_some());
        for _ in 0..100 {
            assert_eq!(sample(&logits, 42, 3), first, "the same seed is the same token");
        }
    }

    #[test]
    fn different_seeds_draw_different_tokens() {
        let logits = row();
        let mut seen: Vec<usize> = Vec::new();
        for seed in 1..=64u64 {
            if let Some(index) = sample(&logits, seed, 4)
                && !seen.contains(&index)
            {
                seen.push(index);
            }
        }
        assert!(seen.len() > 1, "sixty-four seeds drew one token: {seen:?}");
    }

    #[test]
    fn equal_logits_draw_every_index_and_not_the_first() {
        let logits = vec![5i64; 16];
        let mut counts = [0usize; 16];
        for seed in 1..=1600u64 {
            let index = sample(&logits, seed, 1).expect("a non-empty row has an index");
            counts[index] += 1;
        }
        for (index, &count) in counts.iter().enumerate() {
            assert!(count > 0, "index {index} was never drawn: {counts:?}");
        }
        assert!(
            counts[0] < 400,
            "the first index took {} of 1600 draws from a uniform row",
            counts[0]
        );
    }

    #[test]
    fn one_non_zero_logit_is_drawn_every_time() {
        let mut logits = vec![0i64; 8];
        logits[5] = 1000;
        for seed in 1..=200u64 {
            assert_eq!(sample(&logits, seed, 1), Some(5), "seed {seed} drew another index");
        }
    }

    #[test]
    fn an_empty_row_has_no_token() {
        assert_eq!(sample(&[], 1, 1), None);
        assert_eq!(sample(&[], 1, 0), None);
    }
}
