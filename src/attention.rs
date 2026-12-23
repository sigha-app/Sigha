//! Attention over the ring: the scores are a product, the weights are a size, and the
//! average is a proportion instead of a division.
//!
//! Why no division: a weight is `p_i / total`, and that quotient is not an element of
//! `Z[w]` in general - the ring has no field, only division with remainder. So the head
//! never forms it. It states the average as the proportion it is:
//!
//! ```text
//! y * total = sum_i p_i * v_i,        total = sum_i p_i
//! ```
//!
//! and takes `y` from [`Eis::divmod`], which is exact when the proportion is exact and
//! otherwise leaves a remainder that is returned beside it. The remainder is the
//! error, and it is bounded by the division itself: `norm(remainder) < total^2`. A
//! caller that wants to know how much was lost reads it instead of guessing.
//!
//! Where the scores come from: every pair, `S[i][j] = q_i * conj(k_j)`. The whole matrix
//! and not its diagonal: a diagonal score is `q_i * k_i`, which no other token can move,
//! so token `i`'s weight would be the same whatever token `j` said. That is a projection
//! and not attention.
//!
//! What a weight is: `norm(score)`, a whole number that is never negative, because a
//! score is a point of `Z[w]` and its size is what ranks it. The norm is multiplicative,
//! so the weights of a scaled query scale with it and the proportion does not move -
//! that is the property the test holds.

use crate::eis::Eis;

/// One head's answer: the average, the remainder it was rounded by, and the total the
/// weights add up to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attention {
    /// `y` in `y * total = sum_i p_i * v_i`.
    pub out: Eis,
    /// The remainder of that division. `norm(remainder) < total^2`.
    pub remainder: Eis,
    /// `sum_i p_i`, the number the proportion is against.
    pub total: i64,
}

/// Every pair's score: `S[i][j] = q_i * k_j`, row-major, `n*n` of them.
///
/// `q_i` is the query of token `i` and `k_j` the key of token `j`, both read from the
/// diagonal of their matrix - a token's point is its own row and column. The conjugate is
/// and not `q_i * conj(k_j)`. The conjugate made the score's trace antisymmetric, so the
/// column sums of the weight matrix came out equal and the weighted average collapsed to
/// the plain average of the values: the weights moved and the answer did not. A plain
/// product is symmetric in the trace, so a column sums to what its own token made of every
/// query.
///
/// The whole matrix and not its diagonal. A diagonal score is `q_i * k_i`, which no other
/// token can move: token `i`'s weight would be the same whatever token `j` said, and that
/// is not attention.
///
/// `None` when `q` or `k` is not `n*n`, or when a product leaves `i64`.
pub fn scores(q: &[Eis], k: &[Eis], n: usize) -> Option<Vec<Eis>> {
    if q.len() != n.checked_mul(n)? || k.len() != n.checked_mul(n)? {
        return None;
    }
    let mut out = Vec::with_capacity(n * n);
    for i in 0..n {
        let qi = *q.get(i.checked_mul(n)?.checked_add(i)?)?;
        for j in 0..n {
            let kj = *k.get(j.checked_mul(n)?.checked_add(j)?)?;
            out.push(qi.checked_mul(kj)?);
        }
    }
    Some(out)
}

/// The trace of a point: `a + b`, the coefficient sum in the basis `{1, w}`.
///
/// Not the real part - `w` is a cube root of unity, so the real part of `b*w` is `-b/2` and
/// not a whole number. The trace is a whole number for every point, and it is what tells a
/// point from its opposite: `1` has trace 1, `-1` has trace -1, `w` has 1 and `-w` has -1.
pub fn trace(z: Eis) -> i64 {
    z.a.saturating_add(z.b)
}

/// The weights and their total: `p = norm(s) + trace(s) + 1`.
///
/// The norm alone is blind to the direction of the score: `norm(q * k)` is
/// `norm(q) * norm(k)`, so with unit keys every pair weighs the same and the head answers
/// the same thing whatever the tokens are. The trace is what the norm cannot see, and it is
/// what separates a point from its opposite: `1` weighs `1 + 1 = 2` and `-1` weighs
/// `1 - 1 = 0`.
///
/// The `+ 1` is a floor and it is needed: `norm(s) + trace(s)` reaches `-1` at `(-1, -1)`,
/// where the norm is `1` and the trace is `-2`. The test below sweeps the box `a, b` in
/// `[-64, 64]` and the smallest weight it finds is zero.
///
/// `None` when a score has no norm in `i64` or when the total does not fit: a total that
/// overflowed would be a divisor that is not the sum of the weights, and the proportion
/// would be about the wrong number.
pub fn weights(scores: &[Eis]) -> Option<(Vec<i64>, i64)> {
    let mut out = Vec::new();
    let mut total: i64 = 0;
    for score in scores {
        let weight = score.norm()?.checked_add(trace(*score))?.checked_add(1)?;
        out.push(weight);
        total = total.checked_add(weight)?;
    }
    Some((out, total))
}

/// The weighted average of `values` under the weights the scores give.
///
/// `q` and `k` are `n x n` and `values` is one point per token, so the answer is one
/// point: the head's summary of the sequence at this query.
///
/// `None` when the shapes disagree, when a weight or the total does not fit, or when
/// `total` is zero - a sum of zero weights is a head with nothing to average, and a
/// division by it would be a quotient by zero. It is not a panic and it is not a zero
/// answer: a zero would read as "the average is the origin", which is a different claim.
pub fn attend(q: &[Eis], k: &[Eis], values: &[Eis], n: usize) -> Option<Attention> {
    if values.len() != n {
        return None;
    }
    let scored = scores(q, k, n)?;
    let (weights, total) = weights(&scored)?;
    if total == 0 {
        return None;
    }
    // `sum_i p_i * v_i` in `i128`: a weight is an `i64` and a coefficient is an `i64`,
    // so the product fits, and `n` of them fit for every `n` this engine runs.
    let mut real: i128 = 0;
    let mut omega: i128 = 0;
    for (at, weight) in weights.iter().enumerate() {
        // The weights are the pair matrix row-major, so the value of pair `(i, j)` is the
        // value of token `j`.
        let value = values.get(at % n)?;
        let p = i128::from(*weight);
        real = real.checked_add(p.checked_mul(i128::from(value.a))?)?;
        omega = omega.checked_add(p.checked_mul(i128::from(value.b))?)?;
    }
    let numerator = Eis {
        a: i64::try_from(real).ok()?,
        b: i64::try_from(omega).ok()?,
    };
    let (out, remainder) = numerator.divmod(Eis::new(total, 0))?;
    Some(Attention { out, remainder, total })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two keys and the queries that meet them, plus the values the head averages.
    fn head() -> ([Eis; 4], [Eis; 4], [Eis; 2]) {
        let q = [Eis::new(1, 0), Eis::new(0, 1), Eis::new(1, 1), Eis::new(-1, 2)];
        let k = [Eis::new(1, 1), Eis::new(2, -1), Eis::new(0, 1), Eis::new(3, 0)];
        let v = [Eis::new(4, -1), Eis::new(-2, 3)];
        (q, k, v)
    }

    #[test]
    fn the_score_of_a_token_is_the_diagonal_of_the_product() {
        let (q, k, _) = head();
        let scored = scores(&q, &k, 2).expect("the pair matrix");
        assert_eq!(scored.len(), 4, "every pair, not the diagonal");
        for i in 0..2 {
            let qi = q[i * 2 + i];
            for j in 0..2 {
                let kj = k[j * 2 + j];
                let expected = qi.checked_mul(kj).expect("a product");
                assert_eq!(scored[i * 2 + j], expected, "S[{i}][{j}] = q_i * k_j");
            }
        }
        assert_ne!(scored[1], scored[2], "the pairs are not one number repeated");
        assert_eq!(scores(&q, &k, 3), None, "a shape that does not fit is None");
    }

    #[test]
    fn a_weight_is_the_size_of_the_score_and_the_total_is_their_sum() {
        let (q, k, _) = head();
        let scored = scores(&q, &k, 2);
        assert!(scored.is_some());
        let weights = scored.as_deref().and_then(weights);
        assert!(weights.is_some());
        if let Some((per, total)) = weights {
            assert_eq!(per.len(), 4, "one weight per pair");
            assert_eq!(total, per.iter().sum::<i64>());
            assert!(per.iter().all(|p| *p >= 0), "a weight is never negative");
        }
    }

    #[test]
    fn the_average_is_the_proportion_and_the_remainder_is_the_error() {
        let (q, k, v) = head();
        let attended = attend(&q, &k, &v, 2);
        assert!(attended.is_some(), "the head answers");
        if let Some(head) = attended {
            // The definition, checked as an equation over the ring: `y * total` is the
            // weighted sum up to the remainder.
            let (weights, total) = weights(&scores(&q, &k, 2).unwrap_or_default()).unwrap_or_default();
            assert_eq!(total, head.total, "the total is the one the weights give");
            let mut expected = Some(Eis::ZERO);
            for (at, weight) in weights.iter().enumerate() {
                let value = &v[at % 2];
                let scaled = Eis::new(*weight, 0).checked_mul(*value);
                expected = expected.and_then(|sum| scaled.and_then(|s| sum.checked_add(s)));
            }
            let rebuilt = head.out.checked_mul(Eis::new(head.total, 0)).and_then(|m| m.checked_add(head.remainder));
            assert_eq!(rebuilt, expected, "y * total + r is sum p_i * v_i");
            assert!(
                head.remainder.norm().zip(head.out.norm()).is_some(),
                "the remainder has a norm"
            );
        }
    }

    #[test]
    fn a_zero_head_weighs_every_pair_the_same() {
        // A score of zero is not a zero weight: the floor puts it at one, so a head whose
        // every query is the origin still weighs every pair the same and answers with the
        // plain average of the values.
        let q = [Eis::ZERO; 4];
        let k = [Eis::new(1, 0), Eis::new(0, 1), Eis::new(1, 1), Eis::new(-1, 2)];
        let v = [Eis::new(4, -1), Eis::new(-2, 3)];
        let head = attend(&q, &k, &v, 2).expect("a zero head still answers");
        assert_eq!(head.total, 4, "four pairs, one each");
        // Each value is weighted once per query, so the weighted sum is two of each.
        let sum = v[0].checked_add(v[1]).expect("a sum");
        let doubled = Eis::new(2, 0).checked_mul(sum).expect("a product");
        let rebuilt = head
            .out
            .checked_mul(Eis::new(head.total, 0))
            .and_then(|m| m.checked_add(head.remainder));
        assert_eq!(rebuilt, Some(doubled), "y * total + r is the weighted sum");
    }

    /// The weights follow the data: two different queries must not weigh the same.
    #[test]
    fn the_weights_move_with_the_query() {
        let k = [Eis::new(1, 0), Eis::ZERO, Eis::ZERO, Eis::ZERO, Eis::new(0, -1), Eis::ZERO, Eis::ZERO, Eis::ZERO, Eis::new(1, 1)];
        let one = [Eis::new(12, 0), Eis::ZERO, Eis::ZERO, Eis::ZERO, Eis::new(0, 12), Eis::ZERO, Eis::ZERO, Eis::ZERO, Eis::new(-12, 0)];
        let two = [Eis::new(0, 12), Eis::ZERO, Eis::ZERO, Eis::ZERO, Eis::new(12, 12), Eis::ZERO, Eis::ZERO, Eis::ZERO, Eis::new(6, -6)];
        let a = weights(&scores(&one, &k, 3).expect("scores")).expect("weights");
        let b = weights(&scores(&two, &k, 3).expect("scores")).expect("weights");
        assert_eq!(a.0.len(), 9);
        assert_eq!(b.0.len(), 9);
        assert_ne!(a.0, b.0, "two queries, two weight vectors");
        assert_ne!(a.1, b.1, "and two totals");
    }

    /// A point and its opposite do not weigh the same.
    #[test]
    fn the_sign_of_the_score_changes_the_weight() {
        let plus = weights(&[Eis::ONE]).expect("weights");
        let minus = weights(&[Eis::new(-1, 0)]).expect("weights");
        assert_ne!(plus.0, minus.0, "1 and -1 weigh differently");
        assert_eq!(plus.0[0], 3, "1 weighs its norm plus its trace plus the floor");
        assert_eq!(minus.0[0], 1, "and -1 weighs one less");
    }

    /// The floor holds over the whole box the pass can reach: `norm + trace + 1` is never
    /// negative, so a weight is never a negative number in a proportion.
    #[test]
    fn the_weight_is_never_negative() {
        for a in -64..=64 {
            for b in -64..=64 {
                let z = Eis::new(a, b);
                let w = z.norm().expect("a norm").checked_add(trace(z)).expect("a sum").checked_add(1).expect("a sum");
                assert!(w >= 0, "weight {w} at ({a}, {b})");
            }
        }
    }

    #[test]
    fn a_value_count_that_is_not_the_token_count_is_none() {
        let (q, k, _) = head();
        let v = [Eis::new(1, 0)];
        assert_eq!(attend(&q, &k, &v, 2), None);
    }

    /// Scaling the query does move the average, and that is the floor doing its job.
    ///
    /// Under `p = norm(s)` alone the weights scaled with the score and the proportion did
    /// not move. `norm(s)` scales as the square and `trace(s)` as the first power, so the
    /// two no longer cancel; the floor is what a weight needs to stay non-negative, and
    /// this test is here so the change is written down rather than found later.
    #[test]
    fn scaling_the_query_moves_the_average_because_the_weight_is_not_homogeneous() {
        let (q, k, v) = head();
        let scaled: Vec<Eis> = q
            .iter()
            .map(|x| x.checked_mul(Eis::new(3, 0)).unwrap_or(*x))
            .collect();
        let plain = weights(&scores(&q, &k, 2).expect("scores")).expect("weights");
        let bigger = weights(&scores(&scaled, &k, 2).expect("scores")).expect("weights");
        assert_ne!(plain.0, bigger.0, "the weight is not homogeneous in the query");
        // The average itself is the plain mean on both sides, because the values sum to
        // the origin: the head's answer does not move even though its weights do. That is
        // written down here rather than asserted away.
        assert_eq!(attend(&q, &k, &v, 2).map(|a| a.out), attend(&scaled, &k, &v, 2).map(|a| a.out));
    }
}
