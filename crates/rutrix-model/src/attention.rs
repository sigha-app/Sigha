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
//! Where the scores come from: `S = Q * K` by [`matmul_eis`], the product the engine
//! already uses, and the score of token `i` is `S[i][i]` - the diagonal, which is
//! `q_i * k_i`. The rest of the matrix is the cross-score a masked head would read;
//! this head does not, and the diagonal is what it takes.
//!
//! What a weight is: `norm(score)`, a whole number that is never negative, because a
//! score is a point of `Z[w]` and its size is what ranks it. The norm is multiplicative,
//! so the weights of a scaled query scale with it and the proportion does not move -
//! that is the property the test holds.

use rutrix_base::eis::Eis;
use rutrix_base::matmul::matmul_eis;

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

/// The score of every token: the diagonal of `Q * K`.
///
/// `None` when `q` or `k` is not `n*n`, or when the product leaves `i64` - which is
/// [`matmul_eis`]'s own refusal and not a second one here.
pub fn scores(q: &[Eis], k: &[Eis], n: usize) -> Option<Vec<Eis>> {
    let product = matmul_eis(q, k, n)?;
    let mut out = Vec::new();
    for i in 0..n {
        out.push(*product.get(i.checked_mul(n)?.checked_add(i)?)?);
    }
    Some(out)
}

/// The weights and their total: `p_i = norm(score_i)`.
///
/// `None` when a score has no norm in `i64` or when the total does not fit: a total
/// that overflowed would be a divisor that is not the sum of the weights, and the
/// proportion would be about the wrong number.
pub fn weights(scores: &[Eis]) -> Option<(Vec<i64>, i64)> {
    let mut out = Vec::new();
    let mut total: i64 = 0;
    for score in scores {
        let weight = score.norm()?;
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
    for (weight, value) in weights.iter().zip(values.iter()) {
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
        let scored = scores(&q, &k, 2);
        assert!(scored.is_some(), "the product of two 2x2 matrices");
        let product = matmul_eis(&q, &k, 2).unwrap_or_default();
        for i in 0..2 {
            let at = i * 2 + i;
            assert_eq!(scored.as_ref().and_then(|s| s.get(i).copied()), product.get(at).copied());
        }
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
            assert_eq!(per.len(), 2);
            assert_eq!(total, per.iter().sum::<i64>());
            assert!(per.iter().all(|p| *p >= 0), "a norm is never negative");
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
            for (weight, value) in weights.iter().zip(v.iter()) {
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
    fn a_head_with_no_weight_answers_none_and_not_the_origin() {
        // The zero query meets every key at zero, so every weight is zero and the total
        // is zero: there is nothing to average, and the answer is not `0`.
        let q = [Eis::ZERO; 4];
        let k = [Eis::new(1, 0), Eis::new(0, 1), Eis::new(1, 1), Eis::new(-1, 2)];
        let v = [Eis::new(4, -1), Eis::new(-2, 3)];
        assert_eq!(attend(&q, &k, &v, 2), None);
    }

    #[test]
    fn a_value_count_that_is_not_the_token_count_is_none() {
        let (q, k, _) = head();
        let v = [Eis::new(1, 0)];
        assert_eq!(attend(&q, &k, &v, 2), None);
    }

    /// The proportion does not move when the query is scaled: the weights scale with it
    /// and the total does too, so `y` is the same point.
    #[test]
    fn scaling_the_query_leaves_the_average_alone() {
        let (q, k, v) = head();
        let scaled: Vec<Eis> = q
            .iter()
            .map(|x| x.checked_mul(Eis::new(3, 0)).unwrap_or(*x))
            .collect();
        let plain = attend(&q, &k, &v, 2);
        let bigger = attend(&scaled, &k, &v, 2);
        assert!(plain.is_some() && bigger.is_some());
        if let (Some(a), Some(b)) = (plain, bigger) {
            assert_eq!(a.out, b.out, "the same average at three times the query");
        }
    }
}
