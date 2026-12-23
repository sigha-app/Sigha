//! Exact rational probabilities: the arithmetic the counting model runs on.
//!
//! A float cannot say that a row of probabilities sums to one. `1/3 + 1/3 + 1/3` in f32 is
//! `0.99999994`, and every check written against it has to pick a tolerance - which turns
//! "the row sums to one" into "the row is close to one". Here the probability is a reduced
//! fraction of two `u128`s and the check is an equality.

/// A fraction in lowest terms with a positive denominator.
///
/// Constructed only through [`Frac::new`], which reduces by the gcd, so two fractions that
/// are equal have equal `num` and `den` and can be compared with `==`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frac {
    num: u128,
    den: u128,
}

/// Euclid's algorithm on `u128`. The counting model's denominators are row sums of `u32`
/// weights, so they are small; the type is `u128` because a sum of cross-multiplied terms
/// is not.
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    // The counting model's numerators and denominators are row sums of `u32` weights, so both
    // fit in a `u64` and the whole loop can run there: a 128-bit remainder is a library call
    // on this target, a 64-bit one is an instruction.
    if let (Ok(x), Ok(y)) = (u64::try_from(a), u64::try_from(b)) {
        return gcd_u64(x, y) as u128;
    }
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Euclid on `u64`, for the values that fit.
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Frac {
    /// `num / den`, reduced. A zero denominator is refused rather than turned into a
    /// NaN-shaped value: there is no probability of nothing.
    pub fn new(num: u128, den: u128) -> Result<Frac, String> {
        if den == 0 {
            return Err(format!("Frac::new: denominator is zero ({num}/0)"));
        }
        let g = gcd_u128(num, den);
        if g == 0 {
            return Ok(Frac { num: 0, den: 1 });
        }
        Ok(Frac { num: num / g, den: den / g })
    }

    pub const ZERO: Frac = Frac { num: 0, den: 1 };
    pub const ONE: Frac = Frac { num: 1, den: 1 };

    pub fn num(&self) -> u128 {
        self.num
    }

    pub fn den(&self) -> u128 {
        self.den
    }

    /// Exact addition. `a/b + c/d = (ad + cb) / bd`, with every product and sum checked:
    /// an overflow is an error, not a wrapped value that happens to reduce.
    pub fn add(&self, other: &Frac) -> Result<Frac, String> {
        let left = self
            .num
            .checked_mul(other.den)
            .ok_or_else(|| format!("Frac::add: {}*{} overflows u128", self.num, other.den))?;
        let right = other
            .num
            .checked_mul(self.den)
            .ok_or_else(|| format!("Frac::add: {}*{} overflows u128", other.num, self.den))?;
        let num = left
            .checked_add(right)
            .ok_or_else(|| format!("Frac::add: {left}+{right} overflows u128"))?;
        let den = self
            .den
            .checked_mul(other.den)
            .ok_or_else(|| format!("Frac::add: {}*{} overflows u128", self.den, other.den))?;
        Frac::new(num, den)
    }

    pub fn is_one(&self) -> bool {
        self.num == self.den
    }

    /// The nearest f32. Only for the comparison that shows the exact value and the float
    /// value are not the same number; nothing in the model computes through this.
    pub fn to_f32(&self) -> f32 {
        self.num as f32 / self.den as f32
    }
}

/// The index of the largest fraction, compared exactly: `a/b > c/d` is `a*d > c*b` in
/// `u128`, so the decision is made on the values and not on their float images. Ties go to
/// the lower index, which is the same rule [`crate::model::argmax`] uses.
pub fn argmax(row: &[Frac]) -> Option<usize> {
    let mut best: Option<usize> = None;
    for (i, f) in row.iter().enumerate() {
        match best {
            None => best = Some(i),
            Some(b) => {
                let lhs = f.num() * row[b].den();
                let rhs = row[b].num() * f.den();
                if lhs > rhs {
                    best = Some(i);
                }
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_third_three_times_is_one_exactly() {
        let third = Frac::new(1, 3).unwrap();
        let sum = third.add(&third).unwrap().add(&third).unwrap();
        assert!(sum.is_one(), "1/3 + 1/3 + 1/3 = {sum:?}");
        // and the reduced form is the value, not an approximation of it
        assert_eq!(sum, Frac::ONE);
    }

    #[test]
    fn equal_fractions_are_equal_after_reducing() {
        assert_eq!(Frac::new(2, 4).unwrap(), Frac::new(1, 2).unwrap());
        assert_eq!(Frac::new(0, 7).unwrap(), Frac::ZERO);
    }

    #[test]
    fn argmax_compares_the_values_not_the_floats() {
        // 1/3 > 33333333/100000000, though the float of the second is the larger of the two
        let row = vec![Frac::new(333_333_333, 1_000_000_000).unwrap(), Frac::new(1, 3).unwrap()];
        assert_eq!(argmax(&row), Some(1));
        assert_eq!(argmax(&[]), None);
        // ties go to the lower index, as model::argmax does
        let tie = vec![Frac::new(1, 2).unwrap(), Frac::new(2, 4).unwrap()];
        assert_eq!(argmax(&tie), Some(0));
    }

    #[test]
    fn a_zero_denominator_is_refused() {
        assert!(Frac::new(1, 0).is_err());
    }
}
