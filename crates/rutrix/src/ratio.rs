//! The ratio a policy update reads, as a pair, with a band that is checked and not assumed.
//!
//! `pi_theta(z) / pi_ref(z)` is `(w_z / W) / (r_z / R)`, and the engine has no division. So it is
//! kept as a pair `num/den` - `num = w_z * R`, `den = W * r_z` - and every question asked of it
//! (which of two is larger, is it inside a band) is answered by comparing products. Nothing here
//! divides and nothing here is negative: a count is a count.
//!
//! # There is no reduction
//!
//! `num/den` is not put in lowest terms. Reducing needs a remainder, a remainder is a division,
//! and the forward path's rule is that every operation is one the algebra has. Two pairs that are
//! equal as numbers are not equal as pairs, so [`crate::ratio::Share::same`] compares by product and never by
//! field.
//!
//! # The band is the leash, and it is rational because a bit is too coarse
//!
//! `|log2(pi/pi_ref)| <= L` for every symbol bounds the divergence outright:
//! `KL = sum pi log2(pi/pi_ref) <= L * sum pi = L`. A clamp enforces it exactly, where a sum of
//! squares cannot be formed at all.
//!
//! `L` has to be fractional. A whole bit is `0.69` nats, and a per-update budget is
//! `0.01` to `0.1` nats, so an integer band's first usable step is thirty times too loose. The
//! band is therefore a pair `Band { num, den }` with `num >= den`, standing for `R = num/den`,
//! and the band is `1/R ..= R`. The table below is the one a policy step usually wants, and
//! `the_budget_table` checks every row of it:
//!
//! ```text
//! budget (nats)  bits     R         pair            a symbol moves at most
//! 0.005          0.0072   1.005013  (65865, 65536)  0.5%
//! 0.01           0.0144   1.010050  (66195, 65536)  1.0%
//! 0.02           0.0289   1.020201  (66860, 65536)  2.0%
//! 0.05           0.0721   1.051271  (68896, 65536)  5.1%
//! 0.10           0.1443   1.105171  (72428, 65536)  10.5%
//! ```
//!
//! # The width, counted
//!
//! With `B` bits in a weight (`w_z, r_z < 2^B`) and `N` symbols in the support
//! (`W, R < N * 2^B`), a side of the pair is under `2^(2B + log2 N)`, and the band test forms
//! `den * band.den` on top of that. So it fits `u128` while
//!
//! ```text
//! 2B + ceil(log2 N) + bits(band.den) + L <= 127
//! ```
//!
//! With `B = 48`, `N = 256` and a band held at `2^16`, that leaves `L <= 7` bits: a factor of 128
//! a symbol, which is forty times the widest budget in the table. `the_width_at_the_boundary`
//! walks it rather than arguing it.

/// A ratio of two counts, `num/den`, never reduced and never negative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Share {
    /// The numerator: `w_z * R`.
    pub num: u128,
    /// The denominator: `W * r_z`.
    pub den: u128,
}

/// A band `1/R ..= R` with `R = num/den`, `num >= den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Band {
    /// The band's own numerator, at least its denominator.
    pub num: u128,
    /// The band's own denominator, the scale the band is held at.
    pub den: u128,
}

impl Band {
    /// A band from its pair. `None` when it is not a band: a zero, or a ratio below one.
    pub fn new(num: u128, den: u128) -> Option<Self> {
        if den == 0 || num < den {
            return None;
        }
        Some(Self { num, den })
    }
}

impl Share {
    /// The ratio itself, from a policy weight and the reference's, each with its own total.
    ///
    /// `None` when either side is zero: the policy gives a symbol no weight, or the reference
    /// does, and neither has a ratio to report. A reference with a zero is a reference that is
    /// not positive on the support, which is a fault in the reference and not in this function.
    pub fn of(weight: u128, total: u128, reference: u128, reference_total: u128) -> Option<Self> {
        if weight == 0 || reference == 0 || total == 0 || reference_total == 0 {
            return None;
        }
        Some(Self {
            num: weight.checked_mul(reference_total)?,
            den: total.checked_mul(reference)?,
        })
    }

    /// Whether this share is the same number as another, by product.
    pub fn same(&self, other: &Self) -> Option<bool> {
        Some(self.num.checked_mul(other.den)? == other.num.checked_mul(self.den)?)
    }

    /// Whether this share is larger than another, by product.
    pub fn larger(&self, other: &Self) -> Option<bool> {
        Some(self.num.checked_mul(other.den)? > other.num.checked_mul(self.den)?)
    }

    /// Whether the share is inside the band: `den * R <= num` and `num <= den * R`, by product.
    ///
    /// `None` when the products do not fit, which is the honest answer: a band this wide cannot
    /// be checked here. The first test short-circuits, so a share far above the band is refused
    /// by one product and never forms the wide one.
    pub fn inside(&self, band: Band) -> Option<bool> {
        Some(self.num.checked_mul(band.den)? <= self.den.checked_mul(band.num)?
            && self.num.checked_mul(band.num)? >= self.den.checked_mul(band.den)?)
    }

    /// The share moved onto the band, the nearest edge when it is outside.
    pub fn clamped(&self, band: Band) -> Option<Self> {
        if self.num.checked_mul(band.den)? > self.den.checked_mul(band.num)? {
            return Some(Self { num: self.den.checked_mul(band.num)?, den: self.den.checked_mul(band.den)? });
        }
        if self.num.checked_mul(band.num)? < self.den.checked_mul(band.den)? {
            return Some(Self { num: self.num.checked_mul(band.den)?, den: self.num.checked_mul(band.num)? });
        }
        Some(*self)
    }

    /// The largest band, in bits, that a support of `n` symbols with `b`-bit weights can check
    /// when the band is held at `2^scale`.
    pub fn widest_band(b: u32, n: usize, scale: u32) -> Option<u32> {
        let symbols = (n.max(1) as u128).next_power_of_two().trailing_zeros();
        127u32.checked_sub(2 * b)?.checked_sub(symbols)?.checked_sub(scale)
    }
}

#[cfg(test)]
mod tests {
    use super::{Band, Share};

    /// The same distribution twice is a ratio of one, whatever the counts are.
    #[test]
    fn the_same_distribution_is_one() {
        let a = Share::of(3, 10, 30, 100).expect("a share");
        let b = Share::of(1, 4, 25, 100).expect("a share");
        assert!(a.same(&b).expect("compared"), "3/10 and 1/4 against the same reference are both one");
        assert!(!a.larger(&b).expect("compared"));
    }

    /// A weight twice as large as the reference's is a ratio of two, by product and not by field.
    #[test]
    fn double_is_two() {
        let s = Share::of(2, 10, 1, 10).expect("a share");
        assert!(s.same(&Share { num: 2, den: 1 }).expect("compared"));
        assert!(s.larger(&Share { num: 1, den: 1 }).expect("compared"));
    }

    /// A zero on either side is not a ratio.
    #[test]
    fn a_zero_has_no_ratio() {
        assert!(Share::of(0, 10, 1, 10).is_none());
        assert!(Share::of(1, 10, 0, 10).is_none());
        assert!(Share::of(1, 0, 1, 10).is_none());
    }

    /// A band of one is the share one and nothing else.
    #[test]
    fn a_band_of_one_is_one() {
        let one = Band::new(1, 1).expect("a band");
        assert!(Share { num: 1, den: 1 }.inside(one).expect("checked"));
        assert!(!Share { num: 2, den: 1 }.inside(one).expect("checked"));
        assert!(!Share { num: 1, den: 2 }.inside(one).expect("checked"));
        assert!(Band::new(1, 2).is_none(), "a ratio below one is not a band");
    }

    /// The band holds at the edge and refuses one step past it, and the clamp lands on the edge.
    #[test]
    fn the_band_and_its_edge() {
        let two = Band::new(2, 1).expect("a band");
        assert!(Share { num: 2, den: 1 }.inside(two).expect("checked"));
        assert!(Share { num: 1, den: 2 }.inside(two).expect("checked"));
        assert!(!Share { num: 3, den: 1 }.inside(two).expect("checked"));
        assert!(!Share { num: 1, den: 3 }.inside(two).expect("checked"));
        let high = Share { num: 5, den: 1 }.clamped(two).expect("clamped");
        assert!(high.inside(two).expect("checked"));
        assert!(high.same(&Share { num: 2, den: 1 }).expect("compared"));
        let low = Share { num: 1, den: 5 }.clamped(two).expect("clamped");
        assert!(low.same(&Share { num: 1, den: 2 }).expect("compared"));
    }

    /// The budget a policy step usually wants, turned into a band and checked at its edge.
    ///
    /// `0.01` nats is `0.0144` bits, so `R = 1.010050` and a symbol may move by one percent. A
    /// share at one percent is inside, at two percent is outside, and the clamp puts it on the
    /// edge. This is the number a caller should pass instead of guessing a coefficient.
    #[test]
    fn a_hundredth_of_a_nat_is_one_percent() {
        let band = Band::new(66_195, 65_536).expect("a band");
        assert!(Share { num: 101, den: 100 }.inside(band).expect("checked"), "one percent is inside");
        assert!(!Share { num: 102, den: 100 }.inside(band).expect("checked"), "two percent is outside");
        assert!(Share { num: 102, den: 100 }.clamped(band).expect("clamped").inside(band).expect("checked"));
        let wide = Band::new(72_428, 65_536).expect("a band");
        assert!(wide.num > band.num, "a tenth of a nat is a wider band");
    }

    /// The budget table, row by row: each pair is a band whose edge sits between two percentages.
    ///
    /// A policy step's divergence budget is usually `0.01` to `0.1` nats. In bits that is
    /// `0.0144` to `0.1443`, and as a band at `2^16` it is these five pairs. Each row is checked
    /// at its own edge, so the table in the module's header is a measurement and not a claim.
    #[test]
    fn the_budget_table() {
        for ((band_num, inside), outside) in [
            ((65_865u128, 1_005u128), 1_006u128),
            ((66_195, 1_010), 1_020),
            ((66_860, 1_020), 1_030),
            ((68_896, 1_050), 1_060),
            ((72_428, 1_100), 1_110),
        ] {
            let band = Band::new(band_num, 65_536).expect("a band");
            assert!(
                Share { num: inside, den: 1_000 }.inside(band).expect("checked"),
                "{inside}/1000 should be inside a band of {}/65536",
                band_num
            );
            assert!(
                !Share { num: outside, den: 1_000 }.inside(band).expect("checked"),
                "{outside}/1000 should be outside a band of {}/65536",
                band_num
            );
        }
    }

    /// The width the module claims, walked at the boundary: the widest weight, the full support.
    ///
    /// `B = 48`, `N = 256` and a band at `2^16` leave seven bits: a factor of 128 a symbol. The
    /// widest weight that occurs is `(2^48 - 1) * 256 * (2^48 - 1)`, just under `2^104`, so the
    /// products stay under `2^127`. This is the number that says whether the ratio needs more
    /// than `u128`, and it is a test and not an argument.
    #[test]
    fn the_width_at_the_boundary() {
        const B: u32 = 48;
        const N: u128 = 256;
        assert_eq!(Share::widest_band(B, N as usize, 16), Some(7));
        let widest = (1u128 << B) - 1;
        let total = widest * N;
        let s = Share::of(widest, total, widest, total).expect("a share");
        let seven = Band::new(128 * (1 << 16), 1 << 16).expect("a band");
        assert!(s.inside(seven).expect("checked"), "the widest weights against themselves are one");
        assert!(s.clamped(seven).is_some());
        let too_wide = Band::new(256 * (1 << 16), 1 << 16).expect("a band");
        // The widest weight that actually occurs is (2^48 - 1) * 256 * (2^48 - 1), just under
        // 2^104, so it squeezes one bit further than the bound. The exact power is the case
        // below, and it refuses: that is the bit the module promises and not a coincidence.
        assert_eq!(s.inside(too_wide), Some(true));
        let exact = Share { num: 1u128 << 104, den: 1u128 << 104 };
        assert!(exact.inside(seven).is_some(), "seven bits is inside the promise");
        assert!(exact.inside(too_wide).is_none(), "eight bits is not");
    }

    /// Every clamped share is inside its band, and the band is the bound on the divergence.
    #[test]
    fn every_clamped_share_is_inside() {
        let band = Band::new(68_896, 65_536).expect("a band");
        let mut num = 1u128;
        while num < (1u128 << 40) {
            for den in [1u128, 7, 1000, 1 << 20] {
                let c = Share { num, den }.clamped(band).expect("clamped");
                assert!(c.inside(band).expect("checked"), "{num}/{den}");
            }
            num = num * 3 + 1;
        }
    }
}
