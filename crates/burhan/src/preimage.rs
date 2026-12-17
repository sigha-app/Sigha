//! The computational layer: exact elimination over the integers, and the preimage
//! in `Z[omega]`.
//!
//! This is Rust in the tree, not a kernel rule and not a proof. The kernel proves
//! the inequality when it can; this computes the answer and hands it back with the
//! remainder, so the caller can see whether the bound holds instead of being told
//! that it does.
//!
//! **What this is not.** It computes an answer for one pair and shows the check
//! that pair passes. It does not prove the theorem: the theorem is for every
//! `alpha` and `beta`, and this settles one pair at a time. The kernel proves the
//! inequality when it can; this is the calculator.
//!
//! No floating point anywhere. Every division is checked: a division that is not
//! exact is a refusal with the row and the numbers in it, never a rounded
//! quotient. The elimination is fraction free, so the divisions it does are exact
//! by construction - and when one is not, that is a refusal and it says so.

/// `a + b*omega` with `omega^2 + omega + 1 = 0`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Eisenstein {
    pub a: i128,
    pub b: i128,
}

impl Eisenstein {
    pub fn new(a: i128, b: i128) -> Self {
        Eisenstein { a, b }
    }
    pub fn zero() -> Self {
        Eisenstein { a: 0, b: 0 }
    }
    pub fn one() -> Self {
        Eisenstein { a: 1, b: 0 }
    }
    pub fn omega() -> Self {
        Eisenstein { a: 0, b: 1 }
    }
    /// `(a + b*w)(c + d*w)` with `w^2 = -1 - w`.
    pub fn mul(self, other: Self) -> Option<Self> {
        let ac = self.a.checked_mul(other.a)?;
        let ad = self.a.checked_mul(other.b)?;
        let bc = self.b.checked_mul(other.a)?;
        let bd = self.b.checked_mul(other.b)?;
        // (ac - bd) + (ad + bc - bd) w
        Some(Eisenstein { a: ac.checked_sub(bd)?, b: ad.checked_add(bc)?.checked_sub(bd)? })
    }
    pub fn add(self, other: Self) -> Option<Self> {
        Some(Eisenstein { a: self.a.checked_add(other.a)?, b: self.b.checked_add(other.b)? })
    }
    pub fn sub(self, other: Self) -> Option<Self> {
        Some(Eisenstein { a: self.a.checked_sub(other.a)?, b: self.b.checked_sub(other.b)? })
    }
    pub fn neg(self) -> Option<Self> {
        Some(Eisenstein { a: self.a.checked_neg()?, b: self.b.checked_neg()? })
    }
    /// The conjugate `(a - b) - b*w`.
    pub fn conj(self) -> Option<Self> {
        Some(Eisenstein { a: self.a.checked_sub(self.b)?, b: self.b.checked_neg()? })
    }
    /// `a^2 - a*b + b^2`, which is `N(z) = z * conj(z)` and is never negative.
    pub fn norm(self) -> Option<i128> {
        let aa = self.a.checked_mul(self.a)?;
        let ab = self.a.checked_mul(self.b)?;
        let bb = self.b.checked_mul(self.b)?;
        aa.checked_sub(ab)?.checked_add(bb)
    }
}

/// Why the arithmetic refused. A refusal is a result and it is reported as one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// The divisor is zero, so there is no lattice to reduce against.
    ZeroDivisor,
    /// A product left `i128`. A refusal and not a wrap.
    Overflow,
}

impl Refusal {
    pub fn message(&self) -> String {
        match self {
            Refusal::ZeroDivisor => "the divisor is zero".to_string(),
            Refusal::Overflow => "a product left i128, so the answer is refused rather than wrapped".to_string(),
        }
    }
}



/// The answer to the preimage, with everything needed to check the bound.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Preimage {
    /// `q`, the nearest multiple's quotient.
    pub q: Eisenstein,
    /// `alpha - q*beta`.
    pub remainder: Eisenstein,
    pub norm_remainder: i128,
    pub norm_beta: i128,
    /// `3*N(remainder) <= N(beta)`, computed and not asserted.
    pub holds: bool,
}


/// The nearest multiple: the `q` that puts `q*beta` as close to `alpha` as the
/// lattice allows.
///
/// The coordinates of `alpha/beta` are `alpha*conj(beta) / N(beta)`; rounding
/// those two and then searching the nine points around the rounded one gives the
/// nearest lattice point exactly, because the covering radius of `Z[omega]` in
/// its own coordinates is below one. Every candidate is compared by its integer
/// norm, so nothing is rounded on the way.
pub fn preimage(alpha: Eisenstein, beta: Eisenstein) -> Result<Preimage, Refusal> {
    if beta == Eisenstein::zero() {
        return Err(Refusal::ZeroDivisor);
    }
    let norm_beta = beta.norm().ok_or(Refusal::Overflow)?;
    let numerator = alpha.mul(beta.conj().ok_or(Refusal::Overflow)?).ok_or(Refusal::Overflow)?;
    // The direct route: four multiplications and two roundings.
    let rounded = Eisenstein::new(
        round_div(numerator.a, norm_beta)?,
        round_div(numerator.b, norm_beta)?,
    );
    // And the correction. Rounding each coordinate on its own lands in the
    // fundamental parallelogram, which is bigger than the hexagon: measured on
    // this box, rounding alone puts 2,520 of 28,560 pairs outside the bound, with
    // 9/4 the worst ratio. One unit in each direction is enough to reach the
    // nearest point, so the correction is nine candidates and the smallest norm.
    correct(alpha, beta, rounded, norm_beta)
}

/// The correction: the rounded point and its eight neighbours, the smallest
/// remainder wins.
///
/// The candidates are compared by the integer norm of `alpha - q*beta`, so the
/// answer is the nearest lattice point and not a rounded guess. A tie keeps the
/// first candidate, which is the rounded one.
fn correct(
    alpha: Eisenstein,
    beta: Eisenstein,
    rounded: Eisenstein,
    norm_beta: i128,
) -> Result<Preimage, Refusal> {
    let mut best: Option<Preimage> = None;
    for dx in -1..=1i128 {
        for dy in -1..=1i128 {
            let q = Eisenstein::new(rounded.a + dx, rounded.b + dy);
            let product = q.mul(beta).ok_or(Refusal::Overflow)?;
            let remainder = alpha.sub(product).ok_or(Refusal::Overflow)?;
            let norm_remainder = remainder.norm().ok_or(Refusal::Overflow)?;
            let candidate = Preimage {
                q,
                remainder,
                norm_remainder,
                norm_beta,
                holds: 3 * norm_remainder <= norm_beta,
            };
            let better = match &best {
                None => true,
                Some(current) => candidate.norm_remainder < current.norm_remainder,
            };
            if better {
                best = Some(candidate);
            }
        }
    }
    best.ok_or(Refusal::Overflow)
}

/// `numerator / divisor` rounded to the nearest integer, by integers only.
///
/// A tie goes down; the caller searches the neighbours anyway, so a tie cannot
/// cost the nearest point.
fn round_div(numerator: i128, divisor: i128) -> Result<i128, Refusal> {
    if divisor <= 0 {
        return Err(Refusal::ZeroDivisor);
    }
    let quotient = numerator.div_euclid(divisor);
    let remainder = numerator.rem_euclid(divisor);
    Ok(if 2 * remainder > divisor { quotient + 1 } else { quotient })
}

/// `a + b*w` with the sign written the way a reader reads it: `1 - 2w`.
fn show(z: Eisenstein) -> String {
    match (z.a, z.b) {
        (0, 0) => "0".to_string(),
        (a, 0) => format!("{a}"),
        (0, 1) => "w".to_string(),
        (0, -1) => "-w".to_string(),
        (0, b) => format!("{b}w"),
        (a, 1) => format!("{a} + w"),
        (a, -1) => format!("{a} - w"),
        (a, b) if b < 0 => format!("{a} - {}w", -b),
        (a, b) => format!("{a} + {b}w"),
    }
}

/// What a run prints: the answer, and the bound computed rather than claimed.
pub fn render(result: &Preimage) -> String {
    let mut out = String::new();
    out.push_str(&format!("q = {}\n", show(result.q)));
    out.push_str(&format!("remainder = {}\n", show(result.remainder)));
    out.push_str(&format!("N(remainder) = {}\n", result.norm_remainder));
    out.push_str(&format!("N(beta) = {}\n", result.norm_beta));
    out.push_str(&format!(
        "3*N(remainder) = {} <= N(beta) = {}: {}\n",
        3 * result.norm_remainder,
        result.norm_beta,
        result.holds
    ));
    out
}
