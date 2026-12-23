//! A model whose probabilities are counted, not approximated.
//!
//! The engine's transformer cannot be exact: the weights are integers, but every layer runs
//! a softmax (`exp`, transcendental) and an RMS norm (`sqrt`), so a distribution over its
//! vocabulary is an approximation no matter how the dots are computed. What can be exact is
//! a model built from integer weights and a finite state machine: a table of `u32` weights,
//! one row per state, and the probability of a symbol is its weight over the row's sum - a
//! rational number with an integer numerator and denominator.
//!
//! This crate is that model, kept outside the transformer path on purpose. It prints a
//! distribution as fractions, checks that the fractions sum to exactly one by integer
//! arithmetic, and then computes the same distribution in f32 to show where the float loses
//! what the integers kept.
//!
//! The smallest thing that carries the idea: 64 states, 32 symbols, `u32` weights. A bigger
//! table changes the numbers and nothing else.

pub const STATES: usize = 64;
pub const SYMBOLS: usize = 32;

/// The transition table: the machine's next state is a function of (state, symbol).
pub fn next_state(state: usize, symbol: usize) -> usize {
    (state * 7 + symbol * 13 + 3) % STATES
}

/// A weight table, filled deterministically: the same table on every run and every machine.
pub fn weights() -> Vec<[u32; SYMBOLS]> {
    let mut s: u64 = 0x2545F4914F6CDD1D;
    let mut table = vec![[0u32; SYMBOLS]; STATES];
    for row in table.iter_mut() {
        for w in row.iter_mut() {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *w = ((s >> 33) as u32 % 1_000_000) + 1;
        }
    }
    table
}

pub fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// The exact distribution of a state: one reduced fraction per symbol.
pub fn distribution(row: &[u32; SYMBOLS]) -> Vec<(u128, u128)> {
    let total: u128 = row.iter().map(|&w| w as u128).sum();
    row.iter()
        .map(|&w| {
            let g = gcd(w as u128, total).max(1);
            (w as u128 / g, total / g)
        })
        .collect()
}

/// Is the sum of these fractions exactly one? Cross-multiplied in u128, no float anywhere.
pub fn sums_to_one(d: &[(u128, u128)]) -> bool {
    let mut den: u128 = 1;
    for &(_, dd) in d {
        let g = gcd(den, dd);
        den = den / g * dd;
    }
    let mut num: u128 = 0;
    for &(n, dd) in d {
        num += n * (den / dd);
    }
    num == den
}

/// The largest weight's index: the machine's decision, first one on a tie.
pub fn argmax(row: &[u32; SYMBOLS]) -> usize {
    let mut best = 0usize;
    for i in 1..row.len() {
        if row[i] > row[best] {
            best = i;
        }
    }
    best
}

fn main() {
    let table = weights();
    println!("integer model: {STATES} states x {SYMBOLS} symbols, u32 weights, no float in the count");
    let row = &table[0];
    let total: u128 = row.iter().map(|&w| w as u128).sum();
    println!("\nstate 0: total weight {total}");
    println!("  exact distribution (reduced fractions):");
    let d = distribution(row);
    for (y, &(n, dd)) in d.iter().enumerate().take(8) {
        println!("    P(symbol {y:2}) = {n}/{dd}");
    }
    println!("    ... {} more symbols", SYMBOLS - 8);
    let mut all_one = true;
    for (s, row) in table.iter().enumerate() {
        if !sums_to_one(&distribution(row)) {
            all_one = false;
            println!("  state {s}: the fractions do NOT sum to one");
        }
    }
    println!("\n  every state's fractions sum to exactly one: {all_one}");

    let mut worst: f32 = 0.0;
    let mut collapsed = 0usize;
    for row in table.iter() {
        let t: f32 = row.iter().map(|&w| w as f32).sum();
        let s: f32 = row.iter().map(|&w| w as f32 / t).sum();
        worst = worst.max((s - 1.0).abs());
        let p: Vec<f32> = row.iter().map(|&w| w as f32 / t).collect();
        for i in 0..SYMBOLS {
            for j in (i + 1)..SYMBOLS {
                if p[i] == p[j] && row[i] != row[j] {
                    collapsed += 1;
                }
            }
        }
    }
    println!("\nf32 on the same table:");
    println!("  worst |sum - 1| over the {STATES} states: {worst:e}");
    println!("  distinct probabilities f32 maps to the same value: {collapsed}");

    let mut s = 0usize;
    let mut path = Vec::new();
    for _ in 0..8 {
        let y = argmax(&table[s]);
        path.push(format!("{s}->{y}"));
        s = next_state(s, y);
    }
    println!("\nwalk (state->symbol): {}", path.join(" "));
    println!("final state: {s}");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_states_fractions_sum_to_exactly_one() {
        for (s, row) in weights().iter().enumerate() {
            assert!(sums_to_one(&distribution(row)), "state {s}: the exact fractions do not sum to one");
        }
    }

    #[test]
    fn the_fractions_are_reduced() {
        for row in weights().iter() {
            for (n, dd) in distribution(row) {
                assert_eq!(gcd(n, dd), 1, "fraction {n}/{dd} is not in lowest terms");
            }
        }
    }

    #[test]
    fn f32_does_not_sum_to_one() {
        let mut bad = 0;
        for row in weights().iter() {
            let t: f32 = row.iter().map(|&w| w as f32).sum();
            let s: f32 = row.iter().map(|&w| w as f32 / t).sum();
            if s != 1.0 {
                bad += 1;
            }
        }
        assert!(bad > 0, "f32 summed to one in every state, so this measurement says nothing");
    }
}
