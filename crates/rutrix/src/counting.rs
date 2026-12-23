//! The counting model: a finite-state model over an alphabet whose probabilities are exact
//! fractions, declared by [`model!`](crate::model!).
//!
//! The model is a table of `u32` counts: row `s` holds one weight per symbol, and the
//! probability of a symbol in state `s` is that weight over the row's sum, reduced. No
//! float appears in the model; [`Frac`] carries the value and the row check is an equality
//! on `u128` cross-multiplications.
//!
//! The weights are data. They come from a text through [`count_rows`], or from a file
//! through the loader the macro generates - never from constants written into this file.

use crate::exact::gcd_u128;

/// What the engine needs to know about a model it runs: how many states it has, how many
/// symbols it emits, and the distribution it gives from a state.
pub trait CountModel {
    fn states(&self) -> usize;
    fn alphabet(&self) -> usize;
    /// The distribution over the alphabet in `state`, as reduced fractions.
    fn forward(&self, state: usize) -> Result<Vec<crate::exact::Frac>, String>;
    /// Every row sums to one exactly, checked by cross-multiplication in `u128`.
    fn rows_sum_to_one(&self) -> Result<(), String>;
}

crate::model! {
    /// The counting model: 64 states over a 32-symbol alphabet, `u32` weights, and a row of
    /// reduced fractions out. The weights are loaded from a table (`from_text` or
    /// [`count_rows`]); the shape is declared here and checked at load.
    Counting {
        states: 64,
        alphabet: 32,
        weights: u32,
    }
}

/// Declare a counting model: its state count, alphabet, weight type and output type.
///
/// The macro generates the type, the loader, the shape accessors and the [`CountModel`]
/// implementation, so the declaration is the only place the shape is written. The weights
/// are read from the text it is given; a table whose dimensions disagree with the
/// declaration is refused at load, not discovered later.
///
/// ```ignore
/// model! {
///     Counting {
///         states: 64,
///         alphabet: 32,
///         weights: u32,
///     }
/// }
/// ```
#[macro_export]
macro_rules! model {
    (
        $(#[$meta:meta])*
        $name:ident {
            states: $states:expr,
            alphabet: $alphabet:expr,
            weights: $weights:ty,
        }
    ) => {
        $(#[$meta])*
        pub struct $name {
            rows: Vec<Vec<$weights>>,
            state: usize,
        }

        impl $name {
            /// The number of states this model declares.
            pub const STATES: usize = $states;
            /// The number of symbols this model declares.
            pub const ALPHABET: usize = $alphabet;

            /// A model over rows that already have the declared shape. A row of the wrong
            /// length is refused: a table that does not fit its declaration is not a
            /// smaller model, it is a different one.
            pub fn from_rows(rows: Vec<Vec<$weights>>) -> Result<Self, String> {
                if rows.len() != Self::STATES {
                    return Err(format!(
                        "{}: {} states, the declaration says {}",
                        stringify!($name),
                        rows.len(),
                        Self::STATES
                    ));
                }
                for (i, row) in rows.iter().enumerate() {
                    if row.len() != Self::ALPHABET {
                        return Err(format!(
                            "{}: state {i} has {} symbols, the declaration says {}",
                            stringify!($name),
                            row.len(),
                            Self::ALPHABET
                        ));
                    }
                }
                Ok(Self { rows, state: 0 })
            }

            /// Load from text: one row per line, one integer weight per symbol, fields
            /// separated by whitespace. This is how the weights get in - the data lives in a
            /// file, not in the source.
            pub fn from_text(text: &str) -> Result<Self, String> {
                let mut rows = Vec::new();
                for (n, line) in text.lines().enumerate() {
                    let line = line.trim();
                    if line.is_empty() || line.starts_with('#') {
                        continue;
                    }
                    let mut row = Vec::new();
                    for field in line.split_whitespace() {
                        let w: $weights = field.parse().map_err(|_| {
                            format!("{}: line {}: `{field}` is not a weight", stringify!($name), n + 1)
                        })?;
                        row.push(w);
                    }
                    rows.push(row);
                }
                Self::from_rows(rows)
            }

            pub fn rows(&self) -> &[Vec<$weights>] {
                &self.rows
            }

            /// The state the next `forward` reads: the model is stateless, so the state is
            /// whatever the last token set it to.
            pub fn last_state(&self) -> usize {
                self.state
            }

            /// Set the state from a token id. A token outside the table is refused rather
            /// than wrapped: a symbol the alphabet does not have is not a symbol.
            pub fn set_state(&mut self, state: usize) -> Result<(), String> {
                if state >= Self::STATES {
                    return Err(format!(
                        "{}: state {state} is outside the {} states",
                        stringify!($name),
                        Self::STATES
                    ));
                }
                self.state = state;
                Ok(())
            }

            /// The row sum: the denominator every probability in the row shares.
            pub fn row_sum(&self, state: usize) -> Result<u128, String> {
                let row = self
                    .rows
                    .get(state)
                    .ok_or_else(|| format!("{}: no state {state}", stringify!($name)))?;
                let mut sum: u128 = 0;
                for &w in row {
                    sum = sum.checked_add(w as u128).ok_or_else(|| {
                        format!("{}: row {state} overflows u128", stringify!($name))
                    })?;
                }
                if sum == 0 {
                    return Err(format!(
                        "{}: row {state} sums to zero, so it has no distribution",
                        stringify!($name)
                    ));
                }
                Ok(sum)
            }
        }

        impl $crate::counting::CountModel for $name {
            fn states(&self) -> usize {
                Self::STATES
            }

            fn alphabet(&self) -> usize {
                Self::ALPHABET
            }

            fn forward(&self, state: usize) -> Result<Vec<$crate::exact::Frac>, String> {
                let den = self.row_sum(state)?;
                let row = &self.rows[state];
                let mut out = Vec::with_capacity(row.len());
                for &w in row {
                    out.push($crate::exact::Frac::new(w as u128, den)?);
                }
                Ok(out)
            }

            /// Each row's fractions are added exactly and the sum must be `1`, and the check
            /// is done on the cross-multiplied terms in `u128` rather than by summing floats:
            /// `sum(n_i/d_i) == 1` is `sum(n_i * (D/d_i)) == D` for a common `D`, and that is
            /// an integer equality.
            fn rows_sum_to_one(&self) -> Result<(), String> {
                for state in 0..Self::STATES {
                    let row = self.forward(state)?;
                    let mut lcm: u128 = 1;
                    for f in &row {
                        lcm = lcm / gcd_u128(lcm, f.den()) * f.den();
                    }
                    let mut total: u128 = 0;
                    for f in &row {
                        let factor = lcm / f.den();
                        let term = f.num().checked_mul(factor).ok_or_else(|| {
                            format!("rows_sum_to_one: state {state} overflows u128")
                        })?;
                        total = total.checked_add(term).ok_or_else(|| {
                            format!("rows_sum_to_one: state {state} overflows u128")
                        })?;
                    }
                    if total != lcm {
                        return Err(format!(
                            "rows_sum_to_one: state {state} sums to {total}/{lcm}, not 1"
                        ));
                    }
                }
                Ok(())
            }
        }
    };
}

impl Counting {
    /// Greedy generation with no cache, because the table has nothing to cache: the state is
    /// the last token and the row is read straight out of it. The decision is made on the
    /// exact fractions ([`crate::exact::argmax`]), so the token chosen is the token with the
    /// largest probability, not the largest float image of one.
    pub fn generate_ids(&mut self, prompt: &[u32], max_new: usize) -> Result<Vec<u32>, String> {
        let mut token = *prompt
            .last()
            .ok_or_else(|| "counting: empty prompt, there is no state to start from".to_string())?;
        let mut out = Vec::with_capacity(max_new);
        for _ in 0..max_new {
            self.set_state(token as usize % self.states())?;
            let row = self.forward(self.last_state())?;
            let best = crate::exact::argmax(&row)
                .ok_or_else(|| "counting: an empty row has no next token".to_string())?;
            out.push(best as u32);
            token = best as u32;
        }
        Ok(out)
    }
}

/// Count symbol transitions in `text` into `states x alphabet` rows of `u32` weights.
///
/// The state is the symbol just seen (`states` of them, so `states == alphabet` for this
/// generator), and each line's symbols are counted as transitions. This is the "the weights
/// come from data" half: a text goes in, a table comes out, and nothing about the numbers is
/// written into the source.
pub fn count_rows(text: &str, states: usize, alphabet: usize) -> Vec<Vec<u32>> {
    let mut rows = vec![vec![0u32; alphabet]; states];
    for line in text.lines() {
        // The line is read once: the symbol before is kept in hand instead of collecting the
        // line into a vector so a window can walk it. A field that is not a number is skipped
        // and does not break the chain, which is what the filter did before.
        let mut prev: Option<usize> = None;
        for field in line.split_whitespace() {
            let Ok(sym) = field.parse::<usize>() else { continue };
            if let Some(from) = prev {
                let to = sym % alphabet;
                rows[from][to] = rows[from][to].saturating_add(1);
            }
            prev = Some(sym % states);
        }
    }
    rows
}
