//! The held-out set: windows from a file the run never trains on, and the loss on them.
//!
//! A loss on the exchange a step was just taken on says the model fit that exchange. It says
//! nothing about the letters: at this size the exchange loss falls while the held-out loss rises,
//! and a run that printed only the first would call that learning. So the set is built here once,
//! from fixed positions, and every entry point prints the same number from the same code.

use crate::letters::Alphabet;
use crate::model::{Model, T, V};

pub struct HeldOut {
    pub path: String,
    pub windows: Vec<(usize, Vec<u8>, Vec<u8>)>,
    pub covered: usize,
    pub total: usize,
    pub stride: usize,
}

impl HeldOut {
    /// `count` windows of `T` symbols at fixed positions, one every `stride` symbols, taken from a
    /// file no step reads. `Err` says why there is no held-out set, so the absence is printed
    /// rather than silently skipped.
    pub fn load(path: &str, alphabet: &Alphabet, count: usize) -> Result<HeldOut, String> {
        let text = std::fs::read_to_string(path).map_err(|_| format!("no file at {path}"))?;
        let tokens: Vec<u32> = text.chars().map(|character| character as u32).collect();
        let symbols = alphabet.encode(&tokens);
        if count == 0 || symbols.len() < T * 2 {
            return Err(format!("{path} is {} symbols, a window is {T}", symbols.len()));
        }
        let stride = ((symbols.len() - T - 2) / count).max(1);
        let last = T + (count - 1) * stride;
        if last + 1 + T > symbols.len() {
            return Err(format!(
                "{path} is {} symbols, {count} windows of {T} do not fit",
                symbols.len()
            ));
        }
        let windows: Vec<(usize, Vec<u8>, Vec<u8>)> = (0..count)
            .map(|index| {
                let at = T + index * stride;
                (at, symbols[at..at + T].to_vec(), symbols[at + 1..at + 1 + T].to_vec())
            })
            .collect();
        Ok(HeldOut {
            path: path.to_string(),
            windows,
            covered: alphabet.covers(&tokens),
            total: tokens.len(),
            stride,
        })
    }

    /// What the set is: how many windows, where, and that no step reads them.
    pub fn header(&self) -> String {
        let first = self.windows[0].0;
        let last = self.windows[self.windows.len() - 1].0;
        format!(
            "{} windows of {T} from {}|positions {first}..{last}|stride {}|{} of {} symbols in the letters|never trained on",
            self.windows.len(),
            self.path,
            self.stride,
            self.covered,
            self.total
        )
    }

    /// The loss on the set: the reading a step takes, forward and logits, with no gradient and no
    /// update. Bits a symbol over every position of every window, and how many positions that was.
    pub fn loss(&self, model: &Model) -> (f64, usize) {
        let mut nll = 0f64;
        let mut seen = 0usize;
        for (_, tokens, targets) in &self.windows {
            let (h, _, _, _, _) = model.forward(tokens, false);
            let probs = model.logits(&h, tokens);
            for position in 0..T {
                let target = usize::from(targets[position]);
                nll -= f64::from(probs[position * V + target].max(1e-12)).log2();
                seen += 1;
            }
        }
        (nll / seen.max(1) as f64, seen)
    }
}
