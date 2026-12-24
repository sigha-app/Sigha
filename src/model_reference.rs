//! The model's number, and the line that says which model it is a number about.
//!
//! The table has one reference and it is [`crate::reference`]. The model has three numbers in
//! circulation and they are not three measurements of one thing:
//!
//! ```text
//! 4.2426   examples/train_tf.rs      crate::transformer::Transformer, trained, from a checkpoint
//! 5.5793   examples/gate_transformer  that example's own `Model`, 20,000 updates from seed 12345
//! 6.4882   the same example, an older tree (it reads 8.9058 at e1b9cf6 and 5.5793 at 51224bc1)
//! ```
//!
//! Two of those are different models that share a name, and the third is a state of one of them.
//! A number that names no model is the same fault as a number that names no split: it cannot be
//! compared, and it cannot be broken when it moves.
//!
//! # What this measures
//!
//! A model is handed in, the text is walked one position at a time, and the model's own logits
//! are read through a softmax: the cost of the symbol that came, and whether the largest logit
//! named it. Nothing here trains and nothing here is part of the model's pass - the module reads
//! [`crate::transformer::Transformer::logits`] and writes a line.
//!
//! # The line is the number
//!
//! [`ModelLine::text`] carries the configuration, the split, the positions, the updates and seed
//! the model was built with, its parameter count, the bits a character, the accuracy, the two
//! corpus fingerprints, and the command that reproduces it. A number without that line is not
//! comparable and should not be quoted; [`ModelLine::same`] is what a guard compares.

use crate::reference::fold;
use crate::transformer::Transformer;

/// One measurement of one model, with everything needed to compare it to another.
#[derive(Clone, Debug)]
pub struct ModelLine {
    /// Which model, named as its file names it: `train_tf` or `gate_transformer`, and what state.
    pub configuration: String,
    /// The command that reproduces this line.
    pub command: String,
    /// The split, as it should be quoted.
    pub split: String,
    /// The training bytes and their fingerprint, and the held-out bytes and theirs.
    pub train_bytes: usize,
    pub train_fold: u64,
    pub test_bytes: usize,
    pub test_fold: u64,
    /// How many positions were read, and from where.
    pub positions: usize,
    pub context: usize,
    /// What the model was built with: its parameters, the updates it saw, and the seed.
    pub parameters: usize,
    pub updates: usize,
    pub seed: u64,
    /// The number.
    pub bits: f64,
    pub accuracy: f64,
}

impl ModelLine {
    /// The line a number has to carry to be comparable.
    pub fn text(&self) -> String {
        format!(
            "MODEL|{}|command {}|split {}|train {} bytes fold {:016x}|test {} bytes fold {:016x}|positions {} from {}|context {}|parameters {}|updates {}|seed {}|{:.4} bits|accuracy {:.2}%",
            self.configuration,
            self.command,
            self.split,
            self.train_bytes,
            self.train_fold,
            self.test_bytes,
            self.test_fold,
            self.positions,
            self.context,
            self.context,
            self.parameters,
            self.updates,
            self.seed,
            self.bits,
            self.accuracy
        )
    }

    /// Whether this measurement is the same number as another: the same model, the same split,
    /// the same positions, and the same bits and accuracy.
    pub fn same(&self, other: &Self) -> bool {
        self.configuration == other.configuration
            && self.split == other.split
            && self.positions == other.positions
            && self.test_fold == other.test_fold
            && self.updates == other.updates
            && self.seed == other.seed
            && self.bits == other.bits
            && self.accuracy == other.accuracy
    }
}

/// What a measurement needs to know about the model besides the model itself.
#[derive(Clone, Copy, Debug)]
pub struct Setup<'a> {
    /// Which model, and which state of it: `train_tf, trained`, `gate_transformer, 20000 updates`.
    pub configuration: &'a str,
    /// The command that reproduces the line.
    pub command: &'a str,
    /// How many positions of context the model reads.
    pub context: usize,
    /// How many updates the model saw, and the seed it was built with.
    pub updates: usize,
    pub seed: u64,
}

/// Measure a trained model on a held-out text: what each position's symbol cost, and whether the
/// model's largest logit named it.
///
/// The model is read through [`Transformer::logits`] and nothing else, so this is the same
/// measurement for any configuration: the difference between two lines is the difference between
/// two models, not between two ways of measuring.
pub fn measure(model: &Transformer, train: &[u8], test: &[u8], setup: Setup<'_>) -> ModelLine {
    let Setup { configuration, command, context, updates, seed } = setup;
    let mut sum = 0f64;
    let mut right = 0usize;
    let mut positions = 0usize;
    let mut position = context;
    while position < test.len() {
        let logits = model.logits(&test[position - context..position]);
        let target = usize::from(test[position]);
        let top = logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let mut total = 0f64;
        let mut wanted = 0f64;
        let mut best = 0usize;
        let mut best_logit = f32::NEG_INFINITY;
        for (symbol, logit) in logits.iter().enumerate() {
            let weight = f64::from(*logit - top).exp();
            total += weight;
            if symbol == target {
                wanted = weight;
            }
            if *logit > best_logit {
                best_logit = *logit;
                best = symbol;
            }
        }
        sum -= (wanted.max(1e-12) / total).log2();
        if best == target {
            right += 1;
        }
        positions += 1;
        position += 1;
    }
    ModelLine {
        configuration: configuration.to_string(),
        command: command.to_string(),
        split: format!("every position from {context}"),
        train_bytes: train.len(),
        train_fold: fold(train),
        test_bytes: test.len(),
        test_fold: fold(test),
        positions,
        context,
        parameters: model.parameters(),
        updates,
        seed,
        bits: sum / positions.max(1) as f64,
        accuracy: 100.0 * right as f64 / positions.max(1) as f64,
    }
}

#[cfg(test)]
mod tests {
    use super::{measure, Setup};
    use crate::transformer::{Config, Transformer};

    fn a_small_model() -> Transformer {
        Transformer::new(Config { d: 8, layers: 1, heads: 1, context: 4, vocab: 256 }, 7)
    }

    /// The measurement is the same every time: a line that moves between two runs of one model
    /// would be a measurement of the machine, not of the model.
    #[test]
    fn the_same_model_measures_the_same() {
        let model = a_small_model();
        let train: Vec<u8> = b"the same text twice over, and twice over again".to_vec();
        let test: Vec<u8> = b"twice over".to_vec();
        let setup = Setup { configuration: "a small model", command: "a test", context: 4, updates: 0, seed: 7 };
        let first = measure(&model, &train, &test, setup);
        let second = measure(&model, &train, &test, setup);
        assert!(first.same(&second), "{} against {}", first.text(), second.text());
        assert_eq!(first.positions, test.len() - 4);
        assert!(first.bits > 0.0 && first.bits.is_finite(), "{}", first.text());
    }

    /// The line carries every field a comparison needs, including the command.
    #[test]
    fn the_line_says_which_model_it_is_about() {
        let model = a_small_model();
        let train: Vec<u8> = b"the same text twice over".to_vec();
        let test: Vec<u8> = b"twice".to_vec();
        let line = measure(&model, &train, &test, Setup { configuration: "train_tf, trained", command: "cargo run --example train_tf", context: 4, updates: 40, seed: 12345 });
        let text = line.text();
        assert!(text.starts_with("MODEL|train_tf, trained|command cargo run --example train_tf|"), "{text}");
        assert!(text.contains("context 4|parameters "), "{text}");
        assert!(text.contains("updates 40|seed 12345|"), "{text}");
        assert!(text.contains("accuracy "), "{text}");
    }

    /// Two different models do not compare as the same, which is the fault this module exists to
    /// stop: 5.5793 and 6.4882 are two models, not two measurements of one.
    #[test]
    fn a_different_model_is_not_the_same_line() {
        let model = a_small_model();
        let train: Vec<u8> = b"the same text twice over".to_vec();
        let test: Vec<u8> = b"twice".to_vec();
        let here = measure(&model, &train, &test, Setup { configuration: "gate_transformer", command: "one", context: 4, updates: 0, seed: 12345 });
        let elsewhere = measure(&model, &train, &test, Setup { configuration: "train_tf", command: "one", context: 4, updates: 0, seed: 12345 });
        assert!(!here.same(&elsewhere), "a different configuration is a different number");
    }
}
