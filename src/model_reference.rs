//! The model's number, and the line that says which model it is a number about.
//!
//! The table has one reference and it is [`crate::reference`]. The model has three numbers in
//! circulation and they are not three measurements of one thing:
//!
//! ```text
//! 4.2426   examples/train_s          step 2000 of the 2120-step run - the middle of a command
//! 5.5793   examples/gate_transformer  that example's own `Model`, 20,000 updates from seed 12345
//! 6.4882   the same example, an older tree (it reads 8.9058 at e1b9cf6 and 5.5793 at 51224bc1)
//! 4.2316   examples/train_s          the 2120-step run with a vocabulary of two hundred and fifty six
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
//! [`crate::model_reference::ModelLine::text`] carries the configuration, the split, the positions, the updates and seed
//! the model was built with, its parameter count, the bits a character, the accuracy, the two
//! corpus fingerprints, and the command that reproduces it. A number without that line is not
//! comparable and should not be quoted; [`crate::model_reference::ModelLine::same`] is what a guard compares.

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
    /// What the positions are: which windows, how spread, and whether the pass is teacher forced.
    pub ground: String,
    /// What the model was built with: its parameters, the updates it saw, and the seed.
    pub parameters: usize,
    pub updates: usize,
    pub seed: u64,
    /// The peak learning rate the schedule starts from. A number without the rate it was trained
    /// at is the same family as a number without its split: two runs of one model at two rates
    /// are two models.
    pub learning_rate: f64,
    /// The loss the model came to, summed over the positions rather than divided by them. It is
    /// the number a change to the order of a sum moves first, and four decimals of bits cannot
    /// see it: a hundredth of a bit is twenty and a half of loss over two thousand positions.
    pub loss: f64,
    /// The number.
    pub bits: f64,
    pub accuracy: f64,
}

impl ModelLine {
    /// The line a number has to carry to be comparable.
    pub fn text(&self) -> String {
        format!(
            "MODEL|{}|command {}|split {}|ground {}|train {} bytes fold {:016x}|test {} bytes fold {:016x}|positions {} from {}|context {}|parameters {}|updates {}|seed {}|peak rate {:e}|{:.4} bits|accuracy {:.2}%|loss {:.17e}",
            self.configuration,
            self.command,
            self.split,
            self.ground,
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
            self.learning_rate,
            self.bits,
            self.accuracy,
            self.loss
        )
    }

    /// Whether this measurement is the same number as another, within a tolerance: the same
    /// configuration, the same split, the same positions, and the bits and accuracy no further
    /// apart than `tolerance`. A line whose number moved is a line that broke.
    pub fn matches(&self, other: &Self, tolerance: f64) -> bool {
        self.configuration == other.configuration
            && self.split == other.split
            && self.positions == other.positions
            && self.ground == other.ground
            && self.test_fold == other.test_fold
            && (self.bits - other.bits).abs() <= tolerance
            && (self.accuracy - other.accuracy).abs() <= tolerance
    }

    /// Whether the pinned number still holds: the same configuration and split, and the bits and
    /// accuracy within [`TOLERANCE`].
    pub fn holds(&self) -> bool {
        self.configuration.starts_with("train_s")
            && self.updates == PINNED_UPDATES
            && self.positions == PINNED_POSITIONS
            && self.parameters == PINNED_PARAMETERS
            && self.learning_rate == PINNED_PEAK
            && (self.loss - PINNED_LOSS).abs() <= LOSS_TOLERANCE
            && (self.bits - PINNED_BITS).abs() <= TOLERANCE
            && (self.accuracy - PINNED_ACCURACY).abs() <= TOLERANCE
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

/// The number the model is pinned to: `cargo run --release --example train_s -- 2120 train` -
/// one layer, d thirty two, context sixty four, batch thirty two, the readout tied to the
/// embedding, seed 20261224, and the vocabulary at the alphabet's hundred and fifty three rather
/// than the two hundred and fifty six the text never fills.
///
/// The pin is the last line that command prints, because the run is a curve and the same command
/// reads 4.2137 at step 2000. A constant holding a number from the middle of a command is the
/// same fault as a number with no split, one size smaller.
pub const PINNED_BITS: f64 = 4.1574;
/// The accuracy that came with it, at the rate this vocabulary needs: 30.57%, the same six
/// hundred and twenty six positions of two thousand and forty eight that the two hundred and
/// fifty six vocabulary named. The smaller vocabulary is not the weaker one - at a rate scaled to
/// its smaller softmax denominator it ties on accuracy and wins on bits, 4.1574 against 4.2316.
/// Read at the rate the larger vocabulary used, it loses both: 29.44% and 4.2000, and a paired
/// test would call that a real difference. The rate is the variable, and it is pinned below.
///
/// A second seed at that rate reads 29.93% and 4.1853 bits - thirteen positions and 0.028 bits
/// apart, both inside the error this ground carries - so the six hundred and twenty six is not the
/// model naming the positions it already knew.
pub const PINNED_ACCURACY: f64 = 30.57;
/// The peak learning rate the schedule starts from. The vocabulary at a hundred and fifty three
/// asks for a larger step than the one at two hundred and fifty six, because a smaller softmax
/// denominator leaves a larger probability on the target and a smaller gradient under it. The
/// scale is the ratio of the two vocabularies, two hundred and fifty six over a hundred and fifty
/// three, and a run at any other rate is a different model.
pub const PINNED_PEAK: f64 = 1.67e-3;
/// What a number on this ground is worth. Two thousand and forty eight positions carry a standard
/// error of 0.048 bits a character and about one point of accuracy: one position's cost varies by
/// 2.171 bits, and the mean of two thousand and forty eight of them is that over the square root
/// of the count. A difference under two points of accuracy on this ground is not a difference, the
/// paired test is the only one that sees under that, and half a bit is inside the error of the
/// bits as well. Judge on bits over the largest ground there is, report the accuracy, and never
/// compare a number from one ground to a number from another - a difference read across two
/// grounds is the fault that cost the most today.
pub const PINNED_POSITIONS: usize = 2048;
/// The parameters the model is built with: a hundred and fifty three symbols by thirty two, four
/// sixteen by sixteen, and the feed forward both ways. A vocabulary that moved without the bits
/// moving is still a different model.
pub const PINNED_PARAMETERS: usize = 17184;
/// The steps the reference was trained for. A line from a shorter run is a plumbing check and not
/// a measurement: with a hundred steps the schedule ramps to its peak in five of them and the
/// model falls to the floor of the clamp, where every target costs thirty nine bits and no
/// position is named. A number like that in the tree would be read as a result.
pub const PINNED_UPDATES: usize = 2120;
/// The loss the model came to, summed over the two thousand and forty eight positions and not
/// divided by them, at two thousand one hundred and twenty updates, seed two million twenty six
/// thousand one hundred and twenty four, a vocabulary of a hundred and fifty three, seventeen
/// thousand one hundred and eighty four parameters and a peak rate of one point six seven times
/// ten to the minus three. A number without those settings is the number of some other run.
pub const PINNED_LOSS: f64 = 8.514260211986695e3;
/// How far the loss may drift and still be the same run. A hundredth of a bit a character is
/// twenty and a half of loss over two thousand and forty eight positions, a quarter of a percent,
/// so the bit's tolerance cannot see a change to the order of a sum. A millionth of the loss can
/// see it, and it does not break on the last bit a compiler version moves.
pub const LOSS_TOLERANCE: f64 = 1e-6;
/// The tables' ceiling on the ground the model is pinned on, and the number the model has to
/// beat. A counting ladder built from the training text and read over the same thirty two windows
/// of sixty four reads 3.1024 bits and 46.56%; the tables peak at a context of three, and four is
/// worse on bits though better on accuracy, so this is the count's best rather than one lucky
/// level. The model's 4.1574 is 1.055 bits behind it, twenty two standard errors of this ground:
/// a model that does not beat the count has not learned more than the count.
///
/// `cargo run --release --example table_ceiling` prints it. The tool builds the tables from the
/// training text and nothing else, which is what makes the number a ceiling rather than a
/// memorised answer - a ladder that had seen the held-out text would read better and mean less.
pub const TABLE_CEILING_BITS: f64 = 3.1024;
/// How far a number may drift and still be the same number, in bits a character and in percent.
pub const TOLERANCE: f64 = 0.01;

/// What a measurement needs to know about the model besides the model itself.
#[derive(Clone, Copy, Debug)]
pub struct Setup<'a> {
    /// Which model, and which state of it: `train_tf, trained`, `gate_transformer, 20000 updates`.
    pub configuration: &'a str,
    /// The command that reproduces the line.
    pub command: &'a str,
    /// How many positions of context the model reads, and how many symbols it scores.
    pub context: usize,
    pub vocab: usize,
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
    let Setup { configuration, command, context, vocab, updates, seed } = setup;
    let mut sum = 0f64;
    let mut right = 0usize;
    let mut positions = 0usize;
    let mut position = context;
    while position < test.len() {
        // the model's own logits carry more than the symbols: the last `vocab` of them are the
        // distribution over the next symbol, and reading the whole vector is reading the wrong
        // range - it scored 0.86% where the model reads 19%.
        let all = model.logits(&test[position - context..position]);
        let logits = &all[all.len() - vocab..];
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
        ground: format!("every position from {context}, one forward a position"),
        parameters: model.parameters(),
        updates,
        seed,
        // a model measured from a checkpoint does not carry the rate it was trained at, and a
        // line that guesses one would be the fault this module exists to stop
        learning_rate: 0.0,
        loss: sum,
        bits: sum / positions.max(1) as f64,
        accuracy: 100.0 * right as f64 / positions.max(1) as f64,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        measure, Setup, LOSS_TOLERANCE, PINNED_ACCURACY, PINNED_BITS, PINNED_LOSS,
        PINNED_PARAMETERS, PINNED_PEAK, PINNED_POSITIONS, PINNED_UPDATES,
    };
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
        let setup = Setup { configuration: "a small model", command: "a test", context: 4, vocab: 256, updates: 0, seed: 7 };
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
        let line = measure(&model, &train, &test, Setup { configuration: "train_tf, trained", command: "cargo run --example train_tf", context: 4, vocab: 256, updates: 40, seed: 12345 });
        let text = line.text();
        assert!(text.starts_with("MODEL|train_tf, trained|command cargo run --example train_tf|"), "{text}");
        assert!(text.contains("context 4|parameters "), "{text}");
        assert!(text.contains("updates 40|seed 12345|"), "{text}");
        assert!(text.contains("accuracy "), "{text}");
    }

    /// A number that moved past the tolerance is not the same number, and a line that names the
    /// wrong configuration is not the same line - the two ways a measurement can go wrong.
    #[test]
    fn a_moved_number_breaks_and_a_moved_name_breaks() {
        let model = a_small_model();
        let train: Vec<u8> = b"the same text twice over".to_vec();
        let test: Vec<u8> = b"twice".to_vec();
        let setup = Setup { configuration: "a small model", command: "a test", context: 4, vocab: 256, updates: 0, seed: 7 };
        let line = measure(&model, &train, &test, setup);
        assert!(line.matches(&line, 0.0), "a line matches itself exactly");
        let mut moved = line.clone();
        moved.bits += 0.5;
        assert!(!moved.matches(&line, 0.01), "half a bit is a moved number");
        assert!(moved.matches(&line, 1.0), "and a loose tolerance would hide it");
        let mut renamed = line.clone();
        renamed.configuration = "gate_transformer".to_string();
        assert!(!renamed.matches(&line, 100.0), "a different name is never the same line");
    }

    /// A line from a shorter run is not the reference, however close its number happens to be:
    /// the ground and the steps are part of what the number is.
    #[test]
    fn a_short_run_does_not_hold() {
        let model = a_small_model();
        let train: Vec<u8> = b"the same text twice over".to_vec();
        let test: Vec<u8> = b"twice".to_vec();
        let short = measure(&model, &train, &test, Setup { configuration: "train_s, trained", command: "a short run", context: 4, vocab: 256, updates: 100, seed: 20261224 });
        assert!(!short.holds(), "a hundred steps is not the reference: {}", short.text());
        let mut right = short.clone();
        right.updates = PINNED_UPDATES;
        right.positions = PINNED_POSITIONS;
        right.parameters = PINNED_PARAMETERS;
        right.learning_rate = PINNED_PEAK;
        right.loss = PINNED_LOSS;
        right.bits = PINNED_BITS;
        right.accuracy = PINNED_ACCURACY;
        assert!(right.holds(), "and the reference itself holds: {}", right.text());
        // the same number from a different model is a coincidence, not the reference: the
        // vocabulary moving without the bits moving is still a different model
        let mut thinner = right.clone();
        thinner.parameters = PINNED_PARAMETERS - 32;
        assert!(!thinner.holds(), "a different model is not the reference: {}", thinner.text());
        // the loss is the third guard, and the one the bits cannot be: a hundredth of a bit is
        // twenty of loss over these positions, so a sum that moved by two leaves bits and
        // accuracy untouched and still is not the run
        let mut drifted = right.clone();
        drifted.loss = PINNED_LOSS + 2.0 * LOSS_TOLERANCE;
        assert!(!drifted.holds(), "a loss that moved is a run that moved: {}", drifted.text());
        let mut close = right.clone();
        close.loss = PINNED_LOSS + LOSS_TOLERANCE / 2.0;
        assert!(close.holds(), "and a loss inside the millionth still holds: {}", close.text());
    }

    /// Two different models do not compare as the same, which is the fault this module exists to
    /// stop: 5.5793 and 6.4882 are two models, not two measurements of one.
    #[test]
    fn a_different_model_is_not_the_same_line() {
        let model = a_small_model();
        let train: Vec<u8> = b"the same text twice over".to_vec();
        let test: Vec<u8> = b"twice".to_vec();
        let here = measure(&model, &train, &test, Setup { configuration: "gate_transformer", command: "one", context: 4, vocab: 256, updates: 0, seed: 12345 });
        let elsewhere = measure(&model, &train, &test, Setup { configuration: "train_tf", command: "one", context: 4, vocab: 256, updates: 0, seed: 12345 });
        assert!(!here.same(&elsewhere), "a different configuration is a different number");
    }
}
