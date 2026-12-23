//! One interface the engine asks a model, and one place that knows which model it has.
//!
//! A model in this crate is either a transformer loaded from a GGUF ([`crate::model::Model`])
//! or the counting table ([`crate::counting::Counting`]). The engine does not branch on that
//! per token: [`Loaded`] is built once, at load, and from then on everything asks
//! [`TokenModel`]. A second `match` on the model kind anywhere else is a sign the shape is
//! wrong, not a convenience.

use crate::counting::{CountModel, Counting};
use crate::exact::Frac;
use crate::model::Model;

/// The smallest surface the engine needs from a model.
///
/// `forward_token` runs one token at `pos` and leaves the scores inside the model;
/// `scores_into` copies them out. They are split because the borrow of the scores cannot
/// outlive the call that produced them.
pub trait TokenModel {
    /// How many scores `scores_into` writes: the vocabulary for a transformer, the alphabet
    /// for the counting table.
    fn vocab_size(&self) -> usize;

    /// Run one token at position `pos`.
    fn forward_token(&mut self, token: u32, pos: usize);

    /// Copy the scores from the last `forward_token` into `out`.
    fn scores_into(&self, out: &mut Vec<f32>) -> Result<(), String>;
}

impl TokenModel for Model {
    fn vocab_size(&self) -> usize {
        self.cfg.vocab
    }

    fn forward_token(&mut self, token: u32, pos: usize) {
        let _ = self.forward(token, pos);
    }

    fn scores_into(&self, out: &mut Vec<f32>) -> Result<(), String> {
        out.clear();
        out.extend_from_slice(self.logits());
        Ok(())
    }
}

/// The counting table through the same interface. The model computes exact fractions; the
/// scores it hands the engine are their logarithms, which is what a decoder wants and what
/// keeps the two models comparable.
///
/// The logarithms are the boundary and nothing more: the exact values stay in
/// [`CountModel::forward`], every decision (argmax in `generate_ids`) is made on the
/// fractions by cross-multiplication, and nothing in the table is computed through the float.
/// Converting at the edge means a caller that wants scores gets them without the engine
/// having to know what a fraction is.
impl TokenModel for Counting {
    fn vocab_size(&self) -> usize {
        self.alphabet()
    }

    fn forward_token(&mut self, token: u32, pos: usize) {
        // The table has no position and no memory beyond the last token: the state is the
        // token itself, taken modulo the states so a token id past the alphabet still names
        // a row.
        let _ = pos;
        let state = token as usize % self.states();
        self.set_state(state).expect("modulo keeps the state inside the table");
    }

    fn scores_into(&self, out: &mut Vec<f32>) -> Result<(), String> {
        out.clear();
        let state = self.last_state();
        let row: Vec<Frac> = self.forward(state)?;
        for f in row {
            out.push((f.to_f32()).ln());
        }
        Ok(())
    }
}

/// A model that has been loaded, and the only place the kind is matched.
pub enum Loaded {
    Llama(Box<Model>),
    Counting(Counting),
}

impl Loaded {
    /// Load a transformer from a GGUF path.
    pub fn llama(path: &str, threads: usize, max_ctx: usize) -> Result<Loaded, String> {
        Ok(Loaded::Llama(Box::new(Model::load(path, threads, max_ctx)?)))
    }

    /// Load the counting table from its text.
    pub fn counting(text: &str) -> Result<Loaded, String> {
        Ok(Loaded::Counting(Counting::from_text(text)?))
    }

    /// Generate from a text prompt. The transformer path is the call it always was; the
    /// counting table has no tokenizer, so it refuses here and takes ids below rather than
    /// pretending a string is a token.
    pub fn generate(
        &mut self,
        prompt: &str,
        max_new: usize,
        stop: &[u32],
    ) -> Result<crate::model::GenResult, String> {
        match self {
            Loaded::Llama(m) => Ok(m.generate(prompt, max_new, stop)),
            Loaded::Counting(_) => Err(
                "counting: this model has no tokenizer; give it token ids (generate_ids)".to_string(),
            ),
        }
    }

    /// Generate from token ids, with no cache: the counting table keeps no state between
    /// steps, so nothing here allocates one to look like the transformer's path.
    pub fn generate_ids(&mut self, prompt: &[u32], max_new: usize) -> Result<Vec<u32>, String> {
        match self {
            Loaded::Llama(_) => Err(
                "llama: this model takes a text prompt (generate); its ids need the tokenizer"
                    .to_string(),
            ),
            Loaded::Counting(c) => c.generate_ids(prompt, max_new),
        }
    }

    /// The kind, for a report. Reading this is not branching: nothing in the run path uses it.
    pub fn kind(&self) -> &'static str {
        match self {
            Loaded::Llama(_) => "llama",
            Loaded::Counting(_) => "counting",
        }
    }
}

impl TokenModel for Loaded {
    fn vocab_size(&self) -> usize {
        match self {
            Loaded::Llama(m) => m.vocab_size(),
            Loaded::Counting(c) => c.vocab_size(),
        }
    }

    fn forward_token(&mut self, token: u32, pos: usize) {
        match self {
            Loaded::Llama(m) => m.forward_token(token, pos),
            Loaded::Counting(c) => c.forward_token(token, pos),
        }
    }

    fn scores_into(&self, out: &mut Vec<f32>) -> Result<(), String> {
        match self {
            Loaded::Llama(m) => m.scores_into(out),
            Loaded::Counting(c) => c.scores_into(out),
        }
    }
}
