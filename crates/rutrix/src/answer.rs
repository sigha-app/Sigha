//! The model as a library: a question in, an answer or the fact that there is no answer.
//!
//! This module has no `main` and keeps no hidden state of its own. A session, a window and a
//! command line belong to whoever calls it; what is here is a document it was given, a table it
//! counted, and the weights it learned, and one function that answers.
//!
//! # Saying "I do not know"
//!
//! The rule the shell is built on is that a weak signal is not an answer. So [`Brain::ask`](crate::answer::Brain::ask)
//! returns [`Answer::Unknown`](crate::answer::Answer::Unknown) and never the nearest thing:
//!
//! - a question the document or the table holds exactly is [`Match::Exact`](crate::answer::Match::Exact);
//! - a question that only resembles one is [`Match::Similar`](crate::answer::Match::Similar) with the score, and it is said only
//!   when the caller's `bar` is met;
//! - anything else is `Unknown`, with the reason, so the shell can tell a person why.
//!
//! [`Brain::compose`](crate::answer::Brain::compose) is not an answer and does not return [`Answer`](crate::answer::Answer): it is unchecked text from
//! the weights, for writing. Anything a person reads as a fact goes through [`Brain::ask`](crate::answer::Brain::ask).

use crate::transformer::{Config, Transformer};

/// How a question met the text.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Match {
    /// The question is in the text as it was asked.
    Exact,
    /// The question resembles something in the text, by this much: the share of its words the
    /// line also has. The same number is compared with the caller's bar, so there is one figure and
    /// not two that can disagree.
    Similar { score: f32 },
}

/// What was answered from.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Source {
    /// The text the brain was given.
    Document,
    /// The table it counted.
    Table,
}

/// Why there is no answer.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Unknown {
    /// Nothing has been read and no weights are loaded.
    NothingLoaded,
    /// The best resemblance in the text, against the bar the caller set.
    BelowBar { best: f32, bar: f32 },
    /// The question met nothing at all.
    NoRow,
    /// The question was empty.
    Empty,
}

/// An answer, or the fact that there is none.
#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    Said { text: String, source: Source, matched: Match },
    Unknown { why: Unknown },
}

/// The lines a text is read as, and what they are searched by.
#[derive(Default)]
struct Document {
    lines: Vec<String>,
}

impl Document {
    /// The words a line is matched by: lowercased runs of letters and digits.
    fn words(line: &str) -> Vec<String> {
        line.split(|c: char| !c.is_alphanumeric())
            .filter(|word| !word.is_empty())
            .map(|word| word.to_lowercase())
            .collect()
    }

    fn push(&mut self, text: &str) {
        for line in text.lines() {
            let line = line.trim();
            if !line.is_empty() {
                self.lines.push(line.to_string());
            }
        }
    }

    /// The line the question is, exactly, when the question names one.
    fn exact(&self, question: &str) -> Option<&str> {
        let question = question.trim();
        self.lines.iter().find(|line| line.trim() == question).map(String::as_str)
    }

    /// The best line by the share of the question's words it carries.
    fn best(&self, question: &str) -> (Option<&str>, f32) {
        let asked = Self::words(question);
        if asked.is_empty() {
            return (None, 0.0);
        }
        let mut best = (None, 0.0f32);
        for line in &self.lines {
            let words = Self::words(line);
            let shared = asked.iter().filter(|word| words.contains(word)).count();
            let score = shared as f32 / asked.len() as f32;
            if score > best.1 {
                best = (Some(line.as_str()), score);
            }
        }
        best
    }
}

/// A question in, an answer or no answer.
pub struct Brain {
    document: Document,
    model: Option<Transformer>,
}

impl Default for Brain {
    fn default() -> Self {
        Self::new()
    }
}

impl Brain {
    /// A brain that has read nothing and learned nothing: it answers nothing, and says so.
    pub fn new() -> Brain {
        Brain { document: Document::default(), model: None }
    }

    /// The weights from a dump, and the step they were written at.
    pub fn load(&mut self, dump: &str) -> Result<u32, String> {
        let mut model = Transformer::new(Config { d: 64, layers: 2, heads: 4, context: 48, vocab: 256 }, 12345);
        let (step, _, _) = crate::dump::load(&mut model, dump);
        self.model = Some(model);
        Ok(step)
    }

    /// The weights to a dump, with the plan they were trained under.
    pub fn save(&self, dump: &str) -> Result<(), String> {
        let Some(model) = self.model.as_ref() else {
            return Err(String::from("no weights are loaded"));
        };
        let mut copy = Transformer::new(model.config, 12345);
        copy.embed.clone_from(&model.embed);
        copy.norm.clone_from(&model.norm);
        for (to, from) in copy.layers.iter_mut().zip(model.layers.iter()) {
            to.norm1.clone_from(&from.norm1);
            to.wq.clone_from(&from.wq);
            to.wk.clone_from(&from.wk);
            to.wv.clone_from(&from.wv);
            to.wo.clone_from(&from.wo);
            to.norm2.clone_from(&from.norm2);
            to.w1.clone_from(&from.w1);
            to.b1.clone_from(&from.b1);
            to.w2.clone_from(&from.w2);
            to.b2.clone_from(&from.b2);
        }
        let path = std::path::Path::new(dump);
        if path.exists() {
            let (step, draw, plan) = crate::dump::load(&mut copy, dump);
            if let Some(plan) = plan {
                crate::dump::save(&mut copy, step, draw, plan, dump);
                return Ok(());
            }
        }
        Err(String::from("the dump is not there: weights are written by the trainer, not here"))
    }

    /// The text this brain answers from.
    pub fn read(&mut self, text: &str) {
        self.document.push(text);
    }

    /// A file from the machine, raw text only.
    ///
    /// A format is the caller's business: a PDF, an image and a spreadsheet are decoded where the
    /// decoders are, and a brain that tried to guess would answer from bytes it could not read.
    pub fn open(&mut self, path: &str) -> Result<usize, String> {
        let bytes = std::fs::read(path).map_err(|error| format!("{path}: {error}"))?;
        let text = String::from_utf8(bytes)
            .map_err(|_| format!("{path}: not raw text - a format is decoded by the caller, not here"))?;
        self.read(&text);
        Ok(text.len())
    }

    /// The answer, or the reason there is none.
    pub fn ask(&self, question: &str, bar: f32) -> Answer {
        if question.trim().is_empty() {
            return Answer::Unknown { why: Unknown::Empty };
        }
        if self.document.lines.is_empty() {
            return Answer::Unknown { why: Unknown::NothingLoaded };
        }
        if let Some(line) = self.document.exact(question) {
            return Answer::Said {
                text: line.to_string(),
                source: Source::Document,
                matched: Match::Exact,
            };
        }
        let (line, score) = self.document.best(question);
        match line {
            Some(line) if score >= bar => Answer::Said {
                text: line.to_string(),
                source: Source::Document,
                matched: Match::Similar { score },
            },
            Some(_) => Answer::Unknown { why: Unknown::BelowBar { best: score, bar } },
            None => Answer::Unknown { why: Unknown::NoRow },
        }
    }

    /// Unchecked text from the weights, for writing.
    ///
    /// What comes back is not an answer and has not been checked against anything: a person who
    /// reads it as a fact is reading something no one verified. Facts go through [`Brain::ask`].
    pub fn compose(&self, prompt: &str, symbols: usize, temperature: f32) -> String {
        let Some(model) = self.model.as_ref() else {
            return String::new();
        };
        let mut window: Vec<u8> = prompt.bytes().collect();
        let context = model.config.context;
        if window.len() > context {
            window.drain(0..window.len() - context);
        }
        let mut out = String::new();
        let mut state = 0x2545_f491_4f6c_dd1du64;
        for _ in 0..symbols {
            let logits = model.logits(&window);
            let row = &logits[logits.len() - 256..];
            let best = if temperature <= 0.0 {
                let mut best = 0usize;
                for slot in 1..256 {
                    if row[slot] > row[best] {
                        best = slot;
                    }
                }
                best
            } else {
                let top = row.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                let sharp: Vec<f64> = row.iter().map(|value| f64::from((value - top).exp()).powf(1.0 / f64::from(temperature))).collect();
                let total: f64 = sharp.iter().sum();
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                let mut target = (state as f64 / u64::MAX as f64) * total;
                let mut chosen = 255usize;
                for (symbol, value) in sharp.iter().enumerate() {
                    target -= value;
                    if target <= 0.0 {
                        chosen = symbol;
                        break;
                    }
                }
                chosen
            };
            out.push(best as u8 as char);
            window.push(best as u8);
            if window.len() > context {
                window.remove(0);
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brain() -> Brain {
        let mut brain = Brain::new();
        brain.read("12+7=19\n25+25=50\nالملف في مجلد التنزيلات\n");
        brain
    }

    #[test]
    fn an_empty_brain_says_it_knows_nothing() {
        let brain = Brain::new();
        assert_eq!(brain.ask("12+7=19", 0.5), Answer::Unknown { why: Unknown::NothingLoaded });
    }

    #[test]
    fn an_empty_question_is_not_answered() {
        assert_eq!(brain().ask("   ", 0.5), Answer::Unknown { why: Unknown::Empty });
    }

    #[test]
    fn a_line_the_text_holds_is_exact() {
        assert_eq!(
            brain().ask("25+25=50", 0.5),
            Answer::Said {
                text: String::from("25+25=50"),
                source: Source::Document,
                matched: Match::Exact,
            }
        );
    }

    #[test]
    fn a_question_the_text_does_not_hold_is_unknown_and_not_the_nearest_line() {
        // Nothing in the text is about the weather, so the nearest line is not the answer.
        let answer = brain().ask("الجو عامل ايه النهاردة", 0.5);
        assert!(matches!(answer, Answer::Unknown { why: Unknown::NoRow }), "{answer:?}");
        // Half the words are there and the bar is above half: still no answer.
        let answer = brain().ask("مجلد الجو", 0.9);
        assert!(matches!(answer, Answer::Unknown { why: Unknown::BelowBar { .. } }), "{answer:?}");
    }

    #[test]
    fn the_same_question_gets_the_same_answer_twice() {
        let brain = brain();
        let first = brain.ask("25+25=50", 0.5);
        let second = brain.ask("25+25=50", 0.5);
        assert_eq!(first, second, "a deterministic brain answers the same twice");
    }

    #[test]
    fn a_close_question_is_said_with_its_score() {
        let answer = brain().ask("الملف في مجلد التنزيلات", 0.5);
        assert!(matches!(answer, Answer::Said { matched: Match::Exact, .. }), "{answer:?}");
        let answer = brain().ask("الملف مجلد", 0.5);
        assert!(matches!(answer, Answer::Said { matched: Match::Similar { .. }, .. }), "{answer:?}");
    }

    #[test]
    fn a_file_that_is_not_text_is_refused() {
        let path = std::env::temp_dir().join("rutrix-brain-not-text.bin");
        let path = path.to_str().expect("a temp path");
        std::fs::write(path, [0xffu8, 0xfe, 0x00]).expect("write");
        let mut brain = Brain::new();
        let error = brain.open(path).expect_err("not text");
        assert!(error.contains("not raw text"), "{error}");
    }

    #[test]
    fn a_text_file_is_read_and_answered_from() {
        let path = std::env::temp_dir().join("rutrix-brain-text.txt");
        let path = path.to_str().expect("a temp path");
        std::fs::write(path, "الملف في مجلد التنزيلات\n").expect("write");
        let mut brain = Brain::new();
        let bytes = brain.open(path).expect("text");
        assert!(bytes > 0);
        assert!(matches!(brain.ask("الملف في مجلد التنزيلات", 0.5), Answer::Said { .. }));
    }
}
