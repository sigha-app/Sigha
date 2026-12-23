//! One command: a text in, the model's next token out.
//!
//! `predict "<text>"` runs the whole chain the crate has been missing: the text through
//! [`rutrix::tokenizer256`] to ids, the ids through [`rutrix::model`]'s forward pass to a
//! row of logits, and the argmax of that row back through the tokenizer to a byte. Until
//! now every entry point fed the model numbers typed by hand.
//!
//! # The two sizes, and the one function that names the second
//!
//! The tokenizer has two hundred and fifty-six ids; the model's head has sixty-four
//! logits, so it has a row for sixty-four tokens and no row for the rest. This binary
//! does not paper over that: a token outside the head is refused with the token named,
//! and it is never truncated, folded or wrapped into range. A wrapped token is a token
//! the model answers about with a row that belongs to a different byte, and the answer
//! would look like an answer.
//!
//! [`head_size`] is the one place the number sixty-four lives. When the head moves to the
//! tokenizer's two hundred and fifty-six, that function changes and nothing else does.
//!
//! # What that means today
//!
//! With ids being byte values, the sixty-four the head does have are the bytes `0x00` to
//! `0x3f`: the digits, the space, the control codes, and the punctuation up to `<`. No
//! letter of any alphabet is in that range - `a` is `0x61` - so today every word of
//! English and every letter of Arabic is refused, and the texts that run are runs of
//! digits and spaces. That is the honest shape of a sixty-four token head over a
//! two-hundred-and-fifty-six byte table, and it is the argument for moving the head.

use rutrix::model::{Model, Trace, CTX};
use rutrix::sample;
use rutrix::tokenizer256;

/// The size of the model's head: how many logits a forward pass produces, and the largest
/// token it has a row for.
///
/// The tokenizer's table is `0..=255` and the head is now that whole table: every byte has
/// a row, so a text is never refused for being outside the head.
pub fn head_size() -> usize {
    256
}

/// A prediction: what went in, what came out, and the number the model chose on.
pub struct Prediction {
    /// The ids the text became.
    pub tokens: Vec<u8>,
    /// The first logit, which is the number the crate's reference run pins.
    pub logit0: i64,
    /// The id the head scored highest.
    pub argmax: usize,
    /// The value it scored.
    pub best: i64,
    /// The argmax id read back as a text, when it is one.
    pub decoded: Option<String>,
}

/// The ids of a text, or the reason they cannot be run.
///
/// The three refusals are all things the model cannot answer rather than things that went
/// wrong: no token at all, a token with no row in the head, and a run longer than the
/// context. Each one says which, and none of them is worked around.
pub fn tokens(text: &str) -> Result<Vec<u8>, String> {
    let ids = tokenizer256::encode(text);
    if ids.is_empty() {
        return Err("the text is empty: there is no token to run".to_string());
    }
    if let Some(&bad) = ids.iter().find(|&&id| usize::from(id) >= head_size()) {
        return Err(format!(
            "token 0x{bad:02x} is outside the model's {} token head",
            head_size()
        ));
    }
    if ids.len() > CTX {
        return Err(format!(
            "{} tokens is past the model's context of {CTX}",
            ids.len()
        ));
    }
    Ok(ids)
}

/// The model this binary runs: the crate's seeded one, at the head's size.
fn model() -> Model {
    Model::seeded(7, head_size(), 1)
}

/// The whole chain, or `None` when [`tokens`] refuses the text.
pub fn predict(text: &str) -> Option<Prediction> {
    let ids = match tokens(text) {
        Ok(ids) => ids,
        Err(reason) => {
            eprintln!("refused: {reason}");
            return None;
        }
    };
    let mut trace = Trace::default();
    let run: Vec<u32> = ids.iter().map(|&id| u32::from(id)).collect();
    // A run the model cannot finish has no next token, and this is the place that
    // says so instead of answering with a zero.
    let logits = match model().forward(&run, &mut trace) {
        Some(logits) => logits,
        None => {
            eprintln!("refused: the pass left the type");
            return None;
        }
    };
    // One reader, the one `sample` draws from, and not a second copy of the tie rule here.
    let argmax = sample::argmax(&logits).expect("a forward pass returns a row of logits");
    let best = logits[argmax];
    let next = u8::try_from(argmax).unwrap_or(u8::MAX);
    Some(Prediction {
        tokens: ids,
        logit0: logits.first().copied().unwrap_or(0),
        argmax,
        best,
        decoded: tokenizer256::decode(&[next]),
    })
}

fn main() {
    let text = match std::env::args().nth(1) {
        Some(text) => text,
        None => {
            eprintln!("usage: predict \"<text>\"");
            std::process::exit(2);
        }
    };
    let Some(prediction) = predict(&text) else {
        std::process::exit(1);
    };
    println!("tokens      {:?}", prediction.tokens);
    println!("count       {}", prediction.tokens.len());
    println!("logit[0]    {}", prediction.logit0);
    println!("argmax      {} at {}", prediction.argmax, prediction.best);
    match &prediction.decoded {
        Some(next) => println!("next        {} {next:?}", prediction.argmax),
        None => println!("next        {} (no byte for it)", prediction.argmax),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_head_is_the_whole_tokenizer() {
        assert_eq!(head_size(), 256, "one row per byte of the tokenizer's table");
    }

    #[test]
    fn a_text_inside_the_head_runs_and_predicts() {
        // The bytes of `123` are 0x31, 0x32, 0x33: inside the head, as they always were.
        // The argmax moved with the head: more rows means more scores to beat.
        let prediction = predict("123");
        assert!(prediction.is_some(), "digits are inside the head");
        if let Some(prediction) = prediction {
            assert_eq!(prediction.tokens, vec![0x31, 0x32, 0x33], "the ids are the bytes");
            assert_eq!(prediction.tokens.len(), 3);
            assert_eq!(prediction.logit0, 208733, "the first logit of this run");
            assert_eq!(prediction.argmax, 68, "the id it scored highest");
            assert_eq!(prediction.best, 359060, "and the value it scored");
            assert_eq!(prediction.decoded.as_deref(), Some("D"), "id 68 read back");
        }
    }

    #[test]
    fn a_letter_is_inside_the_head_now() {
        // `a` is 0x61. The head has a row for every byte of the table now, so the text
        // runs instead of being refused for a row that does not exist.
        let ids = tokens("abc").expect("abc is inside a 256 token head");
        assert_eq!(ids, vec![0x61, 0x62, 0x63], "the ids are the bytes");
        let prediction = predict("abc").expect("a text inside the head predicts");
        assert_eq!(prediction.tokens.len(), 3);
        assert!(prediction.decoded.is_some(), "the next byte reads back");
    }

    #[test]
    fn arabic_is_inside_the_head_too() {
        // Arabic is UTF-8 bytes past 0x80, and every one of them is a row now.
        let ids = tokens("مرحبا").expect("Arabic is inside a 256 token head");
        assert_eq!(ids.len(), "مرحبا".len(), "one id per byte");
        assert!(ids.iter().all(|&id| id >= 0x80), "every byte is past the old head");
        assert!(predict("مرحبا").is_some(), "an Arabic text predicts");
    }

    #[test]
    fn an_empty_text_is_refused_and_does_not_break() {
        let reason = match tokens("") {
            Ok(ids) => panic!("an empty text has no token, got {ids:?}"),
            Err(reason) => reason,
        };
        assert_eq!(reason, "the text is empty: there is no token to run");
        assert!(predict("").is_none());
    }

    #[test]
    fn a_run_past_the_context_is_refused() {
        let long = "1".repeat(CTX + 1);
        let reason = match tokens(&long) {
            Ok(ids) => panic!("{} tokens is past the context, got {ids:?}", CTX + 1),
            Err(reason) => reason,
        };
        assert!(reason.contains("past the model's context"), "{reason}");
        assert!(predict(&long).is_none());
    }

    #[test]
    fn a_run_at_the_context_still_runs() {
        let full = "1".repeat(CTX);
        assert!(tokens(&full).is_ok(), "the context itself is allowed");
        assert!(predict(&full).is_some(), "and it predicts");
    }

    #[test]
    fn the_same_text_predicts_the_same_token_twice() {
        let once = predict("123");
        let twice = predict("123");
        assert!(once.is_some() && twice.is_some());
        if let (Some(a), Some(b)) = (once, twice) {
            assert_eq!(a.tokens, b.tokens);
            assert_eq!(a.argmax, b.argmax);
            assert_eq!(a.best, b.best);
        }
    }

    #[test]
    fn a_different_text_predicts_from_a_different_row() {
        let one = predict("1");
        let two = predict("123");
        assert!(one.is_some() && two.is_some());
        if let (Some(a), Some(b)) = (one, two) {
            assert_ne!(a.tokens, b.tokens, "different texts, different ids");
        }
    }
}
