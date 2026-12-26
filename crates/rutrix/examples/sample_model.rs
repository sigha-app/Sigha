//! What a checkpoint writes, in the alphabet it was trained on.
//!
//! The model does not read bytes: it reads the symbols of an alphabet built from the training
//! text. A prompt handed over as bytes, and output read back as bytes, is two languages in one
//! call and the sample is an artefact of the mismatch. This builds the same alphabet the trainer
//! builds, encodes the prompt into it and decodes the answer out of it.
//!
//! Run: `TRAIN=... CKPT_PATH=... PROMPT=... cargo run --release --example sample_model`

use rutrix::letters::Alphabet;
use rutrix::model::{generate, load, Model, Shape};

fn letters(text: &[u8]) -> Vec<u32> {
    String::from_utf8_lossy(text).chars().map(|c| c as u32).collect()
}

fn main() {
    let checkpoint = match std::env::var("CKPT_PATH") {
        Ok(path) => path,
        Err(_) => {
            println!("SAMPLE|CKPT_PATH is not set|not measured");
            return;
        }
    };
    let train = match std::env::var("TRAIN") {
        Ok(path) => std::fs::read(&path).expect("the training file"),
        Err(_) => {
            println!("SAMPLE|TRAIN is not set, so the alphabet is unknown|not measured");
            return;
        }
    };
    let alphabet = Alphabet::from(&letters(&train));
    if alphabet.is_empty() {
        println!("SAMPLE|the alphabet is empty|not measured");
        return;
    }
    let saved = match load(&checkpoint) {
        Some(saved) => saved,
        None => {
            println!("SAMPLE|no checkpoint at {checkpoint}|not measured");
            return;
        }
    };
    let model = Model::restore(&saved, Shape::from_env());
    let prompt = std::env::var("PROMPT").unwrap_or_else(|_| "ال".to_string());
    let length: usize = std::env::var("LENGTH").ok().and_then(|v| v.parse().ok()).unwrap_or(120);
    let temperature: f32 = std::env::var("TEMPERATURE").ok().and_then(|v| v.parse().ok()).unwrap_or(0.8);
    let seed: u64 = std::env::var("SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(7);
    let encoded = alphabet.encode(&prompt.chars().map(|c| c as u32).collect::<Vec<u32>>());
    let out = generate(&model, &encoded, length, temperature, seed);
    let text: String = out
        .iter()
        .map(|symbol| {
            char::from_u32(alphabet.tokens.get(usize::from(*symbol)).copied().unwrap_or(0))
                .unwrap_or('?')
        })
        .collect();
    println!(
        "SAMPLE|{checkpoint}|alphabet {} symbols|prompt {prompt}|temperature {temperature}|seed {seed}|measured",
        alphabet.len()
    );
    println!("{text}");
}
