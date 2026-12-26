//! Dumps the readout logits of a trained checkpoint as raw bits, so a change to the readout can be
//! proved to move no number: run it before and after and compare the two files byte for byte.
//! Not part of the crate; it exists for one comparison.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;
use rutrix::model::{D, Model, Shape, T, load};

fn main() {
    let raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
    let letters: Vec<u32> = raw.chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&letters);
    let corpus = alphabet.encode(&letters);
    let shape = Shape { pair: true, shift: false, state: true, ..Shape::default() };
    let saved = load("/tmp/ckpt700.ckpt").expect("checkpoint");
    let model = Model::restore(&saved, shape);
    let mut out = String::new();
    let mut rows = 0usize;
    for window in 0..32usize {
        let at = window * (corpus.len() - T - 2) / 32;
        let slice = &corpus[at..at + T];
        let (h, _, _, _, _) = model.forward(slice, false);
        for position in 0..T {
            let row = model.logits_position(&h[position * D..(position + 1) * D], &slice[..position + 1]);
            for value in &row {
                out.push_str(&format!("{:08x}", value.to_bits()));
            }
            out.push('\n');
            rows += 1;
        }
    }
    std::fs::write("/tmp/readout-bits.txt", out).unwrap();
    println!("ROWS|{rows}");
}
