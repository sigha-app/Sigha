//! The binary that talks: it loads, answers, learns from what it just read, and saves.
//!
//! There is no step budget here and no corpus. The exchange is the data: the user's line is the
//! window the step is taken on, the save is inside the loop, and closing the program is the only
//! way it ends. A process that reopens the dump continues the state it had, because the carry and
//! the letters ride in the dump beside the weights.
//!
//! Run: `CKPT_PATH=/tmp/model.ckpt cargo run --release --example talk`

use std::io::{BufRead, Write};

use rutrix::heldout::HeldOut;
use rutrix::letters::Alphabet;
use rutrix::model::{D, Model, Progress, RANK, Shape, T, V, load, moments, pair_moments, save};
use rutrix::step::{Learning, TrainState, step as take_step};

/// How many symbols an answer is: short on purpose, because the model at this size does not hold a
/// sentence and a long answer would be a longer way of saying the same thing.
const ANSWER: usize = 24;

/// How many windows the held-out set holds: a fixed set, taken from a file the run never trains
/// on, at positions that do not move between processes. The loss on them is the number that says
/// whether the model is learning the letters or only the lines it was just shown.
const HELD_WINDOWS: usize = 8;

fn main() {
    let checkpoint = std::env::var("CKPT_PATH").unwrap_or_else(|_| "/tmp/talk.ckpt".to_string());
    let saved = match load(&checkpoint) {
        Some(saved) => saved,
        None => {
            println!("TALK|no checkpoint at {checkpoint}|nothing to load|not measured");
            return;
        }
    };
    let shape = Shape::from_env();
    // a dump that says it was written with other flags is refused, not read into a tail that does
    // not line up: the weights would be the same and the model would not
    if saved.shape != shape.bits() {
        println!(
            "TALK|the dump was written with {} and this process has {}|refused|not measured",
            Shape::describe_bits(saved.shape),
            Shape::describe_bits(shape.bits())
        );
        return;
    }
    let mut model = Model::restore(&saved, shape);
    let alphabet = Alphabet::from_order(saved.alphabet.clone());
    if alphabet.is_empty() {
        println!("TALK|the dump carries no letters, so it cannot turn text into symbols|refusing");
        return;
    }
    // the moments come back with the weights, so the first exchange takes the step a closed
    // process would have taken next
    let (gain_m, gain_v, head_m, head_v, embed_m, embed_v) = moments(&saved);
    let (pair_m, pair_v) = pair_moments(&saved);
    let span = V * RANK;
    let mut train = TrainState {
        gain_m,
        gain_v,
        head_m,
        head_v,
        embed_m,
        embed_v,
        pair_ma: pair_m[0..span].to_vec(),
        pair_mb: pair_m[span..2 * span].to_vec(),
        pair_mu: pair_m[2 * span..3 * span].to_vec(),
        pair_va: pair_v[0..span].to_vec(),
        pair_vb: pair_v[span..2 * span].to_vec(),
        pair_vu: pair_v[2 * span..3 * span].to_vec(),
        moment: saved.moment,
        draw: saved.state,
    };
    let mut global = saved.step;
    // the conversation is the data: every line the user writes is appended, and the step reads a
    // window out of what has been said rather than out of a file
    let mut history: Vec<u8> = Vec::new();
    let rate: f32 = std::env::var("LR").ok().and_then(|value| value.parse().ok()).unwrap_or(1e-2);
    println!(
        "TALK|{} letters|{} parameters|state {:.4}|step {global}|measured",
        alphabet.len(),
        model.embed.len() + model.head.len() + model.lookup.len() + model.pair_a.len(),
        model.carry.iter().map(|v| f64::from(*v) * f64::from(*v)).sum::<f64>().sqrt()
    );
    let held_path = std::env::var("HELDOUT")
        .unwrap_or_else(|_| "/downloads/arabic_test-7c1e1cf0.txt".to_string());
    let held = match HeldOut::load(&held_path, &alphabet, HELD_WINDOWS) {
        Ok(held) => {
            println!("HELD|{}|not measured", held.header());
            let (loss, seen) = held.loss(&model);
            println!("HELD|at step {global}|{loss:.4} bits|{seen} positions|never trained on|measured");
            Some(held)
        }
        Err(why) => {
            println!("HELD|{why}|nothing held out|not measured");
            None
        }
    };
    let stdin = std::io::stdin();
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        if line.trim().is_empty() {
            continue;
        }
        let tokens: Vec<u32> = line.chars().map(|character| character as u32).collect();
        let symbols = alphabet.encode(&tokens);
        // the answer, one symbol at a time from the last window the model read
        history.extend_from_slice(&symbols);
        let answer = answer(&model, &history, &alphabet);
        println!("TALK|{answer}");
        let _ = std::io::stdout().flush();
        // the step is taken on what the user said, not on what the model answered: at this size the
        // answer is mostly noise, and a model trained on its own noise converges on itself
        if history.len() < T + 2 {
            println!("STEP|step {global}|{} symbols so far, a window is {T}|not measured", history.len());
            continue;
        }
        let ctx = Learning {
            seed: saved.state,
            one: false,
            shift: false,
            shifted: None,
            lag: 0,
            soft: None,
            batch: 1,
            pair_adam: true,
            lookup_rate: 1.0,
        };
        global += 1;
        let started = std::time::Instant::now();
        let loss = take_step(&mut model, &mut train, &history, &ctx, rate, global);
        let took = started.elapsed().as_secs_f64() * 1000.0;
        // the carry rides with the weights: the state this exchange ended at is the state the next
        // process starts from
        let runs = model.state_run_carry(&history, &[]);
        if runs.len() >= D {
            model.carry.copy_from_slice(&runs[(history.len() - 1) * D..history.len() * D]);
        }
        let (pair_m, pair_v) = moments_of(&train);
        save(
            &checkpoint,
            &model,
            &alphabet.tokens,
            rutrix::model::Moments {
                gain_m: train.gain_m,
                gain_v: train.gain_v,
                head_m: &train.head_m,
                head_v: &train.head_v,
                embed_m: &train.embed_m,
                embed_v: &train.embed_v,
                pair_m: &pair_m,
                pair_v: &pair_v,
            },
            Progress { moment: train.moment, state: train.draw, round: 1, step: global },
        ).expect("the checkpoint is written");
        let symbols_seen = history.len();
        let held_line = match &held {
            Some(held) => {
                let (held_now, held_seen) = held.loss(&model);
                format!("|held-out {held_now:.4} bits over {held_seen} positions")
            }
            None => String::new(),
        };
        println!("STEP|step {global}|loss {loss:.4} bits{held_line}|{took:.1} ms a step|{symbols_seen} symbols|saved|measured");
    }
}

/// The answer: greedy from the model, one symbol at a time, each appended to the window.
fn answer(model: &Model, prompt: &[u8], alphabet: &Alphabet) -> String {
    let mut window: Vec<u8> = prompt.to_vec();
    let mut text = String::new();
    for _ in 0..ANSWER {
        if window.len() < T {
            window.resize(T, 0);
        }
        let start = window.len() - T;
        let slice = &window[start..];
        let (h, _, _, _, _) = model.forward(slice, false);
        let probs = model.logits(&h, slice);
        let row = &probs[(T - 1) * V..T * V];
        let mut best = 0usize;
        let mut value = f32::NEG_INFINITY;
        for (symbol, probability) in row.iter().enumerate() {
            if *probability > value {
                value = *probability;
                best = symbol;
            }
        }
        window.push(best as u8);
        if let Some(code) = alphabet.tokens.get(best)
            && let Some(character) = char::from_u32(*code)
        {
            text.push(character);
        }
    }
    text
}

/// The moments as `save` wants them: the head's two, the embedding's two, then the pair's six spans.
///
/// The pair is three tables and each table has its own two moments, so the span a dump carries is
/// `a, b, u` in that order and all three have to be written. Handing `save` the first table's span
/// alone writes a shorter tail than [`pair_moments`] reads, and the next process starts the other
/// two tables' Adam from whatever followed in the file.
fn moments_of(train: &TrainState) -> (Vec<f32>, Vec<f32>) {
    let mut pair_m = Vec::with_capacity(3 * V * RANK);
    pair_m.extend_from_slice(&train.pair_ma);
    pair_m.extend_from_slice(&train.pair_mb);
    pair_m.extend_from_slice(&train.pair_mu);
    let mut pair_v = Vec::with_capacity(3 * V * RANK);
    pair_v.extend_from_slice(&train.pair_va);
    pair_v.extend_from_slice(&train.pair_vb);
    pair_v.extend_from_slice(&train.pair_vu);
    (pair_m, pair_v)
}
