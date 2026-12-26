//! The explicit path: a corpus in, a number of steps, a dump out.
//!
//! This is the other entry point on the same [`rutrix::step::step`] the binary that talks takes.
//! The difference is only where the window comes from - a corpus file here, the conversation there -
//! so a loss printed by one is a loss the other can be compared with, and both print the held-out
//! loss beside it, because a loss on the window the step was just taken on is not a measurement of
//! anything but that window.
//!
//! Run: `TRAIN=/path/corpus.txt STEPS=200 CKPT_PATH=/tmp/model.ckpt cargo run --release --example train`

use rutrix::heldout::HeldOut;
use rutrix::letters::Alphabet;
use rutrix::model::{D, Model, Progress, RANK, Shape, V, load, moments, pair_moments, save};
use rutrix::step::{Learning, TrainState, step as take_step};

/// How many windows the held-out set holds. Fixed, and taken from a file no step reads.
const HELD_WINDOWS: usize = 8;

fn main() {
    let corpus_path = std::env::var("TRAIN")
        .unwrap_or_else(|_| "/downloads/arabic_train-98ded7d1.txt".to_string());
    let steps: usize = std::env::var("STEPS").ok().and_then(|value| value.parse().ok()).unwrap_or(200);
    let blocks: usize = std::env::var("BLOCKS").ok().and_then(|value| value.parse().ok()).unwrap_or(3);
    let batch: usize = std::env::var("BATCH").ok().and_then(|value| value.parse().ok()).unwrap_or(1);
    let rate: f32 = std::env::var("LR").ok().and_then(|value| value.parse().ok()).unwrap_or(1e-2);
    let seed: u64 = std::env::var("SEED").ok().and_then(|value| value.parse().ok()).unwrap_or(99);
    let checkpoint = std::env::var("CKPT_PATH").unwrap_or_else(|_| "/tmp/train.ckpt".to_string());
    let held_path = std::env::var("HELDOUT")
        .unwrap_or_else(|_| "/downloads/arabic_test-7c1e1cf0.txt".to_string());
    let text = match std::fs::read_to_string(&corpus_path) {
        Ok(text) => text,
        Err(_) => {
            println!("TRAIN|no corpus at {corpus_path}|nothing to learn|not measured");
            return;
        }
    };
    let tokens: Vec<u32> = text.chars().map(|character| character as u32).collect();
    let alphabet = Alphabet::from(&tokens);
    let corpus = alphabet.encode(&tokens);
    let shape = Shape::from_env();
    // a resumed run continues the dump it was given, with the same step count and the same moments,
    // so a run cut into two processes is the run that was never interrupted
    let resumed = load(&checkpoint);
    // a dump written with other flags is refused here, not read into a tail that does not line up
    if let Some(saved) = &resumed
        && saved.shape != shape.bits()
    {
        println!(
            "TRAIN|the dump was written with {} and this run has {}|refused|not measured",
            Shape::describe_bits(saved.shape),
            Shape::describe_bits(shape.bits())
        );
        return;
    }
    let mut model = match &resumed {
        Some(saved) => Model::restore(saved, shape),
        None => Model::new(seed, shape),
    };
    while model.blocks.len() < blocks {
        model.add_block(1000 + model.blocks.len() as u64 + 1);
    }
    let (gain_m, gain_v, head_m, head_v, embed_m, embed_v, pair_ma, pair_mb, pair_mu, pair_va, pair_vb, pair_vu, moment, draw, mut global) =
        match &resumed {
            Some(saved) => {
                let (gain_m, gain_v, head_m, head_v, embed_m, embed_v) = moments(saved);
                let (pair_m, pair_v) = pair_moments(saved);
                let span = V * RANK;
                (
                    gain_m,
                    gain_v,
                    head_m,
                    head_v,
                    embed_m,
                    embed_v,
                    pair_m[0..span].to_vec(),
                    pair_m[span..2 * span].to_vec(),
                    pair_m[2 * span..3 * span].to_vec(),
                    pair_v[0..span].to_vec(),
                    pair_v[span..2 * span].to_vec(),
                    pair_v[2 * span..3 * span].to_vec(),
                    saved.moment,
                    saved.state,
                    saved.step,
                )
            }
            None => (
                0f32,
                0f32,
                vec![0f32; D * V],
                vec![0f32; D * V],
                vec![0f32; V * D],
                vec![0f32; V * D],
                vec![0f32; V * RANK],
                vec![0f32; V * RANK],
                vec![0f32; V * RANK],
                vec![0f32; V * RANK],
                vec![0f32; V * RANK],
                vec![0f32; V * RANK],
                0usize,
                99u64,
                0usize,
            ),
        };
    let mut train = TrainState {
        gain_m,
        gain_v,
        head_m,
        head_v,
        embed_m,
        embed_v,
        pair_ma,
        pair_mb,
        pair_mu,
        pair_va,
        pair_vb,
        pair_vu,
        moment,
        draw,
    };
    println!(
        "TRAIN|{corpus_path}|{} symbols|{} letters|{} parameters|{blocks} blocks|{batch} windows a step|step {global}{}|measured",
        corpus.len(),
        alphabet.len(),
        model.embed.len() + model.head.len() + model.lookup.len() + model.pair_a.len(),
        if resumed.is_some() { "|resumed from the dump" } else { "|from scratch" }
    );
    let held = match HeldOut::load(&held_path, &alphabet, HELD_WINDOWS) {
        Ok(held) => {
            println!("HELD|{}|not measured", held.header());
            Some(held)
        }
        Err(why) => {
            println!("HELD|{why}|nothing held out|not measured");
            None
        }
    };
    if let Some(held) = &held {
        let (loss, seen) = held.loss(&model);
        println!("HELD|at step {global}|{loss:.4} bits|{seen} positions|never trained on|measured");
    }
    let mut step_ms = 0f64;
    let mut held_ms = 0f64;
    for _ in 0..steps {
        global += 1;
        let ctx = Learning {
            seed,
            one: false,
            shift: false,
            shifted: None,
            lag: 0,
            soft: None,
            batch,
            pair_adam: true,
            lookup_rate: 1.0,
        };
        let step_started = std::time::Instant::now();
        let loss = take_step(&mut model, &mut train, &corpus, &ctx, rate, global);
        let took = step_started.elapsed().as_secs_f64() * 1000.0;
        step_ms += took;
        let held_started = std::time::Instant::now();
        let held_line = match &held {
            Some(held) => {
                let (held_now, held_seen) = held.loss(&model);
                format!("|held-out {held_now:.4} bits over {held_seen} positions")
            }
            None => String::new(),
        };
        held_ms += held_started.elapsed().as_secs_f64() * 1000.0;
        println!("TRAIN|step {global}|loss {loss:.4} bits{held_line}|{took:.1} ms a step|measured");
    }
    let mut pair_m = Vec::with_capacity(3 * V * RANK);
    pair_m.extend_from_slice(&train.pair_ma);
    pair_m.extend_from_slice(&train.pair_mb);
    pair_m.extend_from_slice(&train.pair_mu);
    let mut pair_v = Vec::with_capacity(3 * V * RANK);
    pair_v.extend_from_slice(&train.pair_va);
    pair_v.extend_from_slice(&train.pair_vb);
    pair_v.extend_from_slice(&train.pair_vu);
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
    // the step and the held-out read are two costs and a line that divided one total by the steps
    // reported their sum as the step's
    println!(
        "TRAIN|done|step {global}|{} steps|{:.1} ms a step|{:.1} ms a held-out read|{checkpoint}|saved|measured",
        steps,
        step_ms / steps.max(1) as f64,
        held_ms / steps.max(1) as f64
    );
}
