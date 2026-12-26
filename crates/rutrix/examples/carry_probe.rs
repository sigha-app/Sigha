//! What a window keeps of the window before it, measured on the same positions every way.
//!
//! The window's state starts at zero, so the first symbol of every window is read as if nothing
//! came before it. Three carries are compared on the same held-out text and the same positions:
//! nothing, the state as it is, and the state folded to fewer columns. The fold is the question:
//! the state is D floats and the window is T symbols, so carrying it whole costs more than the
//! window it stands for, and a summary has to be smaller than what it replaces to be one.
//!
//! Run: `STATE=1 CKPT_PATH=/tmp/x.ckpt TRAIN=... TEST=... \
//!       cargo run --release --example carry_probe`

use rutrix::model::{load, summarize, D, Model, Shape};

const T: usize = 64;
const V: usize = 256;
const WINDOWS: usize = 32;

fn main() {
    let shape = Shape::from_env();
    let checkpoint = std::env::var("CKPT_PATH").unwrap_or_else(|_| "/tmp/train_binary_attn.ckpt".to_string());
    let saved = match load(&checkpoint) {
        Some(saved) => saved,
        None => {
            println!("CARRY|no checkpoint at {checkpoint}|not measured");
            return;
        }
    };
    let model = Model::restore(&saved, shape);
    if !model.state_on {
        println!("CARRY|the checkpoint has no state in it|STATE=1 is needed|not measured");
        return;
    }
    let test = std::fs::read(std::env::var("TEST").unwrap_or_else(|_| "/downloads/arabic_test.txt".to_string()))
        .expect("the test file");
    let real = {
        let mut seen = [false; V];
        for token in test.iter() {
            seen[usize::from(*token)] = true;
        }
        seen.iter().filter(|used| **used).count()
    };

    // One pass over the windows for one carry rule. The block path does not read the state, so the
    // carried run is added to the plain one by difference instead of a second forward.
    let run = |width: Option<usize>| -> (f64, f64, f64) {
        let mut nll = 0f64;
        let mut nll_real = 0f64;
        let mut hits = 0usize;
        let mut seen = 0usize;
        let mut carry: Vec<f32> = Vec::new();
        for window in 0..WINDOWS {
            let at = window * (test.len() - T - 2) / WINDOWS;
            let tokens = &test[at..at + T];
            let (mut h, _, _, _, _) = model.forward(tokens, false);
            if let Some(width) = width {
                let carried = model.state_run_carry(tokens, &carry);
                let plain = model.state_run(tokens);
                for index in 0..tokens.len() * D {
                    h[index] += model.state_gain * (carried[index] - plain[index]);
                }
                carry = summarize(&carried[(tokens.len() - 1) * D..], width);
            }
            let probs = model.logits(&h, tokens);
            for position in 0..T {
                let target = usize::from(test[at + position + 1]);
                let mut best = 0usize;
                let mut best_value = 0f32;
                for symbol in 0..V {
                    if probs[position * V + symbol] > best_value {
                        best_value = probs[position * V + symbol];
                        best = symbol;
                    }
                }
                if best == target {
                    hits += 1;
                }
                nll -= f64::from(probs[position * V + target].max(1e-12)).log2();
                let live: f32 = probs[position * V..position * V + real].iter().sum();
                nll_real -= f64::from(
                    (probs[position * V + target] / live.max(1e-12)).max(1e-12),
                )
                .log2();
                seen += 1;
            }
        }
        (nll / seen as f64, 100.0 * hits as f64 / seen as f64, nll_real / seen as f64)
    };

    println!(
        "CARRY|checkpoint {checkpoint}|window {T}|{WINDOWS} windows|{real} symbols live|state gain {:.4}|measured",
        model.state_gain
    );
    let moved = model.state_decay.iter().filter(|value| **value != 0.5).count();
    println!(
        "CARRY|decay {} columns moved off the 0.5 start|first {:.4} {:.4} {:.4}|measured",
        moved,
        model.state_decay[0],
        model.state_decay[1],
        model.state_decay[2]
    );
    if model.state_gain == 0.0 {
        // a carry multiplies the run by this gain; at zero every rule lands on the same bits and
        // the run would print a row of zeros that looks like a measurement of nothing
        println!("CARRY|the state gain is zero, so no carry can reach the head|the checkpoint was trained without the state|not measured");
        return;
    }
    let (none, none_acc, none_real) = run(None);
    println!("CARRY|no carry|{none:.4} bits|{none_acc:.2}%|{none_real:.4} bits live|measured");
    let (raw, raw_acc, raw_real) = run(Some(D));
    println!("CARRY|raw carry {D} columns|{raw:.4} bits|{raw_acc:.2}%|{raw_real:.4} bits live|delta {:.4}|measured", raw - none);
    for width in [64usize, 32, 16] {
        let (bits, acc, real_bits) = run(Some(width));
        println!("CARRY|summary carry {width} columns|{bits:.4} bits|{acc:.2}%|{real_bits:.4} bits live|delta {:.4}|measured", bits - none);
    }
}
