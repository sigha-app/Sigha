//! The counter keyed on the cell's state instead of on the raw bytes.
//!
//! The stack reads a window and leaves a state at the top floor. That state is the cell's answer to
//! "what has been read", and it is smaller than the window it came from: two hundred and sixty four
//! floats against sixty three symbols. A counter keyed on the state therefore has fewer keys than a
//! counter keyed on the raw bytes, and the question this arm answers is whether the bits survive the
//! coarser key - because a table that keeps the text is not a model.
//!
//! The key is the signs of the first `BITS` dimensions of that state: a coarse, learned shape, and
//! the coarseness is the whole point. The probability comes from the counts, not from the readout.
//!
//! `CKPT` is a trained checkpoint from the hex arm. A run without one keys on an untrained state,
//! which is a different (and worse) arm - the header line says which was used.

use std::collections::HashMap;
use std::env;

use rutrix::hex::{BUCKETS, CELLS, Hex, PER_BUCKET, V, WINDOW};
use rutrix::letters::Alphabet;

const ALPHA: f64 = 0.5;

fn n_of(d: usize) -> f64 {
    d.max(1) as f64
}

fn main() {
    let train_path =
        env::var("TRAIN").unwrap_or_else(|_| "/downloads/arabic_train-98ded7d1.txt".to_string());
    let test_path =
        env::var("TEST").unwrap_or_else(|_| "/downloads/arabic_test-7c1e1cf0.txt".to_string());
    let d: usize = env::var("D").ok().and_then(|v| v.parse().ok()).unwrap_or(264);
    let floors: usize = env::var("FLOORS").ok().and_then(|v| v.parse().ok()).unwrap_or(7);
    let seed: u64 = env::var("SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(99);
    let bits: usize = env::var("BITS").ok().and_then(|v| v.parse().ok()).unwrap_or(24);
    let mix: f64 = env::var("MIX").ok().and_then(|v| v.parse().ok()).unwrap_or(8.0);
    let train_positions: usize =
        env::var("TRAIN_POS").ok().and_then(|v| v.parse().ok()).unwrap_or(6000);
    let eval_positions: usize =
        env::var("EVAL_POS").ok().and_then(|v| v.parse().ok()).unwrap_or(512);

    let train_text = std::fs::read_to_string(&train_path).expect("the training text");
    let test_text = std::fs::read_to_string(&test_path).expect("the test text");
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let alphabet = Alphabet::from(&letters(&train_text));
    let train = alphabet.encode(&letters(&train_text));
    let test = alphabet.encode(&letters(&test_text));

    let mut counts = [0u32; V];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let mut order: Vec<(u32, u8)> = (0..V).map(|symbol| (counts[symbol], symbol as u8)).collect();
    order.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    let order: Vec<u8> =
        order.into_iter().filter(|(count, _)| *count > 0).map(|(_, symbol)| symbol).collect();
    let _ = (BUCKETS, PER_BUCKET, CELLS);

    let mut hex = Hex::new(seed, d, V, floors, &order);
    let checkpoint = env::var("CKPT").unwrap_or_default();
    let mut from = "an untrained state".to_string();
    if let Ok(bytes) = std::fs::read(&checkpoint)
        && bytes.len() > 28
        && &bytes[0..4] == b"HX01"
    {
        let read = |at: usize| -> u64 {
            let mut word = [0u8; 8];
            word.copy_from_slice(&bytes[at..at + 8]);
            u64::from_le_bytes(word)
        };
        let saved_d = read(4) as usize;
        let saved_floors = read(12) as usize;
        let saved_steps = read(20) as usize;
        let body = &bytes[28..];
        if saved_d == d && saved_floors == floors && body.len() == hex.p.len() * 4 {
            for (at, slot) in hex.p.iter_mut().enumerate() {
                let mut word = [0u8; 4];
                word.copy_from_slice(&body[at * 4..at * 4 + 4]);
                *slot = f32::from_le_bytes(word);
            }
            from = format!("{checkpoint} at {saved_steps} steps");
        }
    }

    // the key: the signs of the first `bits` dimensions of the top floor's state. With CENTER the
    // state is first measured against its own training mean, so the key reads the deviation and not
    // the level - a state that is a constant plus a thin edge signs the constant and says nothing.
    let centered = env::var("CENTER").map(|v| v != "0").unwrap_or(false);
    let mut centre = vec![0f64; d];
    let key_of = |state: &[f32], centre: &[f64]| -> u128 {
        let mut key = 0u128;
        for at in 0..bits.min(state.len()) {
            let value = if centered { f64::from(state[at]) - centre[at] } else { f64::from(state[at]) };
            if value >= 0.0 {
                key |= 1u128 << at;
            }
        }
        key
    };

    // the counts: one table, the state's key, the bit position in the byte and the bits of this
    // byte already known. The unkeyed totals ride beside it and are what a thin key mixes with.
    let mut table: HashMap<u128, [u32; 2]> = HashMap::new();
    let mut plain = vec![[0u32; 2]; 8 * 256];
    if centered {
        // the mean the key is measured against: the same windows the counts are built from, so the
        // two passes see the same state
        let mut taken = 0usize;
        let mut at = 0usize;
        let span = train.len() - WINDOW - 1;
        let stride = (span / train_positions.max(1)).max(1);
        while at + WINDOW + 1 < train.len() && taken < train_positions {
            hex.loss_and_grad(&train[at..at + WINDOW], train[at + WINDOW]);
            for dim in 0..d {
                centre[dim] += f64::from(hex.last_top[dim]);
            }
            taken += 1;
            at += stride;
        }
        for value in centre.iter_mut() {
            *value /= taken.max(1) as f64;
        }
    }
    let span = train.len() - WINDOW - 1;
    let stride = (span / train_positions.max(1)).max(1);
    let started = std::time::Instant::now();
    let mut seen = 0usize;
    let mut at = 0usize;
    while at + WINDOW + 1 < train.len() && seen < train_positions {
        let target = train[at + WINDOW];
        hex.loss_and_grad(&train[at..at + WINDOW], target);
        let key = key_of(&hex.last_top, &centre);
        let mut partial = 0usize;
        for position in 0..8 {
            let bit = (target >> (7 - position)) & 1;
            let slot = key | ((position as u128) << 100) | ((partial as u128) << 104);
            let entry = table.entry(slot).or_insert([0u32; 2]);
            entry[usize::from(bit)] += 1;
            plain[position * 256 + partial][usize::from(bit)] += 1;
            partial = (partial << 1) | usize::from(bit);
        }
        seen += 1;
        at += stride;
    }
    let forward_ms = started.elapsed().as_secs_f64() * 1000.0 / seen as f64;
    // what the state looks like across windows: a dimension that barely moves carries no choice,
    // and a state made of those is a constant with a thin edge on it
    let mut sum = vec![0f64; d];
    let mut sum_sq = vec![0f64; d];
    let mut samples = 0usize;
    let mut at = 0usize;
    let mut taken = 0usize;
    while at + WINDOW + 1 < train.len() && taken < 400 {
        hex.loss_and_grad(&train[at..at + WINDOW], train[at + WINDOW]);
        for dim in 0..d {
            let value = f64::from(hex.last_top[dim]);
            sum[dim] += value;
            sum_sq[dim] += value * value;
        }
        samples += 1;
        taken += 1;
        at += stride;
    }
    let n = samples.max(1) as f64;
    let mut flat = 0usize;
    let mut std_mean = 0f64;
    let mut mean_abs = 0f64;
    for dim in 0..d {
        let mean = sum[dim] / n;
        let var = (sum_sq[dim] / n - mean * mean).max(0.0);
        let sd = var.sqrt();
        std_mean += sd;
        mean_abs += mean.abs();
        if sd < 0.05 * mean.abs().max(1e-9) {
            flat += 1;
        }
    }
    println!(
        "STATE|{d} dimensions|{samples} windows|mean |dim| {:.3}|mean sd {:.3}|{flat} dimensions with sd under 5% of their mean|measured",
        mean_abs / n_of(d),
        std_mean / n_of(d)
    );

    let predict = |key: u128, position: usize, partial: usize| -> f64 {
        let slot = key | ((position as u128) << 100) | ((partial as u128) << 104);
        let base = plain[position * 256 + partial];
        let p_base = (f64::from(base[1]) + ALPHA) / (f64::from(base[0] + base[1]) + 2.0 * ALPHA);
        match table.get(&slot) {
            Some(entry) => {
                let total = f64::from(entry[0] + entry[1]);
                (f64::from(entry[1]) + mix * p_base) / (total + mix)
            }
            None => p_base,
        }
    };

    // evaluation: the first `eval_positions` characters of the test text, every byte of them
    let mut cost = 0f64;
    let mut bytes = 0usize;
    let mut characters = 0usize;
    let mut context: Vec<u8> = test[..WINDOW.min(test.len())].to_vec();
    for target in &test[WINDOW.min(test.len())..] {
        if characters >= eval_positions {
            break;
        }
        if target & 0xC0 != 0x80 {
            characters += 1;
        }
        hex.loss_and_grad(&context[context.len() - WINDOW..], *target);
        let key = key_of(&hex.last_top, &centre);
        let mut partial = 0usize;
        for position in 0..8 {
            let bit = (target >> (7 - position)) & 1;
            let one = predict(key, position, partial);
            let p = if bit == 1 { one } else { 1.0 - one };
            cost -= p.max(1e-12).log2();
            partial = (partial << 1) | usize::from(bit);
        }
        bytes += 1;
        context.push(*target);
    }
    let peak = std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status
                .lines()
                .find(|line| line.starts_with("VmHWM:"))
                .and_then(|line| line.split_whitespace().nth(1).map(|kb| kb.to_string()))
        })
        .unwrap_or_else(|| "?".to_string());
    println!(
        "CELLCOUNT|{from}|D {d}|{floors} floors|window {WINDOW}|key {bits} sign bits|mix {mix}|{} windows seen|{} keys|{:.4} bits a byte|{:.4} bits a character|{characters} characters|{bytes} bytes|{forward_ms:.1} ms a forward|peak {peak} kB|measured",
        seen,
        table.len(),
        cost / bytes as f64,
        cost / characters as f64,
    );
}
