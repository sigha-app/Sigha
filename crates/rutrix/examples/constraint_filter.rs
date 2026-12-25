//! The transformer proposes, a table of constraints removes what cannot come next.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer};

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let width: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(4);
    let limit: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let n = alphabet.len();

    // the constraint: which letters have ever followed this window. Not how often, only whether.
    let mut possible: HashMap<u64, [u64; 4]> = HashMap::new();
    for position in width..train.len() {
        let cell = possible.entry(fold(&train[position - width..position])).or_insert([0u64; 4]);
        let next = usize::from(train[position]);
        cell[next / 64] |= 1u64 << (next % 64);
    }
    let mut sizes: Vec<usize> = Vec::new();
    for cell in possible.values() {
        sizes.push(cell.iter().map(|w| w.count_ones() as usize).sum());
    }
    sizes.sort_unstable();
    let mean = sizes.iter().sum::<usize>() as f64 / sizes.len().max(1) as f64;
    println!("# {width}-letter constraint table: {} contexts, mean {} letters still possible, median {}", possible.len(), mean, sizes.get(sizes.len() / 2).copied().unwrap_or(0));

    let (d, layers, heads, context) = (64usize, 2usize, 4usize, 128usize);
    let mut model = Transformer::new(Config { d, layers, heads, context, vocab: 256 }, 12345);
    let bytes = std::fs::read("/workspace/checkpoints/tf64.bin").expect("checkpoint");
    let mut at = 4usize;
    let mut load_into = |tensor: &mut Vec<f32>| {
        for value in tensor.iter_mut() {
            *value = f32::from_le_bytes(bytes[at..at + 4].try_into().expect("four"));
            at += 4;
        }
    };
    load_into(&mut model.embed);
    load_into(&mut model.norm);
    for layer in model.layers.iter_mut() {
        load_into(&mut layer.norm1);
        load_into(&mut layer.wq);
        load_into(&mut layer.wk);
        load_into(&mut layer.wv);
        load_into(&mut layer.wo);
        load_into(&mut layer.norm2);
        load_into(&mut layer.w1);
        load_into(&mut layer.b1);
        load_into(&mut layer.w2);
        load_into(&mut layer.b2);
    }

    let (mut plain_nll, mut filtered_nll, mut strict_nll) = (0f64, 0f64, 0f64);
    let strict_penalty = 20.0f64;
    let (mut scored, mut changed, mut changed_right, mut kept_out, mut emptied) = (0usize, 0usize, 0usize, 0usize, 0usize);
    for position in context..(test.len() - 1).min(context + limit) {
        let logits = model.logits(&test[position - context..position]);
        let row = &logits[logits.len() - 256..];
        let top = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
        let weights: Vec<f64> = row.iter().map(|v| f64::from((v - top).exp())).collect();
        let total: f64 = weights.iter().sum();
        let target = usize::from(test[position]);
        plain_nll -= (weights[target] / total).ln() / std::f64::consts::LN_2;

        // the table removes what cannot come next, and the rest is renormalised
        let mut allowed = [u64::MAX; 4];
        for slot in n..256 {
            allowed[slot / 64] &= !(1u64 << (slot % 64));
        }
        let mut known = false;
        if position >= width
            && let Some(cell) = possible.get(&fold(&test[position - width..position]))
        {
            for word in 0..4 {
                allowed[word] &= cell[word];
            }
            known = true;
        }
        let mut kept = 0usize;
        let mut mass = 0f64;
        for token in 0..256 {
            if (allowed[token / 64] >> (token % 64)) & 1 == 1 {
                kept += 1;
                mass += weights[token];
            }
        }
        if !known || kept == 0 {
            emptied += 1;
            filtered_nll -= (weights[target] / total).ln() / std::f64::consts::LN_2;
            strict_nll -= (weights[target] / total).ln() / std::f64::consts::LN_2;
        } else if (allowed[target / 64] >> (target % 64)) & 1 == 0 {
            // the set said impossible and the truth came anyway: charged as impossible
            kept_out += 1;
            filtered_nll -= (weights[target] / total).ln() / std::f64::consts::LN_2;
            strict_nll += strict_penalty;
        } else {
            filtered_nll -= (weights[target] / mass).ln() / std::f64::consts::LN_2;
            strict_nll -= (weights[target] / mass).ln() / std::f64::consts::LN_2;
        }
        // does the filter change the top one, and does it change it toward the truth
        let mut best_plain = 0usize;
        let mut best_filtered = 0usize;
        let mut best_mass = -1.0f64;
        for token in 1..256 {
            if row[token] > row[best_plain] {
                best_plain = token;
            }
            if (allowed[token / 64] >> (token % 64)) & 1 == 1 && weights[token] > best_mass {
                best_mass = weights[token];
                best_filtered = token;
            }
        }
        if best_filtered != best_plain {
            changed += 1;
            if best_filtered == target {
                changed_right += 1;
            }
        }
        scored += 1;
    }
    println!("RESULT|width {width}|plain {:.4}|filtered {:.4}|strict {:.4}|top1 changed {:.2}%|changed toward truth {:.2}%|truth kept out {:.2}%|no constraint {:.2}%|{scored} letters",
        plain_nll / scored as f64,
        filtered_nll / scored as f64,
        strict_nll / scored as f64,
        100.0 * changed as f64 / scored as f64,
        100.0 * changed_right as f64 / changed.max(1) as f64,
        100.0 * kept_out as f64 / scored as f64,
        100.0 * emptied as f64 / scored as f64);

    // generate with the filter on, and say what came out
    let seed = "أعلنت وزارة التربية والتعليم نتائج";
    let mut window: Vec<u8> = alphabet.encode(&seed.chars().map(|c| c as u32).collect::<Vec<u32>>());
    while window.len() < context {
        window.insert(0, 0);
    }
    let mut written: Vec<u8> = Vec::new();
    let (mut forced, mut chosen) = (0usize, 0usize);
    for _ in 0..600 {
        let logits = model.logits(&window[window.len() - context..]);
        let row = &logits[logits.len() - 256..];
        let mut allowed = [u64::MAX; 4];
        for slot in n..256 {
            allowed[slot / 64] &= !(1u64 << (slot % 64));
        }
        let mut kept = 0usize;
        if let Some(cell) = possible.get(&fold(&window[window.len() - width..])) {
            for word in 0..4 {
                allowed[word] &= cell[word];
            }
            for token in 0..256 {
                if (allowed[token / 64] >> (token % 64)) & 1 == 1 {
                    kept += 1;
                }
            }
        }
        let mut best = 0usize;
        for token in 1..256 {
            let inside = kept == 0 || (allowed[token / 64] >> (token % 64)) & 1 == 1;
            let best_inside = kept == 0 || (allowed[best / 64] >> (best % 64)) & 1 == 1;
            if inside && (!best_inside || row[token] > row[best]) {
                best = token;
            }
        }
        if kept == 1 {
            forced += 1;
        } else {
            chosen += 1;
        }
        written.push(best as u8);
        window.push(best as u8);
    }
    let mut seen = std::collections::HashSet::new();
    for start in 0..train.len().saturating_sub(12) {
        seen.insert(fold(&train[start..start + 12]));
    }
    let copied = written.windows(12).filter(|w| seen.contains(&fold(w))).count();
    let mut period = 0usize;
    for p in 1..=64 {
        let mut start = written.len();
        while start > p && written[start - 1] == written[start - 1 - p] {
            start -= 1;
        }
        if written.len() - start >= 24 && written.len() - start >= 3 * p {
            period = p;
            break;
        }
    }
    let mut distinct = [false; 256];
    for token in &written {
        distinct[usize::from(*token)] = true;
    }
    let text: String = written.iter().map(|t| char::from_u32(alphabet.tokens[usize::from(*t)]).unwrap_or('?')).collect();
    println!("GENERATE|copy 12-gram {:.2}%|loop {period}|distinct {:.2}%|forced by the set alone {:.2}%|transformer chose {:.2}%",
        100.0 * copied as f64 / (written.len() - 11) as f64,
        100.0 * distinct.iter().filter(|s| **s).count() as f64 / 600.0,
        100.0 * forced as f64 / 600.0,
        100.0 * chosen as f64 / 600.0);
    println!("RAW {}", &text[..text.char_indices().nth(220).map(|(i, _)| i).unwrap_or(text.len())]);
}
