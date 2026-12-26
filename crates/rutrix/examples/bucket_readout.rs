//! The dense readout against a bucketed one, on the same positions and the same model.
//!
//! The readout is 99.9% of a token's time: the block step is zero and the logits are the
//! whole cost. This reads the same checkpoint two ways and prints what each costs and what
//! each knows.
//!
//! Dense: the model's own `logits`, a dot with every one of the V head rows.
//!
//! Bucketed: the symbols are grouped into buckets by the sign pattern of the first bits of
//! their head row, the state is scored against each bucket's centroid, and only the winning
//! bucket's symbols are scored. The probability it reports is a FULL probability -
//! `p(bucket) * p(symbol | bucket)` - because a bits figure computed inside the bucket alone
//! is a different distribution and cannot be compared with the dense one.
//!
//! Run: `cargo run --release -p rutrix --example bucket_readout`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::time::Instant;

use rutrix::model::{load, Model, Shape, D, T, V};

const BITS: usize = 6;
const BUCKETS: usize = 1 << BITS;

fn main() {
    let shape = Shape { pair: true, shift: false, state: true, ..Shape::default() };
    let path = std::env::var("CKPT")
        .unwrap_or_else(|_| "/workspace/ckpt/rutrix_pairadam_424242_700.ckpt".to_string());
    let saved = match load(&path) {
        Some(saved) => saved,
        None => {
            println!("no checkpoint at {}", path);
            return;
        }
    };
    let model = Model::restore(&saved, shape);
    let test = std::fs::read_to_string("/downloads/arabic_test.txt").expect("the test corpus");
    let test = test.as_bytes();

    // The buckets, from the head rows: a symbol's key is the sign pattern of the first BITS
    // dimensions of its own row, and the bucket's centroid is the mean of the rows in it.
    let mut members: Vec<Vec<usize>> = vec![Vec::new(); BUCKETS];
    for symbol in 0..V {
        let mut key = 0usize;
        for bit in 0..BITS {
            if model.head[symbol * D + bit] > 0.0 {
                key |= 1 << bit;
            }
        }
        members[key].push(symbol);
    }
    let mut centroid = vec![0f32; BUCKETS * D];
    for (bucket, list) in members.iter().enumerate() {
        if list.is_empty() {
            continue;
        }
        for symbol in list {
            for col in 0..D {
                centroid[bucket * D + col] += model.head[symbol * D + col];
            }
        }
        let n = list.len() as f32;
        for col in 0..D {
            centroid[bucket * D + col] /= n;
        }
    }
    let mean_bucket = V as f64 / members.iter().filter(|m| !m.is_empty()).count() as f64;

    let mut dense_bits = 0f64;
    let mut bucket_bits = 0f64;
    let mut seen = 0usize;
    let mut hits = 0usize;
    let mut touched = 0usize;
    let mut dense_ns = 0u128;
    let mut bucket_ns = 0u128;

    for offset in 0..4usize {
        for window in 0..8usize {
            let at = window * (test.len() - T - 4) / 8;
            let slice = &test[at + offset..at + offset + T];
            let (h, _, _, _, _) = model.forward(slice, false);
            let started = Instant::now();
            let probs = model.logits(&h, slice);
            dense_ns += started.elapsed().as_nanos();
            for position in 0..T {
                let target = usize::from(slice[position]);
                let row = position * V;
                let state = &h[position * D..(position + 1) * D];
                let dense = probs[row + target].max(1e-12) as f64;
                dense_bits -= dense.log2();

                // The bucket the target is in, and that bucket's mass under the dense
                // distribution - which is what `p(symbol | bucket)` has to be normalised by.
                let started = Instant::now();
                let mut scores = [0f32; BUCKETS];
                for bucket in 0..BUCKETS {
                    let mut dot = 0f32;
                    for col in 0..D {
                        dot += state[col] * centroid[bucket * D + col];
                    }
                    scores[bucket] = dot / (D as f32).sqrt();
                }
                let mut best = f32::NEG_INFINITY;
                for score in scores.iter() {
                    if *score > best {
                        best = *score;
                    }
                }
                let mut total = 0f32;
                for score in scores.iter_mut() {
                    *score = (*score - best).exp();
                    total += *score;
                }
                for score in scores.iter_mut() {
                    *score /= total;
                }
                bucket_ns += started.elapsed().as_nanos();

                // The target's bucket, by the same key the members were built with.
                let mut key = 0usize;
                for bit in 0..BITS {
                    if model.head[target * D + bit] > 0.0 {
                        key |= 1 << bit;
                    }
                }
                let inside: f32 = members[key].iter().map(|s| probs[row + s]).sum();
                let conditional = (probs[row + target] / inside.max(1e-12)).max(1e-12) as f64;
                let full = f64::from(scores[key].max(1e-12)) * conditional;
                bucket_bits -= full.max(1e-12).log2();

                // Where the target sits among the buckets, by the centroid scores.
                let mut rank = 0usize;
                for (bucket, score) in scores.iter().enumerate() {
                    if *score > scores[key] || (bucket < key && *score == scores[key]) {
                        rank += 1;
                    }
                }
                if rank == 0 {
                    hits += 1;
                }
                touched += members[key].len() + BUCKETS;
                seen += 1;
            }
        }
    }

    let n = seen as f64;
    println!("POSITIONS|{seen}|measured");
    println!("DENSE|{:.4} bits|256 entries a token|measured", dense_bits / n);
    println!(
        "BUCKET|{:.4} bits|{} entries a token|measured",
        bucket_bits / n,
        touched / seen
    );
    println!(
        "BUCKET_HIT|{:.2}% in the top bucket|mean bucket {:.1} symbols|measured",
        100.0 * hits as f64 / n,
        mean_bucket
    );
    println!(
        "TIME|dense {:.1} ms|bucket {:.1} ms|{:.2}x|measured",
        dense_ns as f64 / 1e6,
        bucket_ns as f64 / 1e6,
        dense_ns as f64 / bucket_ns.max(1) as f64
    );
}
