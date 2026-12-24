//! What one bit a weight does to the loop: a multiply a cell, or a signed add.
use std::time::Instant;

use rutrix::model::{rand, D, V, WORDS};

fn main() {
    let mut state = 7u64;
    let head: Vec<f32> = (0..V * D).map(|_| rand(&mut state) * 2.0 - 1.0).collect();
    let h: Vec<f32> = (0..D).map(|_| rand(&mut state)).collect();
    let mut signs = vec![0u64; V * WORDS];
    let mut scales = vec![1.0f32; V];
    for symbol in 0..V {
        let row = &head[symbol * D..(symbol + 1) * D];
        let mut total = 0f32;
        for value in row {
            total += value.abs();
        }
        scales[symbol] = total / D as f32;
        for col in 0..D {
            if row[col] >= 0.0 {
                signs[symbol * WORDS + col / 64] |= 1u64 << (col % 64);
            }
        }
    }
    let rounds = 2000;
    let mut best_float = f64::INFINITY;
    let mut best_sign = f64::INFINITY;
    let mut best_mask = f64::INFINITY;
    for _ in 0..5 {
        let started = Instant::now();
        for _ in 0..rounds {
            let mut out = vec![0f32; V];
            for (symbol, slot) in out.iter_mut().enumerate() {
                let mut dot = 0f32;
                for col in 0..D {
                    dot += h[col] * head[symbol * D + col];
                }
                *slot = dot;
            }
            std::hint::black_box(&out);
        }
        best_float = best_float.min(started.elapsed().as_secs_f64());

        let started = Instant::now();
        for _ in 0..rounds {
            let mut out = vec![0f32; V];
            for (symbol, slot) in out.iter_mut().enumerate() {
                let row = &signs[symbol * WORDS..(symbol + 1) * WORDS];
                let mut sum = 0f32;
                for col in 0..D {
                    let positive = (row[col / 64] >> (col % 64)) & 1 == 1;
                    sum += if positive { h[col] } else { -h[col] };
                }
                *slot = sum * scales[symbol];
            }
            std::hint::black_box(&out);
        }
        best_sign = best_sign.min(started.elapsed().as_secs_f64());

        let started = Instant::now();
        for _ in 0..rounds {
            let mut out = vec![0f32; V];
            for (symbol, slot) in out.iter_mut().enumerate() {
                let row = &signs[symbol * WORDS..(symbol + 1) * WORDS];
                let mut sum = 0f32;
                for col in 0..D {
                    let sign = 1.0f32 - 2.0 * ((row[col / 64] >> (col % 64)) & 1) as f32;
                    sum += h[col] * sign;
                }
                *slot = sum * scales[symbol];
            }
            std::hint::black_box(&out);
        }
        best_mask = best_mask.min(started.elapsed().as_secs_f64());
    }
    println!("SIGNSUM|float multiply|{:.3} ms|{rounds} rounds|measured", 1000.0 * best_float / rounds as f64);
    println!("SIGNSUM|signed add|{:.3} ms|{rounds} rounds|measured", 1000.0 * best_sign / rounds as f64);
    println!("SIGNSUM|sign as float|{:.3} ms|{rounds} rounds|measured", 1000.0 * best_mask / rounds as f64);
}
