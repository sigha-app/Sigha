//! The two Q4 matvec shapes a decode step spends its time in, at the same kernel.
//!
//! A token reads the head (151,936 x 896) and one mlp down-projection (896 x 4864) per
//! layer. Same format, same `int_dots` path, same machine - and in the per-stage profile
//! the head moved 68 MB at 6.7 GB/s while the mlp moved 157 MB at 16.5 GB/s. This measures
//! both shapes through `q4::repack4` + `q4::dot_rep4`, which is what `matvec_xq` calls, so
//! the difference between the two rows is the shape and nothing else.
//!
//! Measured on an EPYC 9755 (32 MiB L3, one visible core), not on the target machine.

use rutrix::q4;
use std::hint::black_box;
use std::time::Instant;

fn fill(v: &mut [f32], seed: u64) {
    let mut s = seed;
    for x in v.iter_mut() {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x = ((s >> 40) as f32 / (1u64 << 24) as f32) - 0.5;
    }
}

/// Time `dot_rep4` over the whole matrix, report ms, GB/s and the per-group cost.
fn bench(name: &str, rows: usize, cols: usize) {
    let mut w = vec![0.0f32; rows * cols];
    fill(&mut w, 7);
    let blocks = q4::quantize(&w);
    drop(w);
    let bpr = q4::blocks_per_row(cols);
    let rep = q4::repack4(&blocks, bpr);
    let mut x = vec![0.0f32; cols];
    fill(&mut x, 11);
    let xq = q4::quantize_x(&x);
    let mut out = vec![0.0f32; rows];
    let bytes = (blocks.len() * std::mem::size_of::<q4::Q4Block>()) as f64;
    let reps = if bytes > 4e7 { 30 } else { 300 };
    let mut best = f64::MAX;
    for _ in 0..6 {
        let t = Instant::now();
        for _ in 0..reps {
            q4::dot_rep4(&rep, 0, rep.groups, &xq, &mut out);
        }
        best = best.min(t.elapsed().as_secs_f64() / reps as f64);
    }
    black_box(&out[0]);
    let macs = (rows * cols) as f64;
    println!(
        "{name:<10} {rows:>7} x {cols:<5} {:8.2} ms  {:6.2} GB/s  {:6.3} ns/MAC  {} groups of 4",
        best * 1e3,
        bytes / best / 1e9,
        best * 1e9 / macs,
        rep.groups
    );
}

fn main() {
    println!("q4 matvec through repack4 + dot_rep4, one thread, EPYC 9755");
    // the two shapes a Qwen2.5-0.5B decode step reads
    bench("head", 151_936, 896);
    bench("mlp_down", 896, 4864);
    bench("mlp_gate", 4864, 896);
    // and the same fan-in at two row counts, to separate fan-in from row count
    bench("wide", 4096, 896);
    bench("tall", 4096, 4864);
}
