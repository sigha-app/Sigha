//! A/B/A/B of the Q8 decode kernels, interleaved in one process.
//!
//! Two kernels compute the same dot - the single-row `q8_matvec_rows` and the four-row
//! interleaved `dot_rep4_q8` - and they agree bit for bit. Which one is faster is a
//! question about this machine at this moment, so one run cannot answer it: measured back
//! to back on a shared host, two runs of the same binary differ by as much as the effect.
//! The pairs below are taken alternately, so both kernels see the same conditions, and the
//! report is the median of the per-pair differences with its interquartile range and how
//! many pairs agreed on the direction.
//!
//! It builds its own tensor from a deterministic fill: no model file, so the gate that runs
//! this can run it anywhere. `AB_ROWS` and `AB_COLS` change the shape, `AB_PAIRS` the pair
//! count.

use rutrix::membw;
use rutrix::pool::Pool;
use rutrix::q4;
use rutrix::quant::{Q8Block, QTensor};
use std::time::Instant;

fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn median(v: &mut Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn quantile(sorted: &[f64], q: f64) -> f64 {
    sorted[((sorted.len() - 1) as f64 * q).round() as usize]
}

fn synthetic_q8(rows: usize, cols: usize) -> QTensor {
    let bpr = cols / 32;
    let mut s: u64 = 0x2545F4914F6CDD1D;
    let blocks: Vec<Q8Block> = (0..rows * bpr)
        .map(|_| {
            let mut qs = [0i8; 32];
            for q in qs.iter_mut() {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                *q = (((s >> 33) as i64 % 255) - 127) as i8;
            }
            Q8Block { scale: rutrix::f16::f16_from_f32(0.01), qs }
        })
        .collect();
    let rep = q4::repack4_q8(&blocks, bpr);
    QTensor::Q8 { blocks, cols, rep: Some(std::sync::Arc::new(rep)) }
}

#[test]
#[ignore = "compiles and runs in release, which is what a row in probes would pay for on every push; run it with cargo test --release -p rutrix --test ab_kernels -- --ignored --nocapture"]
fn the_two_q8_kernels_interleaved() {
    let rows = env_usize("AB_ROWS", 151936);
    let cols = env_usize("AB_COLS", 896);
    let pairs = env_usize("AB_PAIRS", 50);
    let pool = Pool::new(1);
    let buf = membw::make_buf(32 * 1024 * 1024);
    let ceiling_start = membw::bench_read(&pool, &buf, 5);
    let with_rep = synthetic_q8(rows, cols);
    let plain = match &with_rep {
        QTensor::Q8 { blocks, .. } => QTensor::Q8 { blocks: blocks.clone(), cols, rep: None },
        _ => unreachable!(),
    };
    let x: Vec<f32> = (0..cols).map(|i| (i as f32 * 0.001).sin() * 2.0).collect();
    let xq = q4::quantize_x(&x);
    let mut a = vec![0.0f32; rows];
    let mut b = vec![0.0f32; rows];
    with_rep.matvec_xq(&pool, &xq, &mut a);
    plain.matvec_xq(&pool, &xq, &mut b);
    let bytes = rows as f64 * cols as f64 * 34.0 / 32.0;
    let (mut plain_ms, mut repack_ms, mut diffs) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..pairs {
        // The order flips every pair: whoever runs second finds the weights in cache, and a
        // fixed order would hand that to one kernel in every pair - a bias that grows exactly
        // the way the effect does. (A,B) then (B,A) then (A,B) puts it on both sides.
        let (tp, tr) = if i % 2 == 0 {
            let t0 = Instant::now();
            plain.matvec_xq(&pool, &xq, &mut b);
            let tp = t0.elapsed().as_secs_f64();
            let t1 = Instant::now();
            with_rep.matvec_xq(&pool, &xq, &mut a);
            (tp, t1.elapsed().as_secs_f64())
        } else {
            let t0 = Instant::now();
            with_rep.matvec_xq(&pool, &xq, &mut a);
            let tr = t0.elapsed().as_secs_f64();
            let t1 = Instant::now();
            plain.matvec_xq(&pool, &xq, &mut b);
            (t1.elapsed().as_secs_f64(), tr)
        };
        std::hint::black_box((&a, &b));
        plain_ms.push(tp * 1e3);
        repack_ms.push(tr * 1e3);
        diffs.push((tr - tp) * 1e3);
    }
    let ceiling_end = membw::bench_read(&pool, &buf, 5);
    let pm = median(&mut plain_ms);
    let rm = median(&mut repack_ms);
    let mut d = diffs.clone();
    let med = median(&mut d);
    let (q1, q3) = (quantile(&d, 0.25), quantile(&d, 0.75));
    let same = diffs.iter().filter(|&&x| x < 0.0).count();
    println!("shape {rows}x{cols}, {pairs} pairs");
    println!("ceiling start {ceiling_start:.2} GB/s");
    println!("ceiling end {ceiling_end:.2} GB/s");
    println!("plain  median {pm:.3} ms = {:.2} GB/s", bytes / (pm / 1e3) / 1e9);
    println!("repack median {rm:.3} ms = {:.2} GB/s", bytes / (rm / 1e3) / 1e9);
    println!("per-pair difference (repack - plain): median {med:+.3} ms, IQR [{q1:+.3}, {q3:+.3}], repack faster in {same} of {pairs} pairs");
}

/// The whole decode, repack off against repack on, interleaved the same way.
///
/// This is a different number from the one above and the two are easy to confuse: the test
/// above measures the Q8 head kernel alone, this one measures a whole token through two
/// models - one loaded with `RUTRIX_REPACK=0`, one with it on - so it carries the Q4 repack
/// and the Q8 repack together. Which of the two a claim is about has to be said.
///
/// It needs the model file, so it is `#[ignore]`d and the gate does not run it:
///
///   cargo test --release -p rutrix --test ab_kernels -- --ignored --nocapture decode
#[test]
#[ignore = "needs models/qwen2.5-0.5b-instruct-q4_0.gguf; run with the `decode` filter"]
fn decode_repack_on_against_off() {
    use rutrix::model::Model;
    let p = std::env::var("MODEL").unwrap_or_else(|_| "models/qwen2.5-0.5b-instruct-q4_0.gguf".to_string());
    let pairs = env_usize("AB_PAIRS", 30);
    std::env::set_var("RUTRIX_REPACK", "0");
    let mut plain = Model::load(&p, 1, 320).expect("load without the repack");
    std::env::set_var("RUTRIX_REPACK", "1");
    let mut rep = Model::load(&p, 1, 320).expect("load with the repack");
    let text = "The capital of France is Paris and the capital of Egypt is Cairo. ".repeat(40);
    let ids = plain.tok.encode(&text);
    let prompt = &ids[..200];
    plain.reset();
    rep.reset();
    plain.prefill(prompt);
    rep.prefill(prompt);
    let tok = *prompt.last().unwrap();
    let (mut plain_ms, mut repack_ms, mut diffs) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..pairs {
        let pos = prompt.len() + i;
        let (tp, tr) = if i % 2 == 0 {
            let t0 = Instant::now();
            let _ = plain.forward(tok, pos);
            let tp = t0.elapsed().as_secs_f64();
            let t1 = Instant::now();
            let _ = rep.forward(tok, pos);
            (tp, t1.elapsed().as_secs_f64())
        } else {
            let t0 = Instant::now();
            let _ = rep.forward(tok, pos);
            let tr = t0.elapsed().as_secs_f64();
            let t1 = Instant::now();
            let _ = plain.forward(tok, pos);
            (t1.elapsed().as_secs_f64(), tr)
        };
        plain_ms.push(tp * 1e3);
        repack_ms.push(tr * 1e3);
        diffs.push((tr - tp) * 1e3);
    }
    let pm = median(&mut plain_ms);
    let rm = median(&mut repack_ms);
    let mut d = diffs.clone();
    let med = median(&mut d);
    let (q1, q3) = (quantile(&d, 0.25), quantile(&d, 0.75));
    let same = diffs.iter().filter(|&&x| x < 0.0).count();
    println!("decode, {pairs} pairs, context {} tokens", prompt.len());
    println!("plain  median {pm:.2} ms/token (RUTRIX_REPACK=0)");
    println!("repack median {rm:.2} ms/token (all Q4 and Q8 repacked)");
    println!("per-pair difference (repack - plain): median {med:+.3} ms, IQR [{q1:+.3}, {q3:+.3}], repack faster in {same} of {pairs} pairs");
}
