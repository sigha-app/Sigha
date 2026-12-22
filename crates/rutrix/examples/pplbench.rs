//! On-file instrument: perplexity (llama-perplexity windowing), the per-stage decode split,
//! and the same Q8 kernel measured on the same 145 MB synthetic buffer at three points in
//! one process: before the model is loaded, after it is loaded, and after it is dropped and
//! the heap is trimmed. The three numbers separate "this kernel is slow" from "this process
//! is slow".
//!
//! `cargo run --release --example pplbench -- <model.gguf> [threads] [ctx] [n_decode]`
use rutrix::model::Model;
use rutrix::quant::{Q8Block, Q8_BLOCK};
use std::time::Instant;

const ROWS: usize = 151936;

struct Synth {
    blocks: Vec<Q8Block>,
    xq: rutrix::q4::XQ8,
    nb: usize,
}

fn synth(cols: usize) -> Synth {
    let nb = cols / Q8_BLOCK;
    let mut s: u32 = 12345;
    let mut blocks = Vec::with_capacity(ROWS * nb);
    for _ in 0..ROWS * nb {
        let mut qs = [0i8; Q8_BLOCK];
        for q in qs.iter_mut() {
            s = s.wrapping_mul(1664525).wrapping_add(1013904223);
            *q = ((s >> 24) as i32 - 128) as i8;
        }
        blocks.push(Q8Block { scale: 0x2E66, qs });
    }
    let x: Vec<f32> = (0..cols).map(|i| ((i as f32) * 0.01).sin()).collect();
    let xq = rutrix::q4::quantize_x(&x);
    Synth { blocks, xq, nb }
}

/// One pass over the whole buffer, median of three passes (the buffer is 4.5x the L3, so
/// each pass is cold; three passes also give a spread instead of a lucky minimum).
fn measure(s: &Synth) -> (f64, f64) {
    let mut o = vec![0.0f32; ROWS];
    let mut v = Vec::new();
    for _ in 0..3 {
        let t = Instant::now();
        for r in 0..ROWS {
            o[r] = unsafe { rutrix::quant::q8_dot_xq8_v2(&s.blocks[r * s.nb..(r + 1) * s.nb], &s.xq) };
        }
        v.push(t.elapsed().as_secs_f64());
        std::hint::black_box(&o);
    }
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let bytes = (ROWS * s.nb * 34) as f64;
    // the same work through one target_feature call that owns the row loop
    let mut w = Vec::new();
    for _ in 0..3 {
        let t = Instant::now();
        unsafe { rutrix::quant::q8_matvec_rows(&s.blocks, s.nb, &s.xq, &mut o) };
        w.push(t.elapsed().as_secs_f64());
    }
    w.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!(
        "    per-row call {:.2} ms {:.1} GB/s | row loop in one call {:.2} ms {:.1} GB/s",
        v[1] * 1e3,
        bytes / v[1] / 1e9,
        w[1] * 1e3,
        bytes / w[1] / 1e9
    );
    (v[1] * 1e3, bytes / v[1] / 1e9)
}

extern "C" {
    fn malloc_trim(pad: usize) -> i32;
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let path = a.get(1).expect("usage: pplbench <model.gguf> [threads] [ctx] [n_decode]");
    let threads: usize = a.get(2).map(|s| s.parse().unwrap()).unwrap_or(1);
    let ctx: usize = a.get(3).map(|s| s.parse().unwrap()).unwrap_or(256);
    let n_dec: usize = a.get(4).map(|s| s.parse().unwrap()).unwrap_or(64);

    // (1) before the model exists
    let s = synth(896);
    let (ms0, g0) = measure(&s);
    println!("synth head before load  {ms0:.2} ms  {g0:.1} GB/s  (median of 3)");

    let t0 = Instant::now();
    let mut m = Model::load(path, threads, ctx).expect("load model");
    println!("load {:.3} s  threads {threads} ctx {ctx}", t0.elapsed().as_secs_f64());

    // (2) with the model resident
    let (ms1, g1) = measure(&s);
    println!("synth head after load   {ms1:.2} ms  {g1:.1} GB/s  (median of 3)");

    let (hms, hbytes) = m.head_bench(5);
    println!(
        "head tensor itself      {hms:.2} ms  {:.1} GB/s over {:.1} MB",
        hbytes as f64 / (hms / 1e3) / 1e9,
        hbytes as f64 / 1e6
    );

    let text = include_str!("../data/ppl.txt");
    let p = m.perplexity(text, ctx);
    println!(
        "ppl {:.4}  mean_nll {:.4}  scored {}  windows {}  tokens {}  {:.3} s",
        p.ppl, p.mean_nll, p.scored, p.windows, p.tokens, p.secs
    );

    let names = ["embd/norm", "qkv", "attn", "o", "gate/up", "down", "mlp-other", "head"];
    let toks = m.stage_tokens.max(1) as f64;
    let mut sum = 0.0f64;
    for (i, _n) in names.iter().enumerate() {
        sum += m.stages[i];
    }
    print!("stages ms/token:");
    for (i, n) in names.iter().enumerate() {
        print!(" {n} {:.3}", m.stages[i] * 1e3 / toks);
    }
    println!(" | sum {:.3}", sum * 1e3 / toks);

    let prompt = m.tok.encode("The capital of France is Paris. It has been the political and cultural center of the country for centuries.");
    m.reset();
    let mut pos = 0usize;
    for &id in &prompt {
        m.forward(id, pos);
        pos += 1;
    }
    let mut dec = Vec::new();
    for _ in 0..3 {
        m.reset();
        let mut pos = 0usize;
        for &id in &prompt {
            m.forward(id, pos);
            pos += 1;
        }
        let t = Instant::now();
        let mut id = prompt[prompt.len() - 1];
        for _ in 0..n_dec {
            let logits = m.forward(id, pos);
            pos += 1;
            id = logits
                .iter()
                .enumerate()
                .max_by(|x, y| x.1.partial_cmp(y.1).unwrap())
                .map(|(i, _)| i as u32)
                .unwrap();
        }
        dec.push(t.elapsed().as_secs_f64() * 1e3 / n_dec as f64);
    }
    dec.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!(
        "decode {:.2} ms/token  {:.1} tok/s  (median of 3 runs of {n_dec} steps, ctx {ctx})",
        dec[1],
        1e3 / dec[1]
    );

    // (3) model gone, heap returned
    drop(m);
    let trimmed = unsafe { malloc_trim(0) };
    let (ms2, g2) = measure(&s);
    println!("synth head after drop  {ms2:.2} ms  {g2:.1} GB/s  (median of 3, malloc_trim -> {trimmed})");
    println!("rss {} MB", rutrix::model::peak_rss_mb().unwrap_or(0.0) as i64);
}
