//! On-file instrument: perplexity (llama-perplexity windowing) plus greedy decode time.
//! `cargo run --release --example pplbench -- <model.gguf> [threads] [ctx] [n_decode]`
//! Prints PPL, mean NLL, scored tokens, decode ms/token and tok/s. One number, one machine.
use rutrix::model::Model;
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let path = a.get(1).expect("usage: pplbench <model.gguf> [threads] [ctx] [n_decode]");
    let threads: usize = a.get(2).map(|s| s.parse().unwrap()).unwrap_or(1);
    let ctx: usize = a.get(3).map(|s| s.parse().unwrap()).unwrap_or(256);
    let n_dec: usize = a.get(4).map(|s| s.parse().unwrap()).unwrap_or(64);
    let t0 = Instant::now();
    let mut m = Model::load(path, threads, ctx).expect("load model");
    println!("load {:.3} s  threads {threads} ctx {ctx}", t0.elapsed().as_secs_f64());
    let text = include_str!("../data/ppl.txt");
    let p = m.perplexity(text, ctx);
    println!(
        "ppl {:.4}  mean_nll {:.4}  scored {}  windows {}  tokens {}  {:.3} s",
        p.ppl, p.mean_nll, p.scored, p.windows, p.tokens, p.secs
    );
    // greedy decode: prompt once, then n_dec steps; time only the steady-state steps.
    let prompt = m.tok.encode("The capital of France is Paris. It has been the political and cultural center of the country for centuries.");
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
    let s = t.elapsed().as_secs_f64();
    let (hms, hbytes) = m.head_bench(10);
    println!(
        "head alone {:.2} ms/pass = {:.1} GB/s over {:.1} MB (matvec_decode, 10 passes)",
        hms,
        hbytes as f64 / (hms / 1e3) / 1e9,
        hbytes as f64 / 1e6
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
    println!("decode {:.2} ms/token  {:.1} tok/s  ({n_dec} steps, 1 thread, ctx {ctx})", s * 1000.0 / n_dec as f64, n_dec as f64 / s);
}
