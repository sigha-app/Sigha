//! Counts heap allocations during greedy decode: the measurement behind the README's
//! "zero-allocation decode" claim. Run with `cargo run --release --example alloccount`.
//! The warm-up pass grows every scratch buffer first, so what is counted is steady-state
//! per-token traffic (plus the per-prompt GEMM panels, which are one allocation each).
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

static ALLOCS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);
static HIST: [AtomicU64; 33] = [const { AtomicU64::new(0) }; 33];
static HISTB: [AtomicU64; 33] = [const { AtomicU64::new(0) }; 33];

struct Counting;
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        BYTES.fetch_add(l.size() as u64, Ordering::Relaxed);
        let b = (usize::BITS - (l.size().max(1) - 1).leading_zeros()) as usize;
        HIST[b].fetch_add(1, Ordering::Relaxed);
        HISTB[b].fetch_add(l.size() as u64, Ordering::Relaxed);

        System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        System.dealloc(p, l)
    }
}

#[global_allocator]
static A: Counting = Counting;

fn main() {
    let path = std::env::var("MODEL").unwrap_or_else(|_| "models/qwen2.5-0.5b-instruct-q4_0.gguf".into());
    let threads: usize = std::env::var("THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let mut m = rutrix::model::Model::load(&path, threads, 512).unwrap();
    // warm up: one token so first-use capacities exist
    let stop = [m.tok.id_of("<|im_end|>").unwrap_or(151645)];
    let _ = m.generate(&rutrix::model::chatml_prompt("hi"), 2, &stop);
    for h in HIST.iter().chain(HISTB.iter()) { h.store(0, Ordering::Relaxed); }
    let a0 = ALLOCS.load(Ordering::Relaxed);
    let b0 = BYTES.load(Ordering::Relaxed);
    let r = m.generate(&rutrix::model::chatml_prompt("Write one sentence about memory bandwidth."), 16, &stop);
    let a1 = ALLOCS.load(Ordering::Relaxed);
    let b1 = BYTES.load(Ordering::Relaxed);
    // a second, longer generation: the delta isolates steady-state per-token traffic
    let a_mid = ALLOCS.load(Ordering::Relaxed);
    let b_mid = BYTES.load(Ordering::Relaxed);
    let r2 = m.generate(&rutrix::model::chatml_prompt("Write one sentence about memory bandwidth."), 64, &stop);
    let a2 = ALLOCS.load(Ordering::Relaxed) - a_mid;
    let b2 = BYTES.load(Ordering::Relaxed) - b_mid;
    let t2 = r2.decode_tokens.max(1) as u64;
    println!("long run: {} tokens, {} allocs ({} /token), {} bytes ({} /token)", r2.decode_tokens, a2, a2 / t2, b2, b2 / t2);
    // pure decode loop, no prefill at all
    m.reset();
    for h in HIST.iter().chain(HISTB.iter()) { h.store(0, Ordering::Relaxed); }
    let a3 = ALLOCS.load(Ordering::Relaxed);
    let b3 = BYTES.load(Ordering::Relaxed);
    for i in 0..16usize {
        let _ = m.forward(9707, i); // token "hello"-ish; any id works for counting
    }
    let da = ALLOCS.load(Ordering::Relaxed) - a3;
    let db = BYTES.load(Ordering::Relaxed) - b3;
    println!("pure decode (forward x16): {} allocs ({:.2}/token), {} bytes ({:.0}/token)", da, da as f64/16.0, db, db as f64/16.0);
    let toks = r.decode_tokens.max(1) as u64;
    println!("decode tokens: {}", r.decode_tokens);
    println!("allocations total: {}  per token: {}", a1 - a0, (a1 - a0) / toks);
    println!("bytes total: {}  per token: {}", b1 - b0, (b1 - b0) / toks);
    for i in 0..33 {
        let c = HIST[i].load(Ordering::Relaxed);
        let by = HISTB[i].load(Ordering::Relaxed);
        if c > 0 { println!("size 2^{:>2} ({}..{}): {:>6} allocs, {:>12} bytes, {:>8} bytes/token", i, 1usize<<i, (1usize<<(i+1))-1, c, by, by / toks); }
    }
}
