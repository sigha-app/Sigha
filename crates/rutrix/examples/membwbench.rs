//! Single-thread streaming read ceiling for the buffer sizes the decode actually streams.
//! `cargo run --release --example membwbench` — prints median GB/s for 144.6 MB (the Q8 head)
//! and 400 MB (a full token's weights), one thread, buffers far larger than the 32 MB L3.
use rutrix::membw::{bench_read, make_buf};
use rutrix::pool::Pool;

fn main() {
    let pool = Pool::new(1);
    for mb in [144.6f64, 400.0] {
        let words = (mb * 1e6 / 8.0) as usize;
        let buf = make_buf(words);
        let g = bench_read(&pool, &buf, 5);
        println!("read {:>6.1} MB: {:.2} GB/s (1 thread, median of 5)", words as f64 * 8.0 / 1e6, g);
    }
}
