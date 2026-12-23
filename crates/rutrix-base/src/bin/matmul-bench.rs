//! Time `matmul_eis` at the three sizes the engine runs, and count the multiplications.
//!
//! Run it in release: `cargo run --release -p rutrix-base --bin matmul-bench`.

use std::time::Instant;

use rutrix_base::eis::Eis;
use rutrix_base::matmul::matmul_eis;

fn sample(n: usize, seed: i64) -> Vec<Eis> {
    (0..n * n)
        .map(|i| {
            let k = i as i64 + seed;
            Eis::new(k % 13 - 6, (k * 7) % 17 - 8)
        })
        .collect()
}

fn main() {
    println!("{:>5} {:>10} {:>14} {:>12}", "n", "ms", "Mmult/s", "checksum");
    for n in [64usize, 128, 256, 512] {
        let a = sample(n, 0);
        let b = sample(n, 7919);
        // one warm run, so the first number is not the allocator's first number
        let warm = matmul_eis(&a, &b, n);
        if warm.is_none() {
            println!("{n:>5} product did not fit");
            continue;
        }
        let started = Instant::now();
        let out = matmul_eis(&a, &b, n).expect("the same product fits twice");
        let ms = started.elapsed().as_secs_f64() * 1000.0;
        let multiplies = (n as f64).powi(3);
        let checksum: i128 = out.iter().map(|c| i128::from(c.a) + i128::from(c.b)).sum();
        println!(
            "{n:>5} {ms:>10.2} {:>14.1} {checksum:>12}",
            multiplies / (ms / 1000.0) / 1e6
        );
    }
}
