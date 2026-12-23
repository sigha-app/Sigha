//! Time `matmul_eis` and `matmul_eis_tiled` at block 64 and 128.
//!
//! Run it in release: `cargo run --release -p rutrix-base --bin matmul-bench`.

use std::time::Instant;

use rutrix_base::eis::Eis;
use rutrix_base::matmul::{matmul_eis, matmul_eis_tiled};

fn sample(n: usize, seed: i64) -> Vec<Eis> {
    (0..n * n)
        .map(|i| {
            let k = i as i64 + seed;
            Eis::new(k % 13 - 6, (k * 7) % 17 - 8)
        })
        .collect()
}

/// Milliseconds for one product, after one warm run.
fn time(mut run: impl FnMut(&[Eis], &[Eis]) -> Option<Vec<Eis>>, a: &[Eis], b: &[Eis]) -> Option<f64> {
    run(a, b)?;
    let started = Instant::now();
    run(a, b)?;
    Some(started.elapsed().as_secs_f64() * 1000.0)
}

fn main() {
    println!(
        "{:>5} {:>10} {:>10} {:>10} {:>10} {:>10}",
        "n", "plain", "tile64", "tile128", "best", "vs plain"
    );
    for n in [64usize, 128, 256, 512, 1024] {
        let a = sample(n, 0);
        let b = sample(n, 7919);
        let multiplies = (n as f64).powi(3) / 1e6;
        let rate = |ms: f64| multiplies / (ms / 1000.0);
        let plain = time(|x, y| matmul_eis(x, y, n), &a, &b);
        let t64 = time(|x, y| matmul_eis_tiled(x, y, n, 64), &a, &b);
        let t128 = time(|x, y| matmul_eis_tiled(x, y, n, 128), &a, &b);
        let (Some(p), Some(a64), Some(a128)) = (plain, t64, t128) else {
            println!("{n:>5} product did not fit");
            continue;
        };
        let best = p.min(a64).min(a128);
        let name = if best == p { "plain" } else if best == a64 { "tile64" } else { "tile128" };
        println!(
            "{n:>5} {:>10.1} {:>10.1} {:>10.1} {:>10} {:>9.2}x",
            rate(p),
            rate(a64),
            rate(a128),
            name,
            rate(best) / rate(p)
        );
    }
    println!("(Mmult/s, higher is better; `best` names the fastest of the three)");
}
