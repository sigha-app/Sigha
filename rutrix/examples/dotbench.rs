use rutrix::q4;
use std::time::Instant;
fn main() {
    // 1024 rows x 4096 cols (2.4 MB: L2/L3 resident) and 11008 x 4096 style rows from one buffer
    let cols = 4096usize;
    let rows = 1024usize;
    let mut s = 12345u64;
    let mut rnd = || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((s >> 33) as f32 / 2147483648.0) - 0.5 };
    let w: Vec<f32> = (0..rows * cols).map(|_| rnd()).collect();
    let x: Vec<f32> = (0..cols).map(|_| rnd()).collect();
    let blocks = q4::quantize(&w);
    let bpr = q4::blocks_per_row(cols);
    let xq = q4::quantize_x(&x);
    for (name, f) in [("int  dot", 0), ("f32  dot", 1)] {
        let mut best = f64::MAX;
        let mut sink = 0.0f32;
        for _ in 0..30 {
            let t = Instant::now();
            for r in 0..rows {
                let b = &blocks[r * bpr..(r + 1) * bpr];
                sink += if f == 0 { q4::dot_q4xq8_avx2(b, &xq) } else { q4::dot_avx2(b, &x) };
            }
            best = best.min(t.elapsed().as_secs_f64());
        }
        println!("{name}: {:.3} ms/matvec  {:.2} GB/s (bytes {}) sink {}", best * 1e3,
            (blocks.len() * std::mem::size_of::<q4::Q4Block>()) as f64 / best / 1e9, std::mem::size_of::<q4::Q4Block>(), sink);
    }
}
