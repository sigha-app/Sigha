//! Attention over the table's cells: the compression, the scan, and the writing.

use rutrix::cell_attention::{Adam, Cells};
use rutrix::pattern::{Pass, Table};

const WIDTH: usize = 32;
const LENGTH: usize = 200;

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let k: usize = std::env::args().nth(1).and_then(|v| v.parse().ok()).unwrap_or(32);
    let d: usize = std::env::args().nth(2).and_then(|v| v.parse().ok()).unwrap_or(8);
    let steps: usize = std::env::args().nth(3).and_then(|v| v.parse().ok()).unwrap_or(20000);
    let pass = Pass::binary(3);
    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect()
    };
    let pairs: Vec<(u64, u8)> = (0..train.len().saturating_sub(WIDTH))
        .map(|start| (pass.pattern(&tokens(&train, start)), train[start + WIDTH]))
        .collect();
    let table = Table::build(pairs.clone());
    println!("{} cells", table.len());
    let mut model = Cells::from_table(&table, d, 7);
    let mut state = Adam::default();
    let mut seed = 12345u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize
    };
    let started = std::time::Instant::now();
    for step in 0..steps {
        let at = next() % pairs.len();
        let (key, target) = pairs[at];
        model.train(key, target, k, 0.05, &mut state);
        if step % 5000 == 0 {
            println!("step {step}, {:.1} s", started.elapsed().as_secs_f64());
        }
    }
    println!("trained {steps} steps in {:.1} s, {} parameters, d {d}, k {k}", started.elapsed().as_secs_f64(), model.parameters());

    let mut right = 0usize;
    let mut examined = 0usize;
    let total = test.len().saturating_sub(WIDTH);
    for start in 0..total {
        let key = pass.pattern(&tokens(&test, start));
        let (byte, picked) = model.forward(key, k);
        examined += picked.len();
        if byte == test[start + WIDTH] {
            right += 1;
        }
    }
    println!("held-out: {right}/{total} = {:.2}%, {:.1} cells examined a byte", 100.0 * right as f64 / total as f64, examined as f64 / total as f64);
    let mut best = f64::INFINITY;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        let mut acc = 0u64;
        for start in 0..total {
            acc = acc.wrapping_add(u64::from(model.predict(pass.pattern(&tokens(&test, start)), k)));
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / total as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    println!("{best:.0} cycles a byte");

    for (label, seed) in [
        ("modern standard arabic", "أعلنت وزارة التربية والتعليم نتائج"),
        ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
    ] {
        let bytes = seed.as_bytes();
        let start = bytes.len().saturating_sub(WIDTH);
        let mut window: Vec<u8> = bytes[start..].to_vec();
        let mut out = Vec::with_capacity(LENGTH);
        for _ in 0..LENGTH {
            let tokens: Vec<u32> = window.iter().map(|b| u32::from(*b)).collect();
            let byte = model.predict(pass.pattern(&tokens), k);
            out.push(byte);
            window.push(byte);
            window.remove(0);
        }
        let mut arabic = 0usize;
        let mut broken = 0usize;
        for chunk in out.utf8_chunks() {
            arabic += chunk.valid().chars().filter(|c| ('\u{0600}'..='\u{06ff}').contains(c)).count();
            broken += chunk.invalid().len();
        }
        println!("--- {label}: arabic {arabic}, broken {broken}");
        println!("{}", String::from_utf8_lossy(&out));
    }
}
