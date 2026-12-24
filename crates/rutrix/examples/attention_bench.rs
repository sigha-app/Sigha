//! One head of attention on the same context: the compression, and the writing.

use rutrix::attention::{Adam, Attention};

const WIDTH: usize = 32;
const LENGTH: usize = 200;

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let steps: usize = std::env::args().nth(1).and_then(|v| v.parse().ok()).unwrap_or(4000);
    let d: usize = std::env::args().nth(2).and_then(|v| v.parse().ok()).unwrap_or(16);
    let mut model = Attention::new(d, 7);
    let mut adam = Adam::default();
    let mut seed = 12345u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize
    };
    let started = std::time::Instant::now();
    let mut batch: Vec<(&[u8], u8)> = Vec::with_capacity(16);
    for step in 0..steps {
        batch.clear();
        for _ in 0..16 {
            let at = next() % (train.len() - WIDTH - 1);
            batch.push((&train[at..at + WIDTH], train[at + WIDTH]));
        }
        let mut loss = 0f32;
        for (context, target) in &batch {
            loss += model.loss_and_grad(context, *target).0;
        }
        model.step(&batch, 0.01, &mut adam);
        if step % 1000 == 0 {
            println!("step {step}: loss {:.3}, {:.1} s", loss / batch.len() as f32, started.elapsed().as_secs_f64());
        }
    }
    println!("trained {steps} steps in {:.1} s, {} parameters, d {d}", started.elapsed().as_secs_f64(), model.parameters());

    let mut right = 0usize;
    let total = test.len().saturating_sub(WIDTH);
    for start in 0..total {
        if model.predict(&test[start..start + WIDTH]) == test[start + WIDTH] {
            right += 1;
        }
    }
    println!("held-out: {right}/{total} = {:.2}%", 100.0 * right as f64 / total as f64);
    let mut best = f64::INFINITY;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        let mut acc = 0u64;
        for start in 0..total {
            acc = acc.wrapping_add(u64::from(model.predict(&test[start..start + WIDTH])));
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / total as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    println!("{best:.0} cycles a byte");

    for (label, seed) in [
        ("modern standard arabic", "أعلنت وزارة التربية والتعليم نتائج"),
        ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
        ("from the corpus", "بسم الله الرحمن الرحيم"),
    ] {
        let bytes = seed.as_bytes();
        let start = bytes.len().saturating_sub(WIDTH);
        let mut window: Vec<u8> = bytes[start..].to_vec();
        let mut out = Vec::with_capacity(LENGTH);
        for _ in 0..LENGTH {
            let byte = model.predict(&window);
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
