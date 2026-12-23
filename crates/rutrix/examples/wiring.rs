//! The same weights under different wiring: is the shape a source of function, or a rearrangement?
//!
//! Four blocks, the same weights, three orders. Nothing is trained: the question is whether two
//! shapes compute different functions at all. If the logits barely move, the shape adds nothing
//! and the only gain would be cost - which is not what the shape is for.

use rutrix::train::lm::Lm;

fn logits_of(m: &Lm, ids: &[u32]) -> Vec<Vec<f32>> {
    (0..ids.len()).map(|p| m.logits_at(&ids[..=p], p)).collect()
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: wiring <checkpoint>");
    let load = |order: &[usize]| -> Lm {
        let (mut m, _a, _s, _t) = Lm::load_full(&path, true).expect("load");
        let mut blocks = std::mem::take(&mut m.blocks);
        let n = blocks.len();
        // the order is a permutation of the blocks that exist; anything out of range is the
        // identity, so a checkpoint with fewer blocks still runs
        let idx: Vec<usize> = order.iter().copied().filter(|i| *i < n).collect();
        if idx.len() == n {
            let taken: Vec<_> = idx.iter().map(|&i| std::mem::replace(&mut blocks[i], rutrix::train::lm::Block {
                attn: rutrix::train::nn::Attention::new(&mut rutrix::train::rng::Rng::new(1), 8, 1),
                norm1: Vec::new(),
                mlp: rutrix::train::nn::Mlp::new(&mut rutrix::train::rng::Rng::new(2), &[8, 8]),
                norm2: Vec::new(),
            })).collect();
            m.blocks = taken;
        } else {
            m.blocks = blocks;
        }
        m
    };

    let a = load(&[0, 1, 2, 3]);
    let b = load(&[0, 2, 1, 3]);
    let c = load(&[3, 2, 1, 0]);

    let ids: Vec<u32> = (0..24u32).map(|i| (i * 131 + 7) % a.vocab as u32).collect();
    let la = logits_of(&a, &ids);
    let lb = logits_of(&b, &ids);
    let lc = logits_of(&c, &ids);

    let diff = |x: &Vec<Vec<f32>>, y: &Vec<Vec<f32>>| -> (f32, f32) {
        let mut max = 0.0f32;
        let mut sum = 0.0f64;
        let mut n = 0usize;
        for (u, v) in x.iter().zip(y.iter()) {
            for (p, q) in u.iter().zip(v.iter()) {
                let d = (p - q).abs();
                if d > max {
                    max = d;
                }
                sum += d as f64;
                n += 1;
            }
        }
        (max, (sum / n.max(1) as f64) as f32)
    };
    let scale = la.iter().flatten().map(|x| x.abs() as f64).sum::<f64>() / la.iter().flatten().count().max(1) as f64;
    println!("logit scale (mean |logit|) {:.4}", scale);
    for (name, x, y) in [("sequential vs swap(1,2)", &la, &lb), ("sequential vs mirror", &la, &lc), ("swap vs mirror", &lb, &lc)] {
        let (max, mean) = diff(x, y);
        println!(
            "{name}: max |delta logit| {:.4} ({:.1}% of the scale), mean |delta| {:.4}",
            max,
            100.0 * max as f64 / scale.max(1e-9),
            mean
        );
    }
}
