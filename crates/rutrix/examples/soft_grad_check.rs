//! The soft-target gradient, checked against a difference of the loss itself.

use rutrix::transformer::{Config, Transformer};

fn main() {
    let d = 8usize;
    let layers = 1usize;
    let heads = 2usize;
    let context = 4usize;
    let mut model = Transformer::new(Config { d, layers, heads, context, vocab: 256 }, 7);
    let tokens = [3u8, 9, 200, 17];
    // a teacher: a distribution over the 256 bytes, not one byte
    let mut soft = vec![0f32; 256];
    let mut seed = 12345u64;
    let mut total = 0f32;
    for value in soft.iter_mut() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *value = ((seed >> 33) as f32 / (1u64 << 31) as f32).powi(3);
        total += *value;
    }
    for value in soft.iter_mut() {
        *value /= total;
    }

    let (_, grad) = model.loss_and_grad_soft(&tokens, &soft);
    let eps = 1e-2f32;
    fn get(model: &Transformer, name: &str, slot: usize) -> f32 {
        match name {
            "embed" => model.embed[slot],
            "wq" => model.layers[0].wq[slot],
            "w1" => model.layers[0].w1[slot],
            "w2" => model.layers[0].w2[slot],
            _ => model.layers[0].norm1[slot],
        }
    }
    fn set(model: &mut Transformer, name: &str, slot: usize, value: f32) {
        match name {
            "embed" => model.embed[slot] = value,
            "wq" => model.layers[0].wq[slot] = value,
            "w1" => model.layers[0].w1[slot] = value,
            "w2" => model.layers[0].w2[slot] = value,
            _ => model.layers[0].norm1[slot] = value,
        }
    }
    let mut worst = 0f32;
    let mut worst_name = String::new();
    for (name, slot) in [("embed", 5usize), ("embed", 100), ("wq", 3), ("w1", 11), ("w2", 2), ("norm1", 6)] {
        let analytic = match name {
            "embed" => grad.embed[slot],
            "wq" => grad.layers[0].wq[slot],
            "w1" => grad.layers[0].w1[slot],
            "w2" => grad.layers[0].w2[slot],
            _ => grad.layers[0].norm1[slot],
        };
        let was = get(&model, name, slot);
        set(&mut model, name, slot, was + eps);
        let up = model.loss_and_grad_soft(&tokens, &soft).0;
        set(&mut model, name, slot, was - eps);
        let down = model.loss_and_grad_soft(&tokens, &soft).0;
        set(&mut model, name, slot, was);
        let numeric = (up - down) / (2.0 * eps);
        let gap = (numeric - analytic).abs();
        if gap > worst {
            worst = gap;
            worst_name = format!("{name}[{slot}]");
        }
        println!("{name}[{slot}]: analytic {analytic:+.6}, numeric {numeric:+.6}, difference {gap:.2e}");
    }
    println!("largest difference {worst:.2e} at {worst_name}");
    println!("the soft gradient agrees: {}", if worst < 1e-2 { "yes" } else { "NO" });
}
