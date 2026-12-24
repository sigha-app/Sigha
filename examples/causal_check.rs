//! Is the attention causal? Every position must see only itself and what came before it.

use rutrix::transformer::{Config, Transformer};

fn main() {
    let (d, layers, heads, context) = (16usize, 2usize, 2usize, 16usize);
    let model = Transformer::new(Config { d, layers, heads, context, vocab: 256 }, 99);
    let base: Vec<u8> = (0..context).map(|i| (i * 7 + 3) as u8).collect();
    let full = model.logits(&base);
    let mut worst = 0f32;
    let mut worst_at = 0usize;
    let mut worst_position = 0usize;
    for changed in 0..context - 1 {
        let mut other = base.clone();
        for slot in other.iter_mut().skip(changed + 1).take(context - changed - 1) {
            *slot = slot.wrapping_add(101);
        }
        let moved = model.logits(&other);
        for position in 0..=changed {
            for value in 0..256 {
                let diff = (full[position * 256 + value] - moved[position * 256 + value]).abs();
                if diff > worst {
                    worst = diff;
                    worst_at = changed;
                    worst_position = position;
                }
            }
        }
    }
    println!("changed every token after position p, for every p; the largest change it made to a logit at or before p: {worst:e} (p {worst_at}, position {worst_position})");
    println!("causal: {}", if worst == 0.0 { "yes, bit for bit" } else { "NO" });

    // and the other direction: an earlier token must move the later positions
    let mut other = base.clone();
    other[0] = other[0].wrapping_add(101);
    let moved = model.logits(&other);
    let mut largest = 0f32;
    for value in 0..256 {
        let diff = (full[(context - 1) * 256 + value] - moved[(context - 1) * 256 + value]).abs();
        if diff > largest {
            largest = diff;
        }
    }
    println!("changing the first token moved the last position's logits by up to {largest:e}, so the window is read");
}
