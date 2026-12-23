//! What the bit-plane weights cost on the real model, and whether the packed path computes the
//! same thing. The arithmetic is unchanged by the packing - the planes sum the same inputs - so
//! the number that decides is bytes, and it is measured on the checkpoint rather than argued.

use rutrix::train::lm::Lm;
use rutrix::train::nn::BitLinear;

fn main() {
    let path = std::env::args().nth(1).expect("usage: bitpack <checkpoint>");
    let (m, _a, _s, _t) = Lm::load_full(&path, true).expect("load");

    let mut weights = 0usize;
    let mut f32_bytes = 0usize;
    let mut plane_bytes = 0usize;
    let mut packed_bytes = 0usize;
    let mut max_diff = 0.0f32;
    for b in m.blocks.iter() {
        let mut layers: Vec<&rutrix::train::nn::Linear> = vec![&b.attn.wq, &b.attn.wk, &b.attn.wv, &b.attn.wo];
        for l in b.mlp.layers.iter() {
            layers.push(l);
        }
        for l in layers {
            let n = l.fan_in * l.fan_out;
            weights += n;
            f32_bytes += n * 4 + l.b.len() * 4;
            // four magnitude planes and a sign, one byte each as implemented
            plane_bytes += n * 5 + l.b.len() * 4 + l.fan_out * 4;
            // five bits per weight, packed
            packed_bytes += (n * 5).div_ceil(8) + l.b.len() * 4 + l.fan_out * 4;
            // the plane path against the dequantised sum on a real layer
            let bl = BitLinear::from_linear(l);
            let x: Vec<f32> = (0..l.fan_in).map(|i| ((i * 37 % 101) as f32 - 50.0) * 0.01).collect();
            for (p, q) in bl.forward(&x).iter().zip(bl.forward_ref(&x).iter()) {
                let d = (p - q).abs();
                if d > max_diff {
                    max_diff = d;
                }
            }
        }
    }
    println!("blocks {}, linear weights {}", m.blocks.len(), weights);
    println!(
        "bytes: f32 {} ({:.2} MB) · planes as implemented {} ({:.2} MB, {:.2}x) · packed 5-bit {} ({:.2} MB, {:.3}x)",
        f32_bytes,
        f32_bytes as f64 / 1e6,
        plane_bytes,
        plane_bytes as f64 / 1e6,
        plane_bytes as f64 / f32_bytes as f64,
        packed_bytes,
        packed_bytes as f64 / 1e6,
        packed_bytes as f64 / f32_bytes as f64
    );
    println!("plane path vs dequantised sum on every linear layer: max |delta| {:.3e}", max_diff);
}
