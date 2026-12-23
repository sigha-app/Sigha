//! The determinant of each linear layer, as a measure of how much the layer stretches its space.
//! It is a measure, not a representation: the question is whether it moves with the loss, and a
//! number that never moves is a reading, not a signal.
//!
//! Square matrices get their determinant. A rectangular layer gets the pseudo-determinant, the
//! square root of det(W^T W), which is the product of its singular values.

use rutrix::train::lm::Lm;

/// Determinant by LU with partial pivoting.
fn det(a: &mut Vec<Vec<f64>>) -> f64 {
    let n = a.len();
    let mut d = 1.0f64;
    for i in 0..n {
        let mut p = i;
        for r in i..n {
            if a[r][i].abs() > a[p][i].abs() {
                p = r;
            }
        }
        if a[p][i].abs() < 1e-12 {
            return 0.0;
        }
        if p != i {
            a.swap(p, i);
            d = -d;
        }
        d *= a[i][i];
        for r in (i + 1)..n {
            let f = a[r][i] / a[i][i];
            for c in i..n {
                a[r][c] -= f * a[i][c];
            }
        }
    }
    d
}

/// The pseudo-determinant of a fan_in x fan_out weight matrix.
fn pseudo_det(w: &[f32], fan_in: usize, fan_out: usize) -> f64 {
    let (n, m) = (fan_in, fan_out);
    let k = n.min(m);
    // Gram matrix of the smaller side: W^T W (k x k) when m < n, W W^T otherwise
    let mut g = vec![vec![0.0f64; k]; k];
    for i in 0..k {
        for j in 0..k {
            let mut s = 0.0f64;
            for r in 0..n.max(m) {
                let (a, b) = if m >= n { (w[i * m + r], w[j * m + r]) } else { (w[r * m + i], w[r * m + j]) };
                if m >= n && r >= m {
                    continue;
                }
                if m < n && r >= n {
                    continue;
                }
                s += a as f64 * b as f64;
            }
            g[i][j] = s;
        }
    }
    det(&mut g).abs().sqrt()
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: det <checkpoint>");
    let (m, _a, _s, _t) = Lm::load_full(&path, true).expect("load");
    println!("checkpoint {} blocks {} d {}", path, m.blocks.len(), m.d);
    for (bi, b) in m.blocks.iter().enumerate() {
        for (name, l) in [("wq", &b.attn.wq), ("wk", &b.attn.wk), ("wv", &b.attn.wv), ("wo", &b.attn.wo)] {
            println!("block {bi} {name}: |det| {:.6e} ({}x{})", pseudo_det(&l.w, l.fan_in, l.fan_out), l.fan_in, l.fan_out);
        }
        for (li, l) in b.mlp.layers.iter().enumerate() {
            println!("block {bi} mlp{li}: pseudo-det {:.6e} ({}x{})", pseudo_det(&l.w, l.fan_in, l.fan_out), l.fan_in, l.fan_out);
        }
    }
}
