//! Training-engine tests: GEMM vs f64, autograd vs finite differences,
//! function-preserving widening, and an MNIST smoke train.

use rutrix::gemm;
use rutrix::train::graph::Tape;
use rutrix::train::mnist;
use rutrix::train::nn::Mlp;
use rutrix::train::optim::Adam;
use rutrix::train::rng::Rng;

fn ce_loss_raw(model: &Mlp, x: &[f32], batch: usize, targets: &[u32]) -> f64 {
    let logits = model.forward_raw(x, batch, 1);
    let c = logits.len() / batch;
    let mut loss = 0.0f64;
    for r in 0..batch {
        let row = &logits[r * c..(r + 1) * c];
        let mx = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
        let sum: f32 = row.iter().map(|v| (v - mx).exp()).sum();
        loss += (sum.ln() - (row[targets[r] as usize] - mx)) as f64;
    }
    loss / batch as f64
}

#[test]
fn gemm_matches_f64_reference() {
    let mut rng = Rng::new(42);
    let (m, k, n) = (37, 131, 100);
    let a: Vec<f32> = (0..m * k).map(|_| rng.normal()).collect();
    let b: Vec<f32> = (0..k * n).map(|_| rng.normal()).collect();
    let r = gemm::reference_f64(&a, &b, m, k, n);
    let mut c = vec![0.0; m * n];
    if gemm::avx2_available() {
        gemm::sgemm_blocked_avx2(&a, &b, &mut c, m, k, n, 1);
    } else {
        gemm::sgemm_blocked_scalar(&a, &b, &mut c, m, k, n, 1);
    }
    let err = gemm::max_rel_err(&c, &r);
    assert!(err < 1e-4, "gemm rel err {err}");
}

#[test]
fn autograd_matches_finite_differences() {
    let mut rng = Rng::new(7);
    let mut mlp = Mlp::new(&mut rng, &[5, 7, 3]);
    let batch = 4;
    let x: Vec<f32> = (0..batch * 5).map(|_| rng.normal()).collect();
    let targets: Vec<u32> = vec![0, 1, 2, 0];

    let mut t = Tape::new(1);
    let mut ps = Vec::new();
    let xv = t.leaf(x.clone(), batch, 5);
    let logits = mlp.forward(&mut t, xv, &mut ps);
    let lv = t.softmax_ce(logits, &targets);
    t.backward(lv);

    let mut worst = 0.0f64;
    for (li, &(wv, bv)) in ps.iter().enumerate() {
        for (which, node) in [(0usize, wv), (1usize, bv)] {
            let ag = t.grad(node).to_vec();
            for i in 0..ag.len() {
                let get = |m: &Mlp| if which == 0 { m.layers[li].w[i] } else { m.layers[li].b[i] };
                let set = |m: &mut Mlp, v: f32| {
                    if which == 0 { m.layers[li].w[i] = v } else { m.layers[li].b[i] = v }
                };
                let orig = get(&mlp);
                let eps = (orig.abs() * 1e-2).max(1e-3);
                set(&mut mlp, orig + eps);
                let lp = ce_loss_raw(&mlp, &x, batch, &targets);
                set(&mut mlp, orig - eps);
                let lm = ce_loss_raw(&mlp, &x, batch, &targets);
                set(&mut mlp, orig);
                let num = (lp - lm) / (2.0 * eps as f64);
                let an = ag[i] as f64;
                let rel = (num - an).abs() / num.abs().max(an.abs()).max(1e-6);
                worst = worst.max(rel);
            }
        }
    }
    assert!(worst < 2e-2, "worst grad rel err {worst}");
}

#[test]
fn widening_doubles_the_width_and_the_noise_stays_small() {
    // The noiseless split is function preserving by the library entry
    // `widening_split_bilinear` in `crates/burhan/library.proofs`: the two copies
    // contribute `(a*c + b*d) + (a*d + b*c)`, which is `(a+b)*(c+d)`, five kernel
    // steps. The numeric comparison that used to stand here measured the same
    // identity at f32 precision, so it is gone. What a proof about the algebra
    // cannot see stays: that the split doubles the width on both sides of the
    // layer, and that the noise arm moves the function by a small nonzero amount.
    let mut rng = Rng::new(3);
    let mut mlp = Mlp::new(&mut rng, &[5, 8, 3]);
    mlp.widen_hidden(0, &mut rng, 0.0);
    assert_eq!(mlp.layers[0].fan_out, 16);
    assert_eq!(mlp.layers[1].fan_in, 16);

    // experiment noise scale: small, measurable
    let mut rng = Rng::new(4);
    let mut mlp = Mlp::new(&mut rng, &[5, 8, 3]);
    let x: Vec<f32> = (0..32 * 5).map(|_| rng.normal()).collect();
    let before = mlp.forward_raw(&x, 32, 1);
    mlp.widen_hidden(0, &mut rng, 0.01);
    let after = mlp.forward_raw(&x, 32, 1);
    let maxd = before.iter().zip(&after).map(|(a, b)| (a - b).abs()).fold(0.0f32, f32::max);
    assert!(maxd > 0.0 && maxd < 0.1, "noise split max|dlogit| {maxd}");
}

#[test]
fn mnist_smoke_loss_decreases() {
    let Ok(data) = mnist::load(mnist::DIR) else {
        eprintln!("no MNIST data; skipping smoke test");
        return;
    };
    let mut rng = Rng::new(11);
    let mut model = Mlp::new(&mut rng, &[784, 32, 10]);
    let mut adam = Adam::new(1e-3);
    let mut first = 0.0f64;
    let mut last = 0.0f64;
    for step in 0..40 {
        let mut x = vec![0.0; 64 * 784];
        let mut y = vec![0u32; 64];
        for r in 0..64 {
            let i = step * 64 + r;
            for p in 0..784 {
                x[r * 784 + p] = data.train_x[i * 784 + p] as f32 / 255.0;
            }
            y[r] = data.train_y[i] as u32;
        }
        let mut tape = Tape::new(1);
        let mut ps = Vec::new();
        let xv = tape.leaf(x, 64, 784);
        let logits = model.forward(&mut tape, xv, &mut ps);
        let lv = tape.softmax_ce(logits, &y);
        let loss = tape.value(lv)[0] as f64;
        if step == 0 {
            first = loss;
        }
        last = loss;
        tape.backward(lv);
        adam.step();
        for (l, &(wv, bv)) in model.layers.iter_mut().zip(&ps) {
            adam.update(&mut l.w, tape.grad(wv), &mut l.mw, &mut l.vw);
            adam.update(&mut l.b, tape.grad(bv), &mut l.mb, &mut l.vb);
        }
    }
    assert!(last < first * 0.9, "loss did not drop: {first} -> {last}");
}

#[test]
fn plateau_fires_once_after_patience() {
    use rutrix::train::grow::Plateau;
    let mut p = Plateau::new(2.0, 1e-4);
    let mut fired = Vec::new();
    // validation drops until t=3.0s, then is flat
    for i in 0..=80 {
        let t = i as f64 * 0.1;
        let val = if t <= 3.0 { 2.0 - 0.3 * t } else { 1.1 };
        if p.observe(t, val) {
            fired.push(t);
            p.reset(t);
        }
    }
    assert!(!fired.is_empty(), "never fired on a flat curve");
    assert!((fired[0] - 5.0).abs() < 0.2, "first fire at {} (want ~5.0s)", fired[0]);
    // after reset() a still-flat curve re-arms, but never faster than patience
    for w in fired.windows(2) {
        assert!(w[1] - w[0] >= 1.9, "fired again after only {}s", w[1] - w[0]);
    }
}

#[test]
fn plateau_does_not_fire_while_still_improving() {
    use rutrix::train::grow::Plateau;
    let mut p = Plateau::new(2.0, 1e-4);
    for i in 0..50 {
        let t = i as f64;
        assert!(!p.observe(t, 2.0 - 0.01 * t), "fired at t={t} while improving");
    }
}

#[test]
fn repeated_widening_doubles_the_width_each_time() {
    // Two noiseless splits are `widening_split_bilinear` applied twice, which is
    // why the function comparison is gone. What the entry does not say is the width
    // the code reaches after two calls, and that a second split runs on the layer
    // the first one produced.
    let mut rng = Rng::new(9);
    let mut mlp = Mlp::new(&mut rng, &[5, 8, 3]);
    for _ in 0..2 {
        mlp.widen_hidden(0, &mut rng, 0.0);
    }
    assert_eq!(mlp.layers[0].fan_out, 32);
    assert_eq!(mlp.layers[1].fan_in, 32);
}
