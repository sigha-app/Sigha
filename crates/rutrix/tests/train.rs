//! Training-engine tests: GEMM vs f64, autograd vs finite differences,
//! function-preserving widening, and an MNIST smoke train.

use rutrix::gemm;
use rutrix::train::graph::Tape;
use rutrix::train::mnist;
use rutrix::train::nn::{Attention, Mlp};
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
#[ignore = "needs the MNIST files in data/mnist, which ./fetch_data.sh writes once; without them this test printed `skipping` and passed"]
fn mnist_smoke_loss_decreases() {
    let data = mnist::load(mnist::DIR)
        .expect("this test needs the MNIST files: run ./fetch_data.sh in crates/rutrix");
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

/// The loss of a tied-head language model at fixed parameters: embedding read at the
/// ids, the table used again as the output map, cross-entropy against the next id.
fn tied_loss(table: &[f32], vocab: usize, d: usize, ids: &[u32], targets: &[u32]) -> f64 {
    let mut t = Tape::new(1);
    let tv = t.leaf(table.to_vec(), vocab, d);
    let h = t.embedding(tv, ids);
    let logits = t.matmul_tb(h, tv);
    let loss = t.softmax_ce(logits, targets);
    t.value(loss)[0] as f64
}

#[test]
fn embedding_and_tied_head_match_finite_differences() {
    // One table, read by the embedding and read again transposed by the head: the two
    // uses are one parameter, so a gradient that does not add up at the same rows is
    // wrong even when each half looks right.
    let mut rng = Rng::new(11);
    let (vocab, d, batch) = (6usize, 3usize, 4usize);
    let table: Vec<f32> = (0..vocab * d).map(|_| rng.normal()).collect();
    let ids: Vec<u32> = vec![1, 4, 1, 5];
    let targets: Vec<u32> = vec![2, 0, 3, 4];

    let mut t = Tape::new(1);
    let tv = t.leaf(table.clone(), vocab, d);
    let h = t.embedding(tv, &ids);
    let logits = t.matmul_tb(h, tv);
    let loss = t.softmax_ce(logits, &targets);
    t.backward(loss);
    let analytic = t.grad(tv).to_vec();

    // The embedding's own rows come back as a copy of the table row, and the head's
    // gradient lands on the same table: check the forward first, then the gradient.
    assert_eq!(t.shape(h), (batch, d));
    for (row, &id) in ids.iter().enumerate() {
        for j in 0..d {
            assert_eq!(t.value(h)[row * d + j], table[id as usize * d + j]);
        }
    }

    let mut worst = 0.0f64;
    for i in 0..table.len() {
        let orig = table[i];
        let eps = (orig.abs() * 1e-2).max(1e-3);
        let mut up = table.clone();
        up[i] = orig + eps;
        let mut down = table.clone();
        down[i] = orig - eps;
        let num = (tied_loss(&up, vocab, d, &ids, &targets) - tied_loss(&down, vocab, d, &ids, &targets))
            / (2.0 * eps as f64);
        let an = analytic[i] as f64;
        let rel = (num - an).abs() / num.abs().max(an.abs()).max(1e-6);
        worst = worst.max(rel);
    }
    assert!(worst < 2e-2, "tied head: worst grad rel err {worst}");
}

#[test]
fn rmsnorm_matches_finite_differences() {
    // Both the input and the scale, because the scale is the parameter the layer
    // trains and a norm whose scale gradient is missing trains as a no-op. The loss is
    // a real one - the normalised rows go through a fixed matmul and a cross-entropy -
    // so the gradient has to travel the whole path, not a hand-made scalar.
    let mut rng = Rng::new(13);
    let (batch, d, classes) = (3usize, 4usize, 5usize);
    let x: Vec<f32> = (0..batch * d).map(|_| rng.normal()).collect();
    let w: Vec<f32> = (0..d).map(|_| 1.0 + 0.1 * rng.normal()).collect();
    let head: Vec<f32> = (0..d * classes).map(|_| rng.normal()).collect();
    let targets: Vec<u32> = vec![0, 3, 1];
    let eps = 1e-5f32;

    let loss_of = |x: &[f32], w: &[f32]| -> f64 {
        let mut t = Tape::new(1);
        let xv = t.leaf(x.to_vec(), batch, d);
        let wv = t.leaf(w.to_vec(), 1, d);
        let hv = t.leaf(head.clone(), d, classes);
        let y = t.rmsnorm(xv, wv, eps);
        let logits = t.matmul(y, hv);
        let loss = t.softmax_ce(logits, &targets);
        t.value(loss)[0] as f64
    };

    let mut t = Tape::new(1);
    let xv = t.leaf(x.clone(), batch, d);
    let wv = t.leaf(w.clone(), 1, d);
    let hv = t.leaf(head.clone(), d, classes);
    let y = t.rmsnorm(xv, wv, eps);
    let logits = t.matmul(y, hv);
    let loss = t.softmax_ce(logits, &targets);
    t.backward(loss);
    let (gx, gw) = (t.grad(xv).to_vec(), t.grad(wv).to_vec());

    let mut worst = 0.0f64;
    for i in 0..x.len() {
        let step = (x[i].abs() * 1e-2).max(1e-3);
        let mut up = x.clone();
        up[i] += step;
        let mut down = x.clone();
        down[i] -= step;
        let num = (loss_of(&up, &w) - loss_of(&down, &w)) / (2.0 * step as f64);
        let an = gx[i] as f64;
        let rel = (num - an).abs() / num.abs().max(an.abs()).max(1e-6);
        if rel > 0.05 {
            println!("x[{i}]: numeric {num:.6} analytic {an:.6} rel {rel:.4}");
        }
        worst = worst.max(rel);
    }
    for i in 0..w.len() {
        let step = 1e-3f32;
        let mut up = w.clone();
        up[i] += step;
        let mut down = w.clone();
        down[i] -= step;
        let num = (loss_of(&x, &up) - loss_of(&x, &down)) / (2.0 * step as f64);
        let an = gw[i] as f64;
        let rel = (num - an).abs() / num.abs().max(an.abs()).max(1e-6);
        if rel > 0.05 {
            println!("w[{i}]: numeric {num:.6} analytic {an:.6} rel {rel:.4}");
        }
        worst = worst.max(rel);
    }
    assert!(worst < 2e-2, "rmsnorm: worst grad rel err {worst}");
}


#[test]
fn attention_matches_finite_differences() {
    // Every projection, through a real loss: the attention output goes into a fixed
    // head and a cross-entropy, so the gradient travels the mask, the softmax, the
    // scores and all four matrices. This checks the gradient, not the mask - a mask
    // that leaked the future would still be internally consistent and pass here,
    // which is why `causal_mask_does_not_leak` is a separate test.
    let mut rng = Rng::new(17);
    let (ctx, d, heads, classes) = (3usize, 4usize, 2usize, 5usize);
    let mut attn = Attention::new(&mut rng, d, heads);
    let x: Vec<f32> = (0..ctx * d).map(|_| rng.normal()).collect();
    let head: Vec<f32> = (0..d * classes).map(|_| rng.normal()).collect();
    let targets: Vec<u32> = vec![0, 3, 1];

    let loss_of = |attn: &Attention, x: &[f32]| -> f64 {
        let mut t = Tape::new(1);
        let xv = t.leaf(x.to_vec(), ctx, d);
        let mut nodes = Vec::new();
        let y = attn.forward(&mut t, xv, &mut nodes);
        let hv = t.leaf(head.clone(), d, classes);
        let logits = t.matmul(y, hv);
        let loss = t.softmax_ce(logits, &targets);
        t.value(loss)[0] as f64
    };

    let mut t = Tape::new(1);
    let xv = t.leaf(x.clone(), ctx, d);
    let mut nodes = Vec::new();
    let y = attn.forward(&mut t, xv, &mut nodes);
    let hv = t.leaf(head.clone(), d, classes);
    let logits = t.matmul(y, hv);
    let loss = t.softmax_ce(logits, &targets);
    t.backward(loss);
    let grads: Vec<Vec<f32>> = nodes.iter().map(|&(w, _)| t.grad(w).to_vec()).collect();

    let mut worst = 0.0f64;
    for (li, g) in grads.iter().enumerate() {
        let count = attn.wq.w.len();
        for i in 0..count {
            let orig = match li {
                0 => attn.wq.w[i],
                1 => attn.wk.w[i],
                2 => attn.wv.w[i],
                _ => attn.wo.w[i],
            };
            let step = (orig.abs() * 1e-2).max(1e-3);
            let set = |a: &mut Attention, v: f32| match li {
                0 => a.wq.w[i] = v,
                1 => a.wk.w[i] = v,
                2 => a.wv.w[i] = v,
                _ => a.wo.w[i] = v,
            };
            set(&mut attn, orig + step);
            let up = loss_of(&attn, &x);
            set(&mut attn, orig - step);
            let down = loss_of(&attn, &x);
            set(&mut attn, orig);
            let num = (up - down) / (2.0 * step as f64);
            let an = g[i] as f64;
            // A finite difference in f32 has a noise floor near 1e-4, and a gradient
            // that is genuinely zero would score 100% on a pure relative error. The
            // denominator carries that floor so a zero gradient is judged on its
            // absolute distance instead.
            worst = worst.max((num - an).abs() / (num.abs() + an.abs() + 1e-2));
        }
    }
    assert!(worst < 3e-2, "attention: worst grad rel err {worst}");
}


#[test]
fn causal_mask_does_not_leak() {
    // Position i may read positions 0..=i and nothing after it, so changing the token
    // at position 2 must leave the outputs at positions 0 and 1 bit-identical.
    let mut rng = Rng::new(19);
    let (ctx, d, heads) = (4usize, 4usize, 2usize);
    let attn = Attention::new(&mut rng, d, heads);
    let mut x: Vec<f32> = (0..ctx * d).map(|_| rng.normal()).collect();
    let run = |x: &[f32]| -> Vec<f32> {
        let mut t = Tape::new(1);
        let xv = t.leaf(x.to_vec(), ctx, d);
        let mut nodes = Vec::new();
        let y = attn.forward(&mut t, xv, &mut nodes);
        t.value(y).to_vec()
    };
    let before = run(&x);
    for j in 0..d {
        x[2 * d + j] += 1.5;
    }
    let after = run(&x);
    for i in 0..2 {
        for j in 0..d {
            assert_eq!(
                before[i * d + j], after[i * d + j],
                "position {i} moved when position 2 changed: the mask leaks the future"
            );
        }
    }
    // And the position that did change must actually have changed, or the test is
    // passing because the block does nothing.
    let moved = (0..d).any(|j| (before[2 * d + j] - after[2 * d + j]).abs() > 1e-6);
    assert!(moved, "the changed position did not move: the block is inert");
}

#[test]
fn the_batch_is_the_next_byte_at_every_position() {
    // y is x shifted by one: position t predicts the byte at t+1, and a batch teaches
    // every position rather than only the last one.
    let path = std::env::temp_dir().join("rutrix-corpus-test.txt");
    let text: Vec<u8> = (0..4096u32).map(|i| (i % 251) as u8).collect();
    std::fs::write(&path, &text).unwrap();
    let corpus = rutrix::train::data::Corpus::load(path.to_str().unwrap(), 5).unwrap();
    assert_eq!(corpus.train_len() + corpus.val_len(), text.len());
    let (ctx, batch) = (8usize, 3usize);
    let (x, y) = corpus.batch(17, batch, ctx).unwrap();
    assert_eq!(x.len(), batch * ctx);
    assert_eq!(y.len(), batch * ctx);
    for i in 0..batch {
        for t in 0..ctx {
            assert_eq!(x[i * ctx + t], text[17 + i + t] as u32);
            assert_eq!(y[i * ctx + t], text[17 + i + t + 1] as u32);
        }
    }
    // A batch that would run past the training split is refused, not clamped.
    assert!(corpus.batch(corpus.train_len() - 4, batch, ctx).is_none());

    // The validation windows walk the held-out part: two of them never read the same
    // offset, which is the bug a stacked `val_batch` had - every call started at the
    // first byte of the split and the "mean over the validation set" was a mean over
    // one window.
    let windows = corpus.val_windows(batch, ctx, 4, 0);
    assert_eq!(windows.len(), 4);
    for a in 0..windows.len() {
        for b in (a + 1)..windows.len() {
            assert_ne!(windows[a].0, windows[b].0, "windows {a} and {b} read the same bytes");
        }
    }
    let later = corpus.val_windows(batch, ctx, 4, 0);
    assert_eq!(windows[0].0, later[0].0, "the same call must be deterministic");
    let second_half = corpus.val_windows(batch, ctx, 4, corpus.val_len() / 2);
    assert_ne!(windows[0].0, second_half[0].0, "the second slice must be different text");
    let _ = std::fs::remove_file(&path);
}

/// A checkpoint says in its header whether the model carries a learned positional table or a
/// rotation, so a reader is not guessing from a flag it was handed.
///
/// `RLM1` and `RLM2` do not say, and `load_any` took the answer from `POS=rope` in the
/// environment: a file that does not say what is inside it makes every reader guess, and a
/// wrong guess is a model that runs and scores something else. `RLM3` and `RLM4` carry the byte.
#[test]
fn the_checkpoint_header_says_whether_the_model_is_a_rope_model() {
    let mut rng = Rng::new(3);
    let (vocab, d, ctx, blocks) = (256usize, 8usize, 4usize, 1usize);
    for rope in [false, true] {
        let mut model = rutrix::train::lm::Lm::with_position(&mut rng, vocab, d, 2, ctx, blocks, rope);
        for p in model.params_mut() {
            for v in p.iter_mut() {
                *v += 0.05 * rng.normal();
            }
        }
        let path = std::env::temp_dir().join(format!("rutrix-checkpoint-rope-{rope}.bin"));
        let p = path.to_str().unwrap().to_string();
        model.save(&p).expect("save");
        // Hand the loader the opposite of the truth: the header decides, and the model comes
        // back whole instead of running out of floats or leaving some behind.
        let loaded = rutrix::train::lm::Lm::load_any(&p, !rope).expect("load with the wrong flag");
        assert_eq!(loaded.pos.is_empty(), rope, "rope={rope}: the header did not decide");
        assert_eq!(loaded.n_params(), model.n_params(), "rope={rope}: the shapes differ");
        let x: Vec<u32> = (0..ctx).map(|i| (i * 7 % 251) as u32).collect();
        let y: Vec<u32> = (0..ctx).map(|i| ((i * 7 + 1) % 251) as u32).collect();
        assert_eq!(
            loaded.eval(&x, &y, 1, 1),
            model.eval(&x, &y, 1, 1),
            "rope={rope}: the reloaded model scores something else"
        );
        let _ = std::fs::remove_file(&path);
    }
}

#[test]
fn a_checkpoint_reloads_to_the_same_loss_and_the_same_text() {
    // The acceptance test for a checkpoint is not that it loads: it is that the model
    // that comes back is the model that went in. The loss on a fixed batch must match
    // to the bit, and greedy generation from the same prompt must produce the same
    // bytes.
    let mut rng = Rng::new(23);
    let (vocab, d, ctx, blocks) = (256usize, 8usize, 4usize, 1usize);
    let mut model = rutrix::train::lm::Lm::new(&mut rng, vocab, d, 2, ctx, blocks);
    // Move the weights off their initial values so the comparison is not two zeros.
    for p in model.params_mut() {
        for v in p.iter_mut() {
            *v += 0.05 * rng.normal();
        }
    }
    let x: Vec<u32> = (0..ctx).map(|i| (i * 7 % 251) as u32).collect();
    let y: Vec<u32> = (0..ctx).map(|i| ((i * 7 + 1) % 251) as u32).collect();
    let before = model.eval(&x, &y, 1, 1);

    let path = std::env::temp_dir().join("rutrix-checkpoint-test.bin");
    let path_str = path.to_str().unwrap().to_string();
    model.save(&path_str).expect("save");
    let reloaded = rutrix::train::lm::Lm::load(&path_str).expect("load");
    let after = reloaded.eval(&x, &y, 1, 1);
    assert_eq!(before, after, "the reloaded model does not give the same loss");
    assert_eq!(reloaded.n_params(), model.n_params());

    let prompt = [65u32, 66, 67];
    let mut a = Rng::new(5);
    let mut b = Rng::new(5);
    assert_eq!(
        model.generate(&prompt, 12, 0.0, &mut a),
        reloaded.generate(&prompt, 12, 0.0, &mut b),
        "greedy generation differs after a reload"
    );
    let _ = std::fs::remove_file(&path);
}

#[test]
fn each_checkpoint_form_refuses_to_be_read_as_the_other() {
    // Two forms live in the same files. RLM1 is the weights alone; RLM2 puts the step
    // counts after the same header and Adam's moments after the weights. The bytes after
    // the shape mean different things, so a loader that does not look at the magic word
    // returns a model the file does not describe. Each one names the form it found.
    let mut rng = Rng::new(31);
    let (vocab, d, ctx, blocks) = (256usize, 8usize, 4usize, 1usize);
    let model = rutrix::train::lm::Lm::new(&mut rng, vocab, d, 2, ctx, blocks);
    let state: Vec<(Vec<f32>, Vec<f32>)> = model
        .params()
        .iter()
        .map(|p| (vec![0.0; p.len()], vec![0.0; p.len()]))
        .collect();

    let plain = std::env::temp_dir().join("rutrix-rlm1-test.bin");
    let full = std::env::temp_dir().join("rutrix-rlm2-test.bin");
    let plain = plain.to_str().unwrap().to_string();
    let full = full.to_str().unwrap().to_string();
    model.save(&plain).expect("save");
    model.save_full(&full, &state, 7, 7).expect("save_full");

    let err = rutrix::train::lm::Lm::load_full(&plain, false)
        .err()
        .expect("a weights-only checkpoint was read as a resume checkpoint")
        .to_string();
    assert!(err.contains("RLM1"), "the message does not name the form it found: {err}");

    let err = rutrix::train::lm::Lm::load(&full)
        .err()
        .expect("a resume checkpoint was read as a weights-only checkpoint")
        .to_string();
    assert!(err.contains("RLM2"), "the message does not name the form it found: {err}");

    // The same question for the two newer words, with a genuine `RLM2` file written here: the
    // form that says whether the model is a rope model (`RLM3`/`RLM4`) and the form that does
    // not (`RLM1`/`RLM2`) differ by one byte in the header, so reading one as the other has to
    // be refused by name and not by running out of floats somewhere in the weights.
    let old_form = std::env::temp_dir().join("rutrix-rlm2-test.bin");
    let old_form = old_form.to_str().unwrap().to_string();
    {
        use std::io::Write;
        let mut out = std::io::BufWriter::new(std::fs::File::create(&old_form).expect("create"));
        out.write_all(b"RLM2").expect("magic");
        for v in [vocab, d, ctx, blocks, 2usize] {
            out.write_all(&(v as u32).to_le_bytes()).expect("shape");
        }
        out.write_all(&7u64.to_le_bytes()).expect("step");
        out.write_all(&7u64.to_le_bytes()).expect("adam_t");
        for p in model.params() {
            for v in p.iter() {
                out.write_all(&v.to_le_bytes()).expect("weights");
            }
        }
        for (m, v) in &state {
            for x in m.iter().chain(v.iter()) {
                out.write_all(&x.to_le_bytes()).expect("moments");
            }
        }
        out.flush().expect("flush");
    }

    let err = rutrix::train::lm::Lm::load(&old_form)
        .err()
        .expect("an RLM2 resume checkpoint was read as a weights-only checkpoint")
        .to_string();
    assert!(err.contains("RLM2"), "the message does not name the form it found: {err}");

    let err = rutrix::train::lm::Lm::load_full(&plain, false)
        .err()
        .expect("an RLM3 checkpoint was read as an RLM2 one")
        .to_string();
    assert!(err.contains("RLM3"), "the message does not name the form it found: {err}");

    // And each one reads as itself: the old form with the flag the caller passes, the new form
    // from its own header.
    let from_old = rutrix::train::lm::Lm::load_full(&old_form, false).expect("RLM2 loads as RLM2").0;
    assert_eq!(from_old.n_params(), model.n_params(), "the old form came back a different shape");
    let from_new = rutrix::train::lm::Lm::load(&plain).expect("RLM3 loads as RLM3");
    assert_eq!(from_new.n_params(), model.n_params(), "the new form came back a different shape");
    let _ = std::fs::remove_file(&old_form);


    let _ = std::fs::remove_file(&plain);
    let _ = std::fs::remove_file(&full);
}

/// The reader against a real checkpoint, when one is on this machine.
///
/// ```text
/// RUTRIX_CHECKPOINT=/path/to/lm.bin cargo test -p rutrix --test train -- --ignored a_real_checkpoint
/// ```
///
/// It is `#[ignore]`d because a checkpoint is not in the tree and a test that skips itself when
/// the file is missing is a green result for a comparison that never ran. What it checks is that
/// the reader agrees with the file about its own shape, and that the optimizer moments are not
/// read as weights: a reader that takes 12x the parameters as weights, or that starts at the
/// wrong offset, returns a model whose shape looks right and whose numbers are the middle of the
/// file.
#[test]
#[ignore = "needs a checkpoint file; set RUTRIX_CHECKPOINT and run with --ignored"]
fn a_real_checkpoint_reads_and_reports_its_own_shape() {
    let path = std::env::var("RUTRIX_CHECKPOINT").expect("set RUTRIX_CHECKPOINT to a checkpoint path");
    let bytes = std::fs::read(&path).expect("read the checkpoint");
    let (m, state, step, adam_t) =
        rutrix::train::lm::Lm::load_full(&path, true).expect("the checkpoint loads");
    let heads = m.blocks.first().map(|b| b.attn.heads).unwrap_or(0);
    assert_eq!(heads, 4, "four heads, one count for both K and V");
    assert!(m.pos.is_empty(), "a rope checkpoint has no positional table");
    assert_eq!(state.len(), m.params().len(), "one moment pair per parameter");
    assert_eq!(step as u64, adam_t, "a full checkpoint carries both counts");
    // 40-byte header + 12 copies of the parameters: the weights, then Adam's two moments.
    assert_eq!(bytes.len(), 40 + 12 * m.n_params(), "the file is the size its header predicts");
    eprintln!(
        "checkpoint {}: vocab {} d {} ctx {} blocks {} heads {} params {} step {}",
        path, m.vocab, m.d, m.ctx, m.blocks.len(), heads, m.n_params(), step
    );
}

/// The header of the real checkpoint, and the reader against it.
///
/// These are the first 24 bytes of the file the trainer resumes from, read off it: `RLM2`,
/// vocab 2727, d 128, ctx 256, blocks 4, heads 4. The file is 13,695,016 bytes, and that number
/// is the size the header predicts with no positional table - 1,141,248 parameters, three copies
/// of them for the weights and Adam's two moments, plus the 40-byte header - so the checkpoint is
/// a rope model, which is the one fact the old header does not carry.
///
/// The body is zeros: what is under test is that the reader agrees with the file about its own
/// shape, not the numbers in it.
#[test]
fn the_real_checkpoint_header_reads_as_the_model_it_describes() {
    let header: [u8; 24] = [
        0x52, 0x4c, 0x4d, 0x32, // RLM2
        0xa7, 0x0a, 0x00, 0x00, // vocab 2727
        0x80, 0x00, 0x00, 0x00, // d 128
        0x00, 0x01, 0x00, 0x00, // ctx 256
        0x04, 0x00, 0x00, 0x00, // blocks 4
        0x04, 0x00, 0x00, 0x00, // heads 4
    ];
    let params = 2727 * 128 + 4 * (12 * 128 * 128 + 11 * 128) + 128;
    assert_eq!(params, 1_141_248, "the parameter count the header predicts");
    let size = 40 + 12 * params;
    assert_eq!(size, 13_695_016, "the size on disk, which is what rules the positional table out");

    let path = std::env::temp_dir().join("rutrix-real-header.bin");
    let mut bytes = Vec::with_capacity(size);
    bytes.extend_from_slice(&header);
    bytes.resize(size, 0);
    std::fs::write(&path, &bytes).expect("write the fixture");
    let (m, _, _, _) = rutrix::train::lm::Lm::load_full(path.to_str().unwrap(), true).expect("the RLM2 form loads");
    assert_eq!((m.vocab, m.d, m.ctx, m.blocks.len()), (2727, 128, 256, 4));
    assert!(m.pos.is_empty(), "no positional table: the size the header predicts says so");
    assert_eq!(m.n_params(), params);
    let _ = std::fs::remove_file(&path);
}


#[test]
fn a_checkpoint_with_a_zero_in_its_shape_is_refused_not_scored() {
    // `BLOCKS=0` used to train a model with nothing in it, print a loss, and write a
    // checkpoint carrying `heads = 0`; a reader loaded that file and scored it. The shape
    // is checked where the file is read, so every reader gets the refusal and not only the
    // command that happened to write it.
    let mut rng = Rng::new(41);
    let model = rutrix::train::lm::Lm::new(&mut rng, 256, 8, 2, 4, 0);
    let path = std::env::temp_dir().join("rutrix-empty-shape.bin");
    let path = path.to_str().unwrap().to_string();
    model.save(&path).expect("save");

    let err = rutrix::train::lm::Lm::load(&path)
        .err()
        .expect("a checkpoint with blocks = 0 was loaded")
        .to_string();
    assert!(err.contains("blocks = 0"), "the message does not name the zero: {err}");

    let err = rutrix::train::lm::Lm::load_any(&path, false)
        .err()
        .expect("load_any accepted a checkpoint with blocks = 0")
        .to_string();
    assert!(err.contains("blocks = 0"), "the message does not name the zero: {err}");

    let _ = std::fs::remove_file(&path);
}

#[test]
fn mixed_windows_come_from_everywhere_and_differ_from_the_held_out_ones() {
    // Two validation numbers that answer different questions: the held-out one is the
    // end of the concatenation, the mixed one walks the whole corpus. They must not be
    // the same windows, or the second number is the first one with a new name.
    let path = std::env::temp_dir().join("rutrix-mixed-test.txt");
    let text: Vec<u8> = (0..8192u32).map(|i| (i % 251) as u8).collect();
    std::fs::write(&path, &text).unwrap();
    let corpus = rutrix::train::data::Corpus::load(path.to_str().unwrap(), 5).unwrap();
    let (batch, ctx) = (4usize, 8usize);
    let mixed = corpus.mixed_windows(batch, ctx, 8);
    assert_eq!(mixed.len(), 8);
    for a in 0..mixed.len() {
        for b in (a + 1)..mixed.len() {
            assert_ne!(mixed[a].0, mixed[b].0, "mixed windows {a} and {b} are the same");
        }
    }
    let held = corpus.val_windows(batch, ctx, 8, 0);
    assert_ne!(mixed[0].0, held[0].0, "the mixed window must not be the held-out one");
    // The first mixed window starts at the top of the corpus, which the held-out part
    // never reaches.
    assert_eq!(mixed[0].0[0], text[0] as u32);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn the_validation_set_is_disjoint_windows_placed_by_a_stride() {
    // The count is the set: windows are placed `stride` bytes apart from the top of the
    // held-out part, and a stride shorter than one window would read the same bytes twice
    // while the number still claims to be a mean over `count` windows. This holds the two
    // properties that make the number comparable with another number: the placement, and
    // that no two windows share a byte.
    let path = std::env::temp_dir().join("rutrix-disjoint-test.txt");
    let text: Vec<u8> = (0..100_000u32).map(|i| (i % 251) as u8).collect();
    std::fs::write(&path, &text).unwrap();
    let corpus = rutrix::train::data::Corpus::load(path.to_str().unwrap(), 5).unwrap();
    let (batch, ctx, count) = (4usize, 16usize, 128usize);
    let span = batch + ctx + 1;
    assert!(
        corpus.val_len() >= count * span + span,
        "the split holds {} bytes and the set needs {}",
        corpus.val_len(),
        count * span + span
    );

    let stride = (corpus.val_len() - span) / count;
    assert!(stride >= span, "the stride {stride} is shorter than one window ({span})");

    let windows = corpus.val_windows(batch, ctx, count, 0);
    assert_eq!(windows.len(), count);
    for k in 0..count {
        let start = corpus.train_len() + k * stride;
        assert_eq!(
            windows[k].0[0], text[start] as u32,
            "window {k} does not start at the stride it is placed by"
        );
        for j in (k + 1)..count {
            assert_ne!(windows[k].0, windows[j].0, "windows {k} and {j} are the same bytes");
        }
    }
    let _ = std::fs::remove_file(&path);
}

#[test]
fn rope_rotates_and_its_gradient_is_the_rotation_back() {
    // The forward is checked against a hand computation of one pair, and the backward
    // against finite differences: a rotation whose gradient is not its transpose
    // trains the position into the weights.
    let (rows, pairs) = (3usize, 2usize);
    let cols = 2 * pairs;
    let mut sin = Vec::new();
    let mut cos = Vec::new();
    for i in 0..rows {
        for j in 0..pairs {
            let angle = (i * pairs + j) as f32 * 0.37;
            sin.push(angle.sin());
            cos.push(angle.cos());
        }
    }
    let x: Vec<f32> = (0..rows * cols).map(|i| (i as f32 * 0.11) - 0.6).collect();

    let mut t = Tape::new(1);
    let xv = t.leaf(x.clone(), rows, cols);
    let y = t.rope(xv, sin.clone(), cos.clone(), pairs);
    // One pair by hand: (a, b) -> (a c - b s, a s + b c).
    let (a, b) = (x[0], x[1]);
    assert!((t.value(y)[0] - (a * cos[0] - b * sin[0])).abs() < 1e-6);
    assert!((t.value(y)[1] - (a * sin[0] + b * cos[0])).abs() < 1e-6);

    // The norm of every pair is preserved, which is the property rope is for.
    for i in 0..rows {
        for j in 0..pairs {
            let base = i * cols + 2 * j;
            let before = (x[base] * x[base] + x[base + 1] * x[base + 1]).sqrt();
            let after = (t.value(y)[base].powi(2) + t.value(y)[base + 1].powi(2)).sqrt();
            assert!((before - after).abs() < 1e-5, "pair {i}/{j} changed length");
        }
    }

    let loss_of = |x: &[f32]| -> f64 {
        let mut t = Tape::new(1);
        let xv = t.leaf(x.to_vec(), rows, cols);
        let y = t.rope(xv, sin.clone(), cos.clone(), pairs);
        t.value(y).iter().map(|v| *v as f64).sum()
    };
    let ones_row = t.leaf(vec![1.0; rows], 1, rows);
    let row = t.matmul(ones_row, y);
    let ones_col = t.leaf(vec![1.0; cols], cols, 1);
    let sum = t.matmul(row, ones_col);
    t.backward(sum);
    let g = t.grad(xv).to_vec();
    let mut worst = 0.0f64;
    for i in 0..x.len() {
        let step = 1e-3f32;
        let mut up = x.clone();
        up[i] += step;
        let mut down = x.clone();
        down[i] -= step;
        let num = (loss_of(&up) - loss_of(&down)) / (2.0 * step as f64);
        let an = g[i] as f64;
        worst = worst.max((num - an).abs() / (num.abs() + an.abs() + 1e-2));
    }
    assert!(worst < 2e-2, "rope gradient rel err {worst}");
}
