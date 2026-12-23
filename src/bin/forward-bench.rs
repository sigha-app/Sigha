//! Where a forward pass spends its time, stage by stage, on this tree.
//!
//! The stages are timed on a copy of `Model::forward` and the copy is checked against the
//! real one before a number is printed: a breakdown of a pass that is not the pass is a
//! table about nothing.
//!
//! Run it in release: `cargo run --release --bin forward-bench`.

use std::time::Instant;

use rutrix::model::{Model, Trace, Z, CTX, D, F, HEADS, HD, ONE, activation};

#[derive(Default, Clone, Copy)]
struct Spent {
    embed: f64,
    qkv: f64,
    rope: f64,
    attention: f64,
    residual: f64,
    norm: f64,
    ffn: f64,
    out: f64,
    total: f64,
}

/// `Model::forward`, stage by stage, with the same arithmetic in the same order.
///
/// The loops are written as the forward writes them, index and all, because the point is
/// to time that code and not a rewrite of it: a tidier loop here would be a measurement
/// of a different program.
#[allow(clippy::needless_range_loop)]
fn forward_timed(m: &Model, tokens: &[u32], trace: &mut Trace, spent: &mut Spent) -> Vec<i64> {
    let started = Instant::now();
    let n = tokens.len();
    assert!(n > 0 && n <= CTX, "the run is between one token and the context");
    trace.positions = n;
    trace.tightest_divisor = i64::MAX;

    let t = Instant::now();
    let mut xs: Vec<Vec<i64>> = Vec::with_capacity(n);
    for (p, &t) in tokens.iter().enumerate() {
        let ti = t as usize;
        assert!(ti < m.vocab, "token {ti} is outside the vocabulary");
        let x: Vec<i64> = (0..D).map(|c| m.table.at(ti, c) + m.pos.at(p, c)).collect();
        xs.push(x);
    }
    spent.embed += t.elapsed().as_secs_f64();

    for blk in &m.blocks {
        let t = Instant::now();
        let mut qs: Vec<Vec<i64>> = Vec::with_capacity(n);
        let mut ks: Vec<Vec<i64>> = Vec::with_capacity(n);
        let mut vs: Vec<Vec<i64>> = Vec::with_capacity(n);
        for xp in xs.iter() {
            let aq = blk.wq.matmul(xp);
            let ak = blk.wk.matmul(xp);
            let v = blk.wv.matmul(xp);
            qs.push(aq);
            ks.push(ak);
            vs.push(v);
        }
        spent.qkv += t.elapsed().as_secs_f64();

        let t = Instant::now();
        for (q, k) in qs.iter_mut().zip(ks.iter_mut()) {
            Z::rotate_pairs(q);
            Z::rotate_pairs(k);
            trace.rotations += 2 * D;
        }
        spent.rope += t.elapsed().as_secs_f64();

        let t = Instant::now();
        for p in 0..n {
            let mut y = vec![0i64; D];
            for h in 0..HEADS {
                let base = h * HD;
                let mut num = [0i64; HD];
                let mut den = 0i64;
                for j in 0..=p {
                    let mut s = 0i64;
                    for c in 0..HD {
                        s += qs[p][base + c] * ks[j][base + c];
                    }
                    let s = (s >> 8).abs();
                    trace.widest_score = trace.widest_score.max(s);
                    let w = 1 + s;
                    den += w;
                    for c in 0..HD {
                        num[c] += w * vs[j][base + c];
                    }
                }
                trace.tightest_divisor = trace.tightest_divisor.min(den);
                for c in 0..HD {
                    y[base + c] = num[c] / den;
                }
            }
            let o = blk.wo.matmul(&y);
            for (c, oc) in o.iter().enumerate().take(D) {
                xs[p][c] += oc;
            }
        }
        spent.attention += t.elapsed().as_secs_f64();

        let t = Instant::now();
        for p in 0..n {
            let mean: i64 = xs[p].iter().map(|&v| v * v).sum::<i64>() >> 4;
            let rms = rutrix::ops::isqrt(mean);
            if rms > 0 {
                for v in xs[p].iter_mut() {
                    *v = (*v * ONE) / rms;
                }
            }
        }
        spent.norm += t.elapsed().as_secs_f64();

        let t = Instant::now();
        for p in 0..n {
            let hvec = blk.wu.matmul(&xs[p]);
            let act: Vec<i64> = hvec
                .iter()
                .map(|&t| {
                    trace.widest_activation = trace.widest_activation.max(t.abs());
                    activation(t)
                })
                .collect();
            let down = blk.wd.matmul(&act);
            for (c, dc) in down.iter().enumerate().take(D) {
                xs[p][c] += dc;
            }
        }
        spent.ffn += t.elapsed().as_secs_f64();
        let _ = (F, &mut spent.residual);
    }

    let t = Instant::now();
    let last = &xs[n - 1];
    let logits: Vec<i64> = (0..m.vocab).map(|r| m.table.row_dot(r, last)).collect();
    spent.out += t.elapsed().as_secs_f64();
    spent.total += started.elapsed().as_secs_f64();
    logits
}

fn main() {
    let vocab = 64usize;
    let m = Model::seeded(7, vocab, 1);
    let tokens: Vec<u32> = vec![12, 5, 33, 5, 12, 60];

    // The copy is the pass: the logits and every trace field must agree.
    let mut real = Trace::default();
    let want = m.forward(&tokens, &mut real);
    let mut copy = Trace::default();
    let mut spent = Spent::default();
    let got = forward_timed(&m, &tokens, &mut copy, &mut spent);
    assert_eq!(want, got, "the timed copy is not the pass");
    assert_eq!(real.positions, copy.positions);
    assert_eq!(real.rotations, copy.rotations);
    assert_eq!(real.widest_score, copy.widest_score);
    assert_eq!(real.tightest_divisor, copy.tightest_divisor);
    assert_eq!(real.widest_activation, copy.widest_activation);

    // One hundred runs, and the mean.
    let runs = 100usize;
    let mut sum = Spent::default();
    let mut trace = Trace::default();
    let mut sink = 0i64;
    let wall = Instant::now();
    for _ in 0..runs {
        let mut s = Spent::default();
        let logits = forward_timed(&m, &tokens, &mut trace, &mut s);
        sink = sink.wrapping_add(logits[0]);
        sum.embed += s.embed;
        sum.qkv += s.qkv;
        sum.rope += s.rope;
        sum.attention += s.attention;
        sum.norm += s.norm;
        sum.ffn += s.ffn;
        sum.out += s.out;
        sum.total += s.total;
    }
    let wall_ms = wall.elapsed().as_secs_f64() * 1000.0 / runs as f64;
    let ms = |v: f64| v * 1000.0 / runs as f64;
    let share = |v: f64| 100.0 * v / sum.total;
    println!(
        "tokens {:?}, vocab {vocab}, blocks {}, {} runs",
        tokens,
        m.blocks.len(),
        runs
    );
    // The ceiling is a fact about this tree and not about the machine: `CTX` is the
    // longest run `Model::forward` accepts, and `forward` asserts past it. A number that
    // says "the model runs 32 tokens" has to say it here, next to the timings.
    println!("CTX {CTX} (the longest run this tree accepts; D {D}, F {F}, HEADS {HEADS}, HD {HD})");
    println!("mean forward      {:.4} ms   (wall {wall_ms:.4} ms)", ms(sum.total));
    println!("ns per token      {:.0}", ms(sum.total) * 1e6 / tokens.len() as f64);
    println!();
    println!("{:<12} {:>10} {:>8}", "stage", "ms", "%");
    for (name, value) in [
        ("embed", sum.embed),
        ("qkv matmul", sum.qkv),
        ("rope", sum.rope),
        ("attention", sum.attention),
        ("norm", sum.norm),
        ("ffn", sum.ffn),
        ("out", sum.out),
    ] {
        println!("{name:<12} {:>10.4} {:>7.1}%", ms(value), share(value));
    }
    println!("(logit[0] = {})", sink / runs as i64);
    println!();
    println!("{:<8} {:>12} {:>12} {:>14}   share", "tokens", "ms", "ns/token", "vs 6");
    let six = {
        let tokens: Vec<u32> = (0..6u32).map(|i| (i * 7 + 3) % 64).collect();
        let mut s = Spent::default();
        let mut tr = Trace::default();
        for _ in 0..runs {
            let mut one = Spent::default();
            forward_timed(&m, &tokens, &mut tr, &mut one);
            s.total += one.total;
        }
        ms(s.total)
    };
    for n in [6usize, 12, 24, 32] {
        let tokens: Vec<u32> = (0..n as u32).map(|i| (i * 7 + 3) % 64).collect();
        let mut sum = Spent::default();
        let mut tr = Trace::default();
        for _ in 0..runs {
            let mut one = Spent::default();
            forward_timed(&m, &tokens, &mut tr, &mut one);
            sum.embed += one.embed;
            sum.qkv += one.qkv;
            sum.rope += one.rope;
            sum.attention += one.attention;
            sum.norm += one.norm;
            sum.ffn += one.ffn;
            sum.out += one.out;
            sum.total += one.total;
        }
        let ms_total = ms(sum.total);
        let att = ms(sum.attention);
        let ffn = ms(sum.ffn);
        println!(
            "{n:<8} {ms_total:>12.4} {:>12.0} {:>13.2}x   attention {:.1}%  ffn {:.1}%",
            ms_total * 1e6 / n as f64,
            ms_total / six,
            100.0 * att / ms_total,
            100.0 * ffn / ms_total
        );
    }
}
