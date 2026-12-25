//! Lanes that mix: the weight of each lane decides what the others carry into the readout.

use std::collections::HashSet;

use rutrix::algebra::Dual;
use rutrix::eis::Eis;

const STEP: i64 = 4;
const SIDE: i64 = 16;
const WIDTH: usize = 16;
const SAMPLE: usize = 1000;

fn nearest(state: &Dual, addr: &[Dual]) -> usize {
    let mut best = (0usize, i64::MAX);
    for (i, a) in addr.iter().enumerate() {
        let d = state.minus(*a).expect("fits").norm().expect("fits");
        if d.v.a < best.1 {
            best = (i, d.v.a);
        }
    }
    best.0
}

fn settle(p: Dual) -> Dual {
    let d = Eis::new(63, 0);
    let v = p.v.divmod(d).map(|(_, r)| r).unwrap_or(p.v);
    let e = p.e.divmod(d).map(|(_, r)| r).unwrap_or(p.e);
    Dual::new(v, e)
}

type Weights = [Dual; 6];

fn run(tokens: &[u32], pos: &[Dual], addr: &[Dual], w: &[Weights], one: Dual) -> Dual {
    let p = tokens.len() - 1;
    let base = addr[usize::try_from(tokens[p]).expect("byte")].plus(pos[p]).expect("fits");
    let mut q = Vec::new();
    let mut k = Vec::new();
    let mut v = Vec::new();
    for lane in w {
        q.push(settle(base.times(lane[0]).expect("fits")));
        k.push(settle(base.times(lane[1]).expect("fits")));
        v.push(settle(base.times(lane[2]).expect("fits")));
    }
    let mut weights = Vec::new();
    for i in 0..w.len() {
        let score = q[i].times(k[i]).expect("fits");
        weights.push(score.plus(one).expect("fits").norm().expect("fits").v.a.max(0));
    }
    let total: i64 = weights.iter().sum();
    let mut y = settle(v[0]);
    if total > 0 {
        let mut a = 0i64;
        let mut b = 0i64;
        for (i, lane) in v.iter().enumerate() {
            a += weights[i] * lane.v.a;
            b += weights[i] * lane.v.b;
        }
        y = settle(Dual::value(Eis::new(a / total, b / total)));
    }
    let s = settle(base.plus(y.times(w[0][3]).expect("fits")).expect("fits"));
    let h = settle(s.times(w[0][4]).expect("fits"));
    let d = settle(h.times(w[0][5]).expect("fits"));
    settle(s.plus(d).expect("fits"))
}

fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| "/downloads/arabic_train.txt".to_string());
    let text = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("{path}: {error}");
            eprintln!("usage: cargo run --release --example {} -- <a path to a text> [lanes]", env!("CARGO_BIN_NAME"));
            std::process::exit(2);
        }
    };
    let lanes: usize = std::env::args().nth(2).and_then(|v| v.parse().ok()).unwrap_or(2);
    let corpus = text;
    let mut windows = Vec::new();
    for start in 0..corpus.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = corpus[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        windows.push((tokens, usize::from(corpus[start + WIDTH])));
    }
    let sample: Vec<_> = windows.iter().take(SAMPLE).collect();

    let mut seed = 7u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((seed >> 33) % 63) as i64 - 31
    };
    let mut draw = || Dual::new(Eis::new(next(), next()), Eis::new(next(), next()));
    let addr: Vec<Dual> = (0..SIDE * SIDE)
        .map(|i| {
            let a = (i / SIDE - SIDE / 2) * STEP;
            let b = (i % SIDE - SIDE / 2) * STEP;
            Dual::value(Eis::new(a, b))
        })
        .collect();
    let pos: Vec<Dual> = (0..32).map(|_| draw()).collect();
    let w: Vec<Weights> = (0..lanes).map(|_| [draw(), draw(), draw(), draw(), draw(), draw()]).collect();
    let one = Dual::ONE;

    let mut pairs = HashSet::new();
    let mut hits = 0usize;
    let started = std::time::Instant::now();
    let runs = 20u64;
    for _ in 0..runs {
        std::hint::black_box(run(&sample[0].0, &pos, &addr, &w, one));
    }
    let pass = started.elapsed().as_secs_f64() / runs as f64;
    for (tokens, target) in &sample {
        let st = run(tokens, &pos, &addr, &w, one);
        pairs.insert((st.v.a, st.v.b));
        if nearest(&st, &addr) == *target {
            hits += 1;
        }
    }
    println!(
        "F {lanes}: {} pairs (a,b), accuracy {hits}/{SAMPLE}, the pass {:.0} cycles",
        pairs.len(),
        pass * 2.7e9
    );
}
