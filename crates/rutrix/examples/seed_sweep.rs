//! A thousand seeds of the same model: what the representation reaches without any training.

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

/// The fold as one operation on the point: subtract the nearest lattice point, so the remainder
/// is a point of the hexagonal cell and the two coordinates are reduced together and not apart.
fn settle(p: Dual) -> Dual {
    let d = Eis::new(63, 0);
    let v = p.v.divmod(d).map(|(_, r)| r).unwrap_or(p.v);
    let e = p.e.divmod(d).map(|(_, r)| r).unwrap_or(p.e);
    Dual::new(v, e)
}

fn run(tokens: &[u32], pos: &[Dual], addr: &[Dual], w: &[Dual; 6], one: Dual) -> Dual {
    // every byte of the context enters, weighted by its position's own point
    let mut s = Dual::ZERO;
    for (i, &t) in tokens.iter().enumerate() {
        let term = addr[usize::try_from(t).expect("byte")].times(pos[i]).expect("fits");
        s = settle(s.plus(term).expect("fits"));
    }
    let q = settle(s.times(w[0]).expect("fits"));
    let k = settle(s.times(w[1]).expect("fits"));
    let v = settle(s.times(w[2]).expect("fits"));
    let _weight = q.times(k).expect("fits").plus(one).expect("fits").norm().expect("fits");
    let o = settle(v.times(w[3]).expect("fits"));
    s = settle(s.plus(o).expect("fits"));
    let h = settle(s.times(w[4]).expect("fits"));
    let d = settle(h.times(w[5]).expect("fits"));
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
    let corpus = text;
    let mut windows = Vec::new();
    for start in 0..corpus.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = corpus[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        windows.push((tokens, usize::from(corpus[start + WIDTH])));
    }
    let sample: Vec<_> = windows.iter().take(SAMPLE).collect();

    let mut states = Vec::new();
    let mut accuracies = Vec::new();
    for seed in 0..100u64 {
        let mut s = seed.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(7);
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) % 63) as i64 - 31
        };
        let mut draw = || {
            let (a, b, c, d) = (next(), next(), next(), next());
            Dual::new(Eis::new(a, b), Eis::new(c, d))
        };
        let addr: Vec<Dual> = (0..SIDE * SIDE)
            .map(|i| {
                let a = (i / SIDE - SIDE / 2) * STEP;
                let b = (i % SIDE - SIDE / 2) * STEP;
                Dual::value(Eis::new(a, b))
            })
            .collect();
        let pos: Vec<Dual> = (0..32).map(|_| draw()).collect();
        let w = [draw(), draw(), draw(), draw(), draw(), draw()];
        let one = Dual::ONE;
        let mut seen = HashSet::new();
        let mut pairs = HashSet::new();
        let mut hits = 0usize;
        for (tokens, target) in &sample {
            let st = run(tokens, &pos, &addr, &w, one);
            seen.insert((st.v.a, st.v.b, st.e.a, st.e.b));
            pairs.insert((st.v.a, st.v.b));
            if nearest(&st, &addr) == *target {
                hits += 1;
            }
        }
        states.push(seen.len());
        if seed == 0 {
            println!("seed 0: {} pairs (a,b) of 3969", pairs.len());
        }
        accuracies.push(hits);
    }
    states.sort_unstable();
    accuracies.sort_unstable();
    let mean = |v: &[usize]| v.iter().sum::<usize>() as f64 / v.len() as f64;
    println!(
        "states: least {}, mean {:.0}, most {}",
        states[0],
        mean(&states),
        states[states.len() - 1]
    );
    println!(
        "accuracy: least {}, mean {:.1}, most {} of {SAMPLE}",
        accuracies[0],
        mean(&accuracies),
        accuracies[accuracies.len() - 1]
    );
    let mut seed = 7u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((seed >> 33) % 63) as i64 - 31
    };
    let mut draw = || Dual::new(Eis::new(next(), next()), Eis::new(next(), next()));
    // every point of the box is an address: the hexagon of radius thirty-one, 2977 of them
    let mut addr: Vec<Dual> = Vec::new();
    for a in -31..=31i64 {
        for b in -31..=31i64 {
            if (a + b).abs() <= 31 {
                addr.push(Dual::value(Eis::new(a, b)));
            }
        }
    }
    let pos: Vec<Dual> = (0..32).map(|_| draw()).collect();
    let mut w = [draw(), draw(), draw(), draw(), draw(), draw()];
    let one = Dual::ONE;
    let train: Vec<_> = windows.iter().step_by(10).take(200).collect();
    let score = |w: &[Dual; 6], train: &[&(Vec<u32>, usize)]| -> (usize, i64) {
        let mut solved = 0usize;
        let mut gap = 0i64;
        for (tokens, target) in train {
            let st = run(tokens, &pos, &addr, w, one);
            if nearest(&st, &addr) == *target {
                solved += 1;
            }
            gap += st.minus(addr[*target]).expect("fits").norm().expect("fits").v.a;
        }
        (solved, gap)
    };
    let eval = |w: &[Dual; 6]| -> usize {
        let mut hits = 0usize;
        for (tokens, target) in &sample {
            let st = run(tokens, &pos, &addr, w, one);
            if nearest(&st, &addr) == *target {
                hits += 1;
            }
        }
        hits
    };
    let mut flips = 0usize;
    let started = std::time::Instant::now();
    let mut marks = [100usize, 1000, 10000].iter().copied().peekable();
    println!("at 0 flips: accuracy {}/{SAMPLE}", eval(&w));
    while flips < 10000 && started.elapsed().as_secs_f64() < 60.0 {
        let (base_solved, base_gap) = score(&w, &train);
        let mut pick: Option<(usize, Dual, usize, i64)> = None;
        for slot in 0..6 {
            for k in 0..8i64 {
                let mut trial = w;
                let shift = (flips as i64 * 37 + slot as i64 * 11 + k) % 63 - 31;
                trial[slot] = Dual::new(
                    Eis::new(trial[slot].v.a + shift, trial[slot].v.b - shift),
                    Eis::ZERO,
                );
                let (solved, gap) = score(&trial, &train);
                let better = match pick {
                    None => solved > base_solved || (solved == base_solved && gap < base_gap),
                    Some((_, _, s0, g0)) => solved > s0 || (solved == s0 && gap < g0),
                };
                if better {
                    pick = Some((slot, trial[slot], solved, gap));
                }
            }
        }
        let Some((slot, value, _, _)) = pick else { break };
        w[slot] = value;
        flips += 1;
        if let Some(&mark) = marks.peek()
            && flips >= mark
        {
            marks.next();
            println!("at {flips} flips: accuracy {}/{SAMPLE}", eval(&w));
        }
    }
    println!("stopped at {flips} flips ({:.0} s)", started.elapsed().as_secs_f64());
    let mut pairs: Vec<(usize, usize)> = states.iter().copied().zip(accuracies.iter().copied()).collect();
    pairs.sort_unstable_by_key(|(_, a)| std::cmp::Reverse(*a));
    println!("the best three by accuracy: {:?}", &pairs[..3.min(pairs.len())]);
}
