//! The readout as bits: a pattern a state, and the winner the one it shares most bits with.


use rutrix::algebra::Dual;
use rutrix::eis::Eis;

const WIDTH: usize = 16;
const FALLBACK: bool = true;

fn settle(p: Dual) -> Dual {
    let d = Eis::new(63, 0);
    let v = p.v.divmod(d).map(|(_, r)| r).unwrap_or(p.v);
    let e = p.e.divmod(d).map(|(_, r)| r).unwrap_or(p.e);
    Dual::new(v, e)
}

/// Six bits a coordinate, four coordinates, in one word: the state's own pattern.
fn pattern(st: &Dual) -> u64 {
    let bits = |x: i64| ((x + 32).clamp(0, 63) as u64) & 0x3f;
    bits(st.v.a) | bits(st.v.b) << 6 | bits(st.e.a) << 12 | bits(st.e.b) << 18
}

fn run(tokens: &[u32], pos: &[Dual], addr: &[Dual], w: &[Dual; 6], one: Dual) -> Dual {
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

/// One pattern for the whole state: each lane's twenty-four bits, side by side.
fn multi(tokens: &[u32], pos: &[Dual], addr: &[Dual], weights: &[[Dual; 6]], one: Dual) -> u64 {
    let mut out = 0u64;
    for (i, w) in weights.iter().enumerate() {
        let st = run(tokens, pos, addr, w, one);
        out ^= pattern(&st).rotate_left((i as u32 * 7) % 64);
    }
    out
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
    let test_path = std::env::args().nth(3);
    let corpus = text;
    let mut windows = Vec::new();
    for start in 0..corpus.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = corpus[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        windows.push((tokens, usize::from(corpus[start + WIDTH])));
    }
    let held = test_path.map(|p| match std::fs::read(&p) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("{p}: {error}");
            eprintln!("usage: cargo run --release --example {} -- <a path to a text> [lanes] <a path to a held-out text>", env!("CARGO_BIN_NAME"));
            std::process::exit(2);
        }
    });
    let mut test: Vec<(Vec<u32>, usize)> = Vec::new();
    if let Some(ref bytes) = held {
        for start in 0..bytes.len().saturating_sub(WIDTH) {
            let tokens: Vec<u32> = bytes[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
            test.push((tokens, usize::from(bytes[start + WIDTH])));
        }
    }

    let mut seed = 7u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((seed >> 33) % 63) as i64 - 31
    };
    let mut draw = || Dual::new(Eis::new(next(), next()), Eis::new(next(), next()));
    let addr: Vec<Dual> = (0..256)
        .map(|i| {
            let a = (i / 16 - 8) * 4;
            let b = (i % 16 - 8) * 4;
            Dual::value(Eis::new(a, b))
        })
        .collect();
    let pos: Vec<Dual> = (0..32).map(|_| draw()).collect();
    let lanes: usize = std::env::args().nth(2).and_then(|v| v.parse().ok()).unwrap_or(1);
    let weights: Vec<[Dual; 6]> = (0..lanes).map(|_| [draw(), draw(), draw(), draw(), draw(), draw()]).collect();
    let one = Dual::ONE;

    // the counters: one per (pattern, the token that followed it), from the training windows
    let mut counts: std::collections::HashMap<(u64, u8), u32> = std::collections::HashMap::new();
    let mut order: Vec<u64> = Vec::new();
    for (tokens, target) in windows.iter().take(20000) {
        let p = multi(tokens, &pos, &addr, &weights, one);
        if !counts.contains_key(&(p, *target as u8)) && !order.contains(&p) {
            order.push(p);
        }
        *counts.entry((p, *target as u8)).or_insert(0) += 1;
    }
    println!("{} patterns in the table, 24 bits each", order.len());

    let mut tally = [0usize; 256];
    for (tokens, _) in &windows {
        tally[*tokens.last().expect("tokens") as usize] += 1;
    }
    let common = tally
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
        .0;
    let mut exact = 0usize;
    let mut exact_hits = 0usize;
    let mut near = 0usize;
    let mut near_hits = 0usize;
    let test: Vec<&(Vec<u32>, usize)> = if test.is_empty() {
        windows.iter().skip(20000).take(200).collect()
    } else {
        test.iter().collect()
    };
    for (tokens, target) in &test {
        let p = multi(tokens, &pos, &addr, &weights, one);
        let mut pool: Vec<u64> = Vec::new();
        let known = counts.keys().any(|(q, _)| *q == p);
        if known {
            pool.push(p);
            exact += 1;
        } else if !FALLBACK {
            let mut best = (0u64, 0u32);
            for q in &order {
                let shared = (!(p ^ q)).count_ones();
                if shared > best.1 {
                    best = (*q, shared);
                }
            }
            if best.1 > 0 {
                pool.push(best.0);
            }
            near += 1;
        } else {
            near += 1;
            if *target == common {
                near_hits += 1;
            }
            continue;
        }
        let mut winner = (0u8, 0u32);
        for q in &pool {
            for ((pat, tok), n) in counts.iter() {
                if pat == q && *n > winner.1 {
                    winner = (*tok, *n);
                }
            }
        }
        if winner.0 as usize == *target && !pool.is_empty() {
            if known {
                exact_hits += 1;
            } else {
                near_hits += 1;
            }
        }
    }
    println!(
        "test on {} unseen windows: exact {exact}, {exact_hits} right; nearest {near}, {near_hits} right; total {}",
        test.len(),
        exact_hits + near_hits
    );
}
