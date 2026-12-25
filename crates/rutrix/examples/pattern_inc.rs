//! The increments: a coordinate moves by one, toward the pattern the right answer has.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::algebra::Dual;
use rutrix::eis::Eis;

const WIDTH: usize = 16;
const LANES: usize = 4;

fn settle(p: Dual) -> Dual {
    let d = Eis::new(63, 0);
    let v = p.v.divmod(d).map(|(_, r)| r).unwrap_or(p.v);
    let e = p.e.divmod(d).map(|(_, r)| r).unwrap_or(p.e);
    Dual::new(v, e)
}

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

fn windows_of(bytes: &[u8], width: usize) -> Vec<(Vec<u32>, usize)> {
    let mut out = Vec::new();
    for start in 0..bytes.len().saturating_sub(width) {
        let tokens: Vec<u32> = bytes[start..start + width].iter().map(|b| u32::from(*b)).collect();
        out.push((tokens, usize::from(bytes[start + width])));
    }
    out
}

fn main() {
    let width: usize = std::env::args().nth(1).and_then(|v| v.parse().ok()).unwrap_or(WIDTH);
    let train_bytes = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test_bytes = std::fs::read("/downloads/quran_test.txt").expect("test");
    let train = windows_of(&train_bytes, width);
    let test = windows_of(&test_bytes, width);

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
    let w: Vec<[Dual; 6]> = (0..LANES).map(|_| [draw(), draw(), draw(), draw(), draw(), draw()]).collect();
    let one = Dual::ONE;

    let multi = |tokens: &[u32], w: &[[Dual; 6]]| -> u64 {
        let mut out = 0u64;
        for (i, lane) in w.iter().enumerate() {
            out ^= pattern(&run(tokens, &pos, &addr, lane, one)).rotate_left((i as u32 * 7) % 64);
        }
        out
    };

    // the table, and the most common byte
    let mut counts: HashMap<(u64, u8), u32> = HashMap::new();
    let mut order: Vec<u64> = Vec::new();
    for (tokens, target) in &train {
        let p = multi(tokens, &w);
        if !order.contains(&p) {
            order.push(p);
        }
        *counts.entry((p, *target as u8)).or_insert(0) += 1;
    }
    let mut tally = [0usize; 256];
    for (tokens, _) in &train {
        tally[*tokens.last().expect("t") as usize] += 1;
    }
    let common = tally.iter().enumerate().fold((0usize, 0usize), |a, (i, &n)| if n > a.1 { (i, n) } else { a }).0;

    let eval = |w: &[[Dual; 6]]| -> usize {
        let mut counts: HashMap<(u64, u8), u32> = HashMap::new();
        for (tokens, target) in &train {
            let p = multi(tokens, w);
            *counts.entry((p, *target as u8)).or_insert(0) += 1;
        }
        let mut right = 0usize;
        for (tokens, target) in &test {
            let p = multi(tokens, w);
            let mut winner = (0u8, 0u32);
            let mut known = false;
            for ((pat, tok), n) in counts.iter() {
                if *pat == p {
                    known = true;
                    if *n > winner.1 {
                        winner = (*tok, *n);
                    }
                }
            }
            if known {
                if winner.0 as usize == *target {
                    right += 1;
                }
            } else if *target == common {
                right += 1;
            }
        }
        right
    };

    let right = eval(&w);
    let mut known = 0usize;
    let mut known_right = 0usize;
    for (tokens, target) in &test {
        let p = multi(tokens, &w);
        let mut winner = (0u8, 0u32);
        let mut hit = false;
        for ((pat, tok), n) in counts.iter() {
            if *pat == p {
                hit = true;
                if *n > winner.1 {
                    winner = (*tok, *n);
                }
            }
        }
        if hit {
            known += 1;
            if winner.0 as usize == *target {
                known_right += 1;
            }
        }
    }
    println!(
        "width {width}: {} cells in the table, exact {known}/{} ({:.1}%), exact right {known_right} ({:.1}%), total {right}/{} = {:.1}%",
        order.len(),
        test.len(),
        known as f64 * 100.0 / test.len() as f64,
        known_right as f64 * 100.0 / known.max(1) as f64,
        test.len(),
        right as f64 * 100.0 / test.len() as f64
    );
}
