//! How big the table actually is: the cells, the counters, and the bytes.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};

use rutrix::algebra::Dual;
use rutrix::eis::Eis;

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

fn main() {
    let width: usize = std::env::args().nth(1).and_then(|v| v.parse().ok()).unwrap_or(16);
    let lanes: usize = std::env::args().nth(2).and_then(|v| v.parse().ok()).unwrap_or(4);
    let bytes = std::fs::read("/downloads/quran_train.txt").expect("train");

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
    let w: Vec<[Dual; 6]> = (0..lanes).map(|_| [draw(), draw(), draw(), draw(), draw(), draw()]).collect();
    let one = Dual::ONE;

    let mut cells: HashSet<u64> = HashSet::new();
    let mut pairs: HashMap<(u64, u8), u32> = HashMap::new();
    for start in 0..bytes.len().saturating_sub(width) {
        let tokens: Vec<u32> = bytes[start..start + width].iter().map(|b| u32::from(*b)).collect();
        let target = bytes[start + width];
        let mut p = 0u64;
        for (i, lane) in w.iter().enumerate() {
            p ^= pattern(&run(&tokens, &pos, &addr, lane, one)).rotate_left((i as u32 * 7) % 64);
        }
        cells.insert(p);
        *pairs.entry((p, target)).or_insert(0) += 1;
    }
    let live = pairs.values().filter(|n| **n > 0).count();
    let dead = pairs.len() - live;
    let bytes_used = cells.len() * 8 + live * 13;
    println!(
        "width {width}, {lanes} lanes: {} cells, {live} (cell, byte) pairs with a counter, {dead} dead, about {bytes_used} bytes loaded",
        cells.len()
    );
}
