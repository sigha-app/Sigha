//! Three readouts on the same windows: a hash map, a full scan, and a bucket.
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

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");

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

    let mut cells: Vec<u64> = Vec::new();
    let mut counts: HashMap<u64, ()> = HashMap::new();
    for start in 0..train.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = train[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        let mut p = 0u64;
        for (i, lane) in w.iter().enumerate() {
            p ^= pattern(&run(&tokens, &pos, &addr, lane, one)).rotate_left((i as u32 * 7) % 64);
        }
        if counts.insert(p, ()).is_none() {
            cells.push(p);
        }
    }

    let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); 65536];
    for (i, p) in cells.iter().enumerate() {
        buckets[(*p & 0xffff) as usize].push(i);
    }

    let mut probes: Vec<u64> = Vec::new();
    for start in 0..test.len().saturating_sub(WIDTH) {
        if probes.len() >= 1000 {
            break;
        }
        let tokens: Vec<u32> = test[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        let mut p = 0u64;
        for (i, lane) in w.iter().enumerate() {
            p ^= pattern(&run(&tokens, &pos, &addr, lane, one)).rotate_left((i as u32 * 7) % 64);
        }
        probes.push(p);
    }

    let started = std::time::Instant::now();
    let mut found = 0usize;
    for p in &probes {
        if counts.contains_key(p) {
            found += 1;
        }
    }
    let hash = started.elapsed().as_secs_f64() / probes.len() as f64;

    let started = std::time::Instant::now();
    let mut found_scan = 0usize;
    for p in &probes {
        if cells.iter().any(|c| c == p) {
            found_scan += 1;
        }
    }
    let scan = started.elapsed().as_secs_f64() / probes.len() as f64;

    let started = std::time::Instant::now();
    let mut found_bucket = 0usize;
    for p in &probes {
        let b = &buckets[(*p & 0xffff) as usize];
        if b.iter().any(|i| cells[*i] == *p) {
            found_bucket += 1;
        }
    }
    let bucket = started.elapsed().as_secs_f64() / probes.len() as f64;

    println!(
        "{} cells, {} probes: hash {:.0} cycles, scan {:.0} cycles, bucket {:.0} cycles; found {found} {found_scan} {found_bucket}",
        cells.len(),
        probes.len(),
        hash * 2.7e9,
        scan * 2.7e9,
        bucket * 2.7e9
    );
}
