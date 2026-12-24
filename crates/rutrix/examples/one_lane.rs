//! One lane: the state is a single dual Eisenstein point, and the readout is a division.

use std::collections::HashMap;

use rutrix::algebra::Dual;
use rutrix::eis::Eis;
use rutrix::train::scattered;

/// The sublattice step: multiples of four, sixteen by sixteen, covering the hexagon.
const STEP: i64 = 4;
/// Sixteen a side.
const SIDE: i64 = 16;

fn cell_of(x: i64) -> i64 {
    (x + STEP / 2).div_euclid(STEP)
}

fn main() {
    let corpus = scattered();
    let mut windows = Vec::new();
    for start in 0..corpus.len().saturating_sub(4) {
        let tokens: Vec<u32> = corpus[start..start + 4].iter().map(|b| u32::from(*b)).collect();
        windows.push((tokens, usize::from(corpus[start + 4])));
    }

    let mut seed = 7u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((seed >> 33) % 64) as i64 - 32
    };
    let mut draw = || Dual::new(Eis::new(next(), next()), Eis::new(next(), next()));

    // the table: the sublattice, four apart, sixteen a side, centred on the hexagon
    let addr: Vec<Dual> = (0..SIDE * SIDE)
        .map(|i| {
            let a = (i / SIDE - SIDE / 2) * STEP;
            let b = (i % SIDE - SIDE / 2) * STEP;
            Dual::value(Eis::new(a, b))
        })
        .collect();
    let pos: Vec<Dual> = (0..32).map(|_| draw()).collect();
    let (wq, wk, wv, wo, wu, wd) = (draw(), draw(), draw(), draw(), draw(), draw());
    let one = Dual::ONE;

    let mut hits = 0usize;
    let mut cells: HashMap<(i64, i64), Vec<usize>> = HashMap::new();
    let started = std::time::Instant::now();
    let runs = 100u64;
    for _ in 0..runs {
        std::hint::black_box(run(&windows[0].0, &pos, &addr, &[wq, wk, wv, wo, wu, wd], one));
    }
    let pass = started.elapsed().as_secs_f64() / runs as f64;

    for (tokens, target) in &windows {
        let state = run(tokens, &pos, &addr, &[wq, wk, wv, wo, wu, wd], one);
        let (a, b) = (state.v.a, state.v.b);
        let key = (cell_of(a), cell_of(b));
        let predicted = (key.0 + SIDE / 2) * SIDE + (key.1 + SIDE / 2);
        let tkey = {
            let t = &addr[*target];
            (cell_of(t.v.a), cell_of(t.v.b))
        };
        if (key.0, key.1) == tkey {
            hits += 1;
        }
        cells.entry(key).or_default().push(predicted as usize);
    }
    let shared: usize = cells.values().filter(|v| v.len() > 1).map(|v| v.len()).sum();
    println!(
        "accuracy {hits}/26, {} cells hold the 26 windows, {shared} windows share a cell with another, the pass {:.4} ms = {:.0} cycles",
        cells.len(),
        pass * 1e3,
        pass * 2.7e9
    );
}

fn run(tokens: &[u32], pos: &[Dual], addr: &[Dual], w: &[Dual; 6], one: Dual) -> Dual {
    let p = tokens.len() - 1;
    let mut s = addr[usize::try_from(tokens[p]).expect("byte")].plus(pos[p]).expect("fits");
    let q = s.times(w[0]).expect("fits");
    let k = s.times(w[1]).expect("fits");
    let v = s.times(w[2]).expect("fits");
    let score = q.times(k).expect("fits");
    // the weight is the norm of the score moved by one, and the proportion with one lane is
    // `y * weight = tally` with `tally = weight * v`, so y is v and no division is written
    let _weight = score.plus(one).expect("fits").norm().expect("fits");
    let y = v;
    let o = y.times(w[3]).expect("fits");
    s = s.plus(o).expect("fits");
    let h = s.times(w[4]).expect("fits");
    let d = h.times(w[5]).expect("fits");
    s.plus(d).expect("fits")
}
