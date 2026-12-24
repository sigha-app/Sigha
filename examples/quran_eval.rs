//! One lane: the state is a single dual Eisenstein point, and the readout is a division.


use rutrix::algebra::Dual;
use rutrix::eis::Eis;

/// The sublattice step: multiples of four, sixteen by sixteen, covering the hexagon.
const STEP: i64 = 4;
/// Sixteen a side.
const SIDE: i64 = 16;

/// The address the state is closest to, by the ring's own norm: the cell it falls in.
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


fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: quran_eval <path to a UTF-8 text>");
        std::process::exit(2);
    });
    let corpus = std::fs::read(&path).expect("the text is readable");
    let mut windows = Vec::new();
    const WIDTH: usize = 16;
    for start in 0..corpus.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = corpus[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        windows.push((tokens, usize::from(corpus[start + WIDTH])));
    }

    let mut seed = 7u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((seed >> 33) % 64) as i64 - 32
    };
    let lanes: usize = std::env::args().nth(2).and_then(|v| v.parse().ok()).unwrap_or(1);
    // the thirteen: zero, the six units, and the six whose norm is three, so six stages keep
    // the product of the norms at 729 and the state inside 31 squared
    // the thirteen: zero, the six units, and the six whose norm is three; at eight bits the
    // product of seven norms stays under 127 squared
    // the six units: norm one, so the state stays small enough to be read
    let thirteen = [
        (0i64, 0i64),
        (1, 0),
        (-1, 0),
        (0, 1),
        (0, -1),
        (1, 1),
        (-1, -1),
        (2, 1),
        (-2, -1),
        (1, 2),
        (-1, -2),
        (-1, 1),
        (1, -1),
    ];
    let mut draw = || {
        let (a, b) = thirteen[(next().unsigned_abs() as usize) % thirteen.len()];
        let (c, d) = thirteen[(next().unsigned_abs() as usize) % thirteen.len()];
        Dual::new(Eis::new(a, b), Eis::new(c, d))
    };

    let mut addr: Vec<Dual> = (0..SIDE * SIDE)
        .map(|i| {
            let a = (i / SIDE - SIDE / 2) * STEP;
            let b = (i % SIDE - SIDE / 2) * STEP;
            Dual::value(Eis::new(a, b))
        })
        .collect();
    let pos: Vec<Dual> = (0..32).map(|_| draw()).collect();
    let mut weights = Vec::new();
    for _ in 0..lanes {
        weights.push([draw(), draw(), draw(), draw(), draw(), draw()]);
    }
    let one = Dual::ONE;

    let sample: Vec<_> = windows.iter().take(1000).collect();
    let started = std::time::Instant::now();
    let runs = 20u64;
    for _ in 0..runs {
        std::hint::black_box(state(&sample[0].0, &pos, &addr, &weights, one));
    }
    let pass = started.elapsed().as_secs_f64() / runs as f64;

    let mut hits = 0usize;
    let mut cells: std::collections::HashMap<Vec<usize>, Vec<u8>> = std::collections::HashMap::new();
    for (tokens, target) in &sample {
        let st = state(tokens, &pos, &addr, &weights, one);
        let key: Vec<usize> = st.iter().map(|x| nearest(x, &addr)).collect();
        if key.iter().all(|k| *k == *target) {
            hits += 1;
        }
        cells.entry(key).or_default().push(*target as u8);
    }
    let mut first: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut tuples: std::collections::HashSet<Vec<usize>> = std::collections::HashSet::new();
    for (tokens, _) in &sample {
        let st = state(tokens, &pos, &addr, &weights, one);
        let cells_of: Vec<usize> = st.iter().map(|x| nearest(x, &addr)).collect();
        first.insert(nearest(&st[0], &addr));
        tuples.insert(cells_of);
    }
    let mut spread = [0usize; 9];
    for (tokens, _) in &sample {
        let st = state(tokens, &pos, &addr, &weights, one);
        let uniq: std::collections::HashSet<(i64, i64, i64, i64)> =
            st.iter().map(|x| (x.v.a, x.v.b, x.e.a, x.e.b)).collect();
        spread[uniq.len().min(8)] += 1;
    }
    let weights_distinct: std::collections::HashSet<(i64, i64, i64, i64)> = weights
        .iter()
        .flatten()
        .map(|d| (d.v.a, d.v.b, d.e.a, d.e.b))
        .collect();
    println!("per window, distinct lane states: {spread:?}; distinct weights {} of {}", weights_distinct.len(), weights.len() * 6);
    println!(
        "distinct states: first lane {}, all {} lanes {}",
        first.len(),
        lanes,
        tuples.len()
    );
    let mut lo = i64::MAX;
    let mut hi = i64::MIN;
    let mut sum = 0i64;
    let mut residues = [0usize; 4];
    for (tokens, _) in &sample {
        let st = state(tokens, &pos, &addr, &weights, one);
        let (a, b) = (st[0].v.a, st[0].v.b);
        lo = lo.min(a).min(b);
        hi = hi.max(a).max(b);
        sum += a.abs() + b.abs();
        residues[a.rem_euclid(4) as usize] += 1;
        residues[b.rem_euclid(4) as usize] += 1;
    }
    println!(
        "the state before divmod: {lo} to {hi}, {:.0} a coordinate on average, residues {:?}",
        sum as f64 / (sample.len() * 2) as f64,
        residues
    );
    let shared: usize = cells.values().filter(|v| v.len() > 1).map(|v| v.len()).sum();
    let outlier_cells = cells.values().filter(|v| v.iter().collect::<std::collections::HashSet<_>>().len() > 1).count();
    // the step: every candidate re-measured, chosen by the windows it solves and the gap
    let train: Vec<_> = windows.iter().step_by(10).take(200).collect();
    fn score_of(
        w: &[Dual; 6],
        train: &[&(Vec<u32>, usize)],
        pos: &[Dual],
        addr: &[Dual],
        one: Dual,
    ) -> (usize, i64) {
        {
        let mut solved = 0usize;
        let mut gap = 0i64;
        for (tokens, target) in train {
            let st = run(tokens, pos, addr, w, one);
            if nearest(&st, addr) == *target {
                solved += 1;
            }
            gap += st.minus(addr[*target]).expect("fits").norm().expect("fits").v.a;
        }
        (solved, gap)
        }
    }
    let w = weights[0];
    let mut flips = 0usize;
    let started_flips = std::time::Instant::now();
    let mut marks = [100usize, 1000, 10000].iter().copied().peekable();
    while flips < 10000 && started_flips.elapsed().as_secs_f64() < 60.0 {
        let (best_solved, best_gap) = score_of(&w, &train, &pos, &addr, one);
        let mut pick: Option<(usize, Dual, usize, i64)> = None;
        for step in 0..64usize {
            let slot = (flips * 37 + step * 7) % addr.len();
            let old = addr[slot];
            for &(a, b) in &thirteen {
                addr[slot] = Dual::new(Eis::new(a * STEP, b * STEP), Eis::ZERO);
                let (solved, gap) = score_of(&w, &train, &pos, &addr, one);
                let better = match pick {
                    None => solved > best_solved || (solved == best_solved && gap < best_gap),
                    Some((_, _, s0, g0)) => solved > s0 || (solved == s0 && gap < g0),
                };
                if better {
                    pick = Some((slot, addr[slot], solved, gap));
                }
            }
            addr[slot] = old;
        }
        let Some((slot, value, _, _)) = pick else { break };
        addr[slot] = value;
        flips += 1;
        if let Some(&mark) = marks.peek()
            && flips >= mark
        {
                marks.next();
                let mut right = 0usize;
                for (tokens, target) in &sample {
                    let st = run(tokens, &pos, &addr, &w, one);
                    if nearest(&st, &addr) == *target {
                        right += 1;
                    }
                }
            println!("after {flips} flips: accuracy {right}/{} on the eval sample", sample.len());
        }
    }
    println!("stopped at {flips} flips ({:.0} s)", started_flips.elapsed().as_secs_f64());
    println!(
        "F {lanes}: {} windows sampled, accuracy {hits}/{}, {} cells, {shared} windows share a cell, {outlier_cells} cells answer with more than one target, the pass {:.4} ms = {:.0} cycles",
        sample.len(),
        sample.len(),
        cells.len(),
        pass * 1e3,
        pass * 2.7e9
    );
}

fn state(tokens: &[u32], pos: &[Dual], addr: &[Dual], weights: &[[Dual; 6]], one: Dual) -> Vec<Dual> {
    weights.iter().map(|w| run(tokens, pos, addr, w, one)).collect()
}

/// The fold: a coordinate back into `-63 ..= 63`, seven bits, which holds 12097 states.
fn fold(x: i64) -> i64 {
    (x + 63).rem_euclid(127) - 63
}

fn settle(p: Dual) -> Dual {
    Dual::new(Eis::new(fold(p.v.a), fold(p.v.b)), Eis::new(fold(p.e.a), fold(p.e.b)))
}

fn run(tokens: &[u32], pos: &[Dual], addr: &[Dual], w: &[Dual; 6], one: Dual) -> Dual {
    let p = tokens.len() - 1;
    let mut s = addr[usize::try_from(tokens[p]).expect("byte")].plus(pos[p]).expect("fits");
    let q = settle(s.times(w[0]).expect("fits"));
    let k = settle(s.times(w[1]).expect("fits"));
    let v = settle(s.times(w[2]).expect("fits"));
    let score = q.times(k).expect("fits");
    // the weight is the norm of the score moved by one, and the proportion with one lane is
    // `y * weight = tally` with `tally = weight * v`, so y is v and no division is written
    let _weight = score.plus(one).expect("fits").norm().expect("fits");
    let y = v;
    let o = settle(y.times(w[3]).expect("fits"));
    s = settle(s.plus(o).expect("fits"));
    let h = settle(s.times(w[4]).expect("fits"));
    let d = settle(h.times(w[5]).expect("fits"));
    settle(s.plus(d).expect("fits"))
}
