//! The model: a state in the dual Eisenstein ring, a pattern in bits, and a readout that is a
//! match or a fallback.
//!
//! The pass is [`pass`], the table is [`Table`], and the measurement is [`measure`].


use crate::algebra::Dual;
use crate::eis::Eis;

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

/// What a measurement on a held-out text says.
#[derive(Clone, Copy, Debug, Default)]
pub struct Report {
    /// Windows that found their pattern exactly.
    pub exact: usize,
    /// Of those, the ones the counters answered right.
    pub exact_right: usize,
    /// Windows that fell back to the most common byte.
    pub fallback: usize,
    /// Of those, the ones the fallback answered right.
    pub fallback_right: usize,
}

impl Report {
    /// Windows right.
    pub fn right(&self) -> usize {
        self.exact_right + self.fallback_right
    }
    /// Windows seen.
    pub fn total(&self) -> usize {
        self.exact + self.fallback
    }
}

/// Measure the model on a held-out text: build the table from `train`, then answer every
/// window of `test` - the pattern's own counters where the pattern is known, and the most
/// common byte of the training text where it is not.
pub fn measure(train: &[u8], test: &[u8], lanes: usize) -> Report {
    let corpus = train.to_vec();
    let mut windows = Vec::new();
    for start in 0..corpus.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = corpus[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        windows.push((tokens, usize::from(corpus[start + WIDTH])));
    }
    let mut held: Vec<(Vec<u32>, usize)> = Vec::new();
    for start in 0..test.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = test[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        held.push((tokens, usize::from(test[start + WIDTH])));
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
    let test: Vec<&(Vec<u32>, usize)> = held.iter().collect();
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

    Report {
        exact,
        exact_right: exact_hits,
        fallback: near,
        fallback_right: near_hits,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A text the test builds itself: no fixture, no file, and the same bytes every run.
    fn corpus() -> (Vec<u8>, Vec<u8>) {
        let mut train = Vec::new();
        for _ in 0..40 {
            train.extend_from_slice(b"the pattern is the same every time. ");
        }
        let mut test = Vec::new();
        for _ in 0..3 {
            test.extend_from_slice(b"the pattern is the same every time. ");
        }
        // bytes the training text never carries, so the fallback is exercised and not only
        // the exact path
        test.extend_from_slice(&[
            0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87, 0x78, 0x69, 0x5A, 0x4B, 0x3C, 0x2D,
            0x1E, 0x0F, 0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87,
        ]);
        (train, test)
    }

    /// The reading is the answer: the counts, both paths, and how many the model gets right.
    ///
    /// The numbers are exact on purpose. A change to the pattern's bits, the table's keys, the
    /// settle, or the fallback moves one of them, and this is the test that says so.
    #[test]
    fn the_reading_is_the_number_it_was_measured_to_be() {
        let (train, test) = corpus();
        let r = measure(&train, &test, 1);
        assert_eq!(r.exact, 93, "windows whose pattern the table knows");
        assert_eq!(r.exact_right, 92, "of those, the ones answered right");
        assert_eq!(r.fallback, 23, "windows that fell back");
        assert_eq!(r.fallback_right, 0, "of those, the ones answered right");
        assert_eq!(r.right(), 92, "windows right");
        assert_eq!(r.total(), 116, "windows seen");
    }

    /// The same text twice is the same answer twice: the pass carries no clock and no state
    /// between runs.
    #[test]
    fn the_same_text_is_the_same_answer() {
        let (train, test) = corpus();
        let first = measure(&train, &test, 1);
        let second = measure(&train, &test, 1);
        assert_eq!(first.exact, second.exact);
        assert_eq!(first.exact_right, second.exact_right);
        assert_eq!(first.fallback, second.fallback);
        assert_eq!(first.fallback_right, second.fallback_right);
        assert_eq!(first.right(), second.right());
        assert_eq!(first.total(), second.total());
    }

    /// A window shorter than the width reads nothing, and says so with zeroes rather than a
    /// guess.
    #[test]
    fn a_text_shorter_than_the_width_reads_nothing() {
        let r = measure(b"short", b"short", 1);
        assert_eq!(r.total(), 0, "no window fits");
        assert_eq!(r.right(), 0);
    }
}
