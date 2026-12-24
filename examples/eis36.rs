//! The state as six numbers: thirty-six bits, the identity that closes it, one modulus at the
//! end, four windows a lane, and the answer the evidence can carry.

use std::collections::HashSet;

use rutrix::algebra::det;
use rutrix::eis::Eis;
use rutrix::pattern::{measure, verify, Pass, Table};

/// The Gram determinant over the Eisenstein ring: `G_ij = s_i · conj(s_j)`, three by three.
///
/// The state is three elements of `Z[w]`, so the module they live in has rank three over the
/// ring, and three of them can be independent. The determinant is real because the matrix is
/// hermitian, and it is zero exactly when the three are dependent over the ring.
fn gram_det(states: &[(i64, i64)]) -> Option<Eis> {
    let points: Vec<Eis> = states.iter().map(|(a, b)| Eis::new(*a, *b)).collect();
    let mut g = [[Eis::ZERO; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            g[i][j] = points[i].checked_mul(points[j].conj()?)?;
        }
    }
    let c00 = g[1][1].checked_mul(g[2][2])?.checked_sub(g[1][2].checked_mul(g[2][1])?)?;
    let c01 = g[1][0].checked_mul(g[2][2])?.checked_sub(g[1][2].checked_mul(g[2][0])?)?;
    let c02 = g[1][0].checked_mul(g[2][1])?.checked_sub(g[1][1].checked_mul(g[2][0])?)?;
    g[0][0]
        .checked_mul(c00)?
        .checked_sub(g[0][1].checked_mul(c01)?)?
        .checked_add(g[0][2].checked_mul(c02)?)
}

const WIDTH: usize = 16;
const LANES: usize = 4;

fn per_read<F: Fn(u64) -> Option<u8>>(read: F, keys: &[u64], reps: usize) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..reps {
        let started = std::time::Instant::now();
        let mut acc = 0usize;
        for key in keys {
            if let Some(byte) = read(*key) {
                acc = acc.wrapping_add(usize::from(byte));
            }
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / keys.len() as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    best
}

fn per_window<F: Fn(&[u32]) -> u64>(f: F, windows: &[Vec<u32>], reps: usize) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..reps {
        let started = std::time::Instant::now();
        let mut acc = 0u64;
        for window in windows {
            acc ^= f(window);
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / windows.len() as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    best
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let pass = Pass::new(3);
    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect()
    };

    let mut pairs: Vec<(u64, u8)> = Vec::new();
    let mut top_raw = 0i64;
    let mut distinct_windows: HashSet<Vec<u32>> = HashSet::new();
    for start in 0..train.len().saturating_sub(WIDTH) {
        let window = tokens(&train, start);
        pairs.push((pass.pattern(&window), train[start + WIDTH]));
        distinct_windows.insert(window.clone());
        for coordinate in 0..3 {
            let (a, b) = pass.raw(&window, coordinate);
            top_raw = top_raw.max(a.abs()).max(b.abs());
        }
    }
    let mut test_pairs: Vec<(u64, u8)> = Vec::new();
    for start in 0..test.len().saturating_sub(WIDTH) {
        let window = tokens(&test, start);
        test_pairs.push((pass.pattern(&window), test[start + WIDTH]));
    }

    let mut tally = [0usize; 256];
    for start in 0..train.len().saturating_sub(WIDTH) {
        tally[usize::from(train[start + WIDTH - 1])] += 1;
    }
    let common = tally
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
        .0 as u8;

    let distinct_keys: HashSet<u64> = pairs.iter().map(|p| p.0).collect();
    let table = Table::build(pairs);

    let total = test_pairs.len();
    let mut right = 0usize;
    for (key, truth) in &test_pairs {
        if table.read(*key) == Some(*truth) || (table.read(*key).is_none() && *truth == common) {
            right += 1;
        }
    }
    println!(
        "cells {}, counters {}, bytes {}; total {right}/{total} = {:.2}%; max raw {top_raw}",
        table.len(),
        table.entries(),
        table.bytes(),
        100.0 * right as f64 / total as f64
    );
    println!(
        "collisions: {} distinct windows, {} distinct keys, {} windows sharing a key",
        distinct_windows.len(),
        distinct_keys.len(),
        distinct_windows.len() - distinct_keys.len()
    );

    for floor in [2u16, 3, 5] {
        let mut answered = 0usize;
        let mut correct = 0usize;
        for (key, truth) in &test_pairs {
            if let Some((byte, top, _)) = table.read_evidence(*key)
                && top >= floor
            {
                answered += 1;
                if byte == *truth {
                    correct += 1;
                }
            }
        }
        println!(
            "count >= {floor}: says nothing on {:.2}%, answers {:.2}% of the windows, right {:.2}% of the answers",
            100.0 * (total - answered) as f64 / total as f64,
            100.0 * answered as f64 / total as f64,
            100.0 * correct as f64 / answered.max(1) as f64
        );
    }
    for ratio in [0.5f64, 0.6, 0.75] {
        let mut answered = 0usize;
        let mut correct = 0usize;
        for (key, truth) in &test_pairs {
            if let Some((byte, top, cell)) = table.read_evidence(*key)
                && f64::from(top) / f64::from(cell.max(1)) >= ratio
            {
                answered += 1;
                if byte == *truth {
                    correct += 1;
                }
            }
        }
        println!(
            "top/cell >= {ratio:.2}: says nothing on {:.2}%, answers {:.2}%, right {:.2}%",
            100.0 * (total - answered) as f64 / total as f64,
            100.0 * answered as f64 / total as f64,
            100.0 * correct as f64 / answered.max(1) as f64
        );
    }

    let keys: Vec<u64> = test_pairs.iter().map(|p| p.0).collect();
    let mut witnesses: Vec<(u8, rutrix::pattern::Witness)> = Vec::new();
    let mut verified = 0usize;
    let mut failed = 0usize;
    let mut bytes_sum = 0usize;
    let mut bytes_max = 0usize;
    for key in &keys {
        if let Some((value, witness)) = table.read_with_witness(*key) {
            bytes_sum += witness.bytes();
            bytes_max = bytes_max.max(witness.bytes());
            if verify(value, &witness) {
                verified += 1;
            } else {
                failed += 1;
            }
            witnesses.push((value, witness));
        }
    }
    let started = std::time::Instant::now();
    let mut made = 0usize;
    for key in &keys {
        if table.read_with_witness(*key).is_some() {
            made += 1;
        }
    }
    let witness_cycles = started.elapsed().as_secs_f64() * 2.7e9 / keys.len() as f64;
    let started = std::time::Instant::now();
    let mut good = 0usize;
    for (value, witness) in &witnesses {
        if verify(*value, witness) {
            good += 1;
        }
    }
    let verify_cycles = started.elapsed().as_secs_f64() * 2.7e9 / witnesses.len() as f64;
    std::hint::black_box((made, good));
    println!(
        "witness: {verified} verified, {failed} failed; {witness_cycles:.0} cycles to build, {verify_cycles:.0} to verify; {} bytes mean, {bytes_max} max",
        bytes_sum / witnesses.len().max(1)
    );

    let read = per_read(|k| table.read(k), &keys, 5);
    let windows: Vec<Vec<u32>> = (0..test.len().saturating_sub(WIDTH)).map(|s| tokens(&test, s)).collect();
    let mut candidate_hit = 0usize;
    let mut candidate_some = 0usize;
    for (index, window) in windows.iter().enumerate() {
        let truth = test[index + WIDTH];
        let candidates = pass.identity_candidates(window);
        if candidates.contains(&Some(truth)) {
            candidate_hit += 1;
        }
        if candidates.iter().any(Option::is_some) {
            candidate_some += 1;
        }
    }
    println!(
        "identity candidates: the true byte is among the three on {candidate_hit}/{}, a candidate exists on {candidate_some}",
        windows.len()
    );

    let scalar = per_window(|w| pass.pattern(w), &windows, 3);
    let mut batches: Vec<[[u32; WIDTH]; LANES]> = Vec::new();
    for group in windows.as_chunks::<LANES>().0 {
        let mut batch = [[0u32; WIDTH]; LANES];
        for (lane, window) in group.iter().enumerate() {
            for (slot, value) in batch[lane].iter_mut().zip(window.iter()) {
                *slot = *value;
            }
        }
        batches.push(batch);
    }
    let mut lanes_best = f64::INFINITY;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        let mut acc = 0u64;
        for batch in &batches {
            for key in pass.pattern_lanes(batch) {
                acc ^= key;
            }
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / (batches.len() * LANES) as f64;
        std::hint::black_box(acc);
        lanes_best = lanes_best.min(cycles);
    }
    let parallel = |states: &[(i64, i64)]| -> bool {
        let points: Vec<Eis> = states.iter().map(|(a, b)| Eis::new(*a, *b)).collect();
        det(points[0], points[1]) == Some(0)
            || det(points[1], points[2]) == Some(0)
            || det(points[0], points[2]) == Some(0)
    };
    let mut flat = 0usize;
    let mut real_det = 0usize;
    let mut pair_flat = 0usize;
    let mut checked = 0usize;
    let mut zero_answered = 0usize;
    let mut zero_right = 0usize;
    let mut live_answered = 0usize;
    let mut live_right = 0usize;
    let mut par_answered = 0usize;
    let mut par_right = 0usize;
    let mut full_answered = 0usize;
    let mut full_right = 0usize;
    for (index, window) in windows.iter().enumerate() {
        let states = pass.states(window);
        let determinant = gram_det(&states);
        let is_zero = determinant == Some(Eis::ZERO);
        if is_zero {
            flat += 1;
        }
        if determinant.is_some_and(|d| d.b == 0) {
            real_det += 1;
        }
        let parallel_here = parallel(&states);
        if parallel_here {
            pair_flat += 1;
        }
        checked += 1;
        let (key, truth) = test_pairs[index];
        let answered =
            table.read(key) == Some(truth) || (table.read(key).is_none() && truth == common);
        if parallel_here {
            par_answered += 1;
            if answered {
                par_right += 1;
            }
        } else {
            full_answered += 1;
            if answered {
                full_right += 1;
            }
        }
        if is_zero {
            zero_answered += 1;
            if answered {
                zero_right += 1;
            }
        } else {
            live_answered += 1;
            if answered {
                live_right += 1;
            }
        }
    }
    let mut train_parallel = 0usize;
    for start in 0..train.len().saturating_sub(WIDTH) {
        if parallel(&pass.states(&tokens(&train, start))) {
            train_parallel += 1;
        }
    }
    println!(
        "parallel pair: {pair_flat}/{checked} test windows ({:.2}%), {train_parallel} of {} train windows ({:.2}%); accuracy {:.2}% on the parallel ones and {:.2}% on the rest",
        100.0 * pair_flat as f64 / checked as f64,
        train.len().saturating_sub(WIDTH),
        100.0 * train_parallel as f64 / train.len().saturating_sub(WIDTH) as f64,
        100.0 * par_right as f64 / par_answered.max(1) as f64,
        100.0 * full_right as f64 / full_answered.max(1) as f64
    );
    let started = std::time::Instant::now();
    let mut acc = 0i64;
    for window in &windows {
        acc = acc.wrapping_add(gram_det(&pass.states(window)).map_or(0, |d| d.a));
    }
    let gram_cycles = started.elapsed().as_secs_f64() * 2.7e9 / windows.len() as f64;
    std::hint::black_box(acc);
    println!(
        "gram over Z[w]: {flat}/{checked} windows with det = 0, {real_det}/{checked} with a real determinant, {gram_cycles:.0} cycles a window"
    );
    println!(
        "accuracy: {:.2}% on the det = 0 windows ({zero_answered}), {:.2}% on the rest ({live_answered})",
        100.0 * zero_right as f64 / zero_answered.max(1) as f64,
        100.0 * live_right as f64 / live_answered.max(1) as f64
    );

    println!(
        "read {read:.0} cycles; pass {scalar:.0} cycles a window scalar, {lanes_best:.0} in lanes of {LANES} ({:.1}x)",
        scalar / lanes_best
    );

    let report = measure(&train, &test, 3);
    println!(
        "real path: {} of {} ({:.2}%), answered {}",
        report.right(),
        report.total(),
        100.0 * report.right() as f64 / report.total() as f64,
        report.answered()
    );
}
