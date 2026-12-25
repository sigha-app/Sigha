//! The ladder as one tree instead of three tables: every context node carries its own
//! distribution over the next symbol and its children, so the shorter prefix is the node's own
//! parent on the same path rather than a separate table. Same estimator, so the bits and the
//! accuracy are the point of comparison, and so are the bytes and the nanoseconds.
//!
//! Run: `cargo run --release --example nested_cells`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

const POLY: u64 = 257;

fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

fn cost_of(count: u32, total: u32, prior: f64) -> f64 {
    -((f64::from(count) + prior) / (f64::from(total) + 1.0)).max(1e-12).log2()
}

/// One context: its counts of what followed, and the longer contexts that start with it.
#[derive(Default)]
struct Node {
    counts: Vec<(u8, u32)>,
    children: Vec<(u8, u32)>,
}

fn bump(row: &mut Vec<(u8, u32)>, symbol: u8) {
    match row.iter_mut().find(|(seen, _)| *seen == symbol) {
        Some((_, count)) => *count += 1,
        None => row.push((symbol, 1)),
    }
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let vocab = alphabet.len();

    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();

    let depth_max = 3usize;

    // the nested structure: one node a context, its children the contexts that prepend a symbol
    let mut nodes: Vec<Node> = vec![Node::default()];
    for position in 1..train.len() {
        let mut at = 0usize;
        for depth in 1..=depth_max {
            if depth > position {
                break;
            }
            let symbol = train[position - depth];
            let child = match nodes[at].children.iter().find(|(seen, _)| *seen == symbol) {
                Some((_, index)) => *index as usize,
                None => {
                    nodes.push(Node::default());
                    let index = (nodes.len() - 1) as u32;
                    nodes[at].children.push((symbol, index));
                    index as usize
                }
            };
            bump(&mut nodes[child].counts, train[position]);
            at = child;
        }
    }

    // the same estimator as three flat tables, which is what the ladder runs today
    let lengths = [3usize, 2, 1];
    let mut tables: Vec<std::collections::HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for length in lengths {
        let mut table: std::collections::HashMap<u64, Vec<(u8, u32)>> =
            std::collections::HashMap::new();
        for position in length..train.len() {
            bump(table.entry(poly_key(&train[position - length..position])).or_default(), train[position]);
        }
        tables.push(table);
    }

    // the walk: down the path as far as it goes, keeping the deepest node that answered
    let mut nested_nll = 0f64;
    let mut nested_hits = 0usize;
    let mut nested_levels = [0usize; 4];
    let mut nested_count = 0usize;
    let started_nested = std::time::Instant::now();
    let mut sink = 0u64;
    for position in (16..test.len()).step_by(4) {
        let target = test[position];
        let mut at = 0usize;
        let mut deepest = 0usize;
        for depth in 1..=depth_max {
            let symbol = test[position - depth];
            match nodes[at].children.iter().find(|(seen, _)| *seen == symbol) {
                Some((_, index)) => {
                    at = *index as usize;
                    deepest = depth;
                }
                None => break,
            }
        }
        let row = &nodes[at].counts;
        let total: u32 = row.iter().map(|(_, count)| *count).sum();
        let count = row
            .iter()
            .find(|(seen, _)| *seen == target)
            .map(|(_, count)| *count)
            .unwrap_or(0);
        nested_nll += cost_of(count, total, unigram[usize::from(target)]);
        let mut best = f64::INFINITY;
        let mut pick = usize::MAX;
        for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
            let seen = row
                .iter()
                .find(|(seen, _)| usize::from(*seen) == symbol)
                .map(|(_, count)| *count)
                .unwrap_or(0);
            let cost = cost_of(seen, total, *prior);
            if cost < best {
                best = cost;
                pick = symbol;
            }
        }
        if pick == usize::from(target) {
            nested_hits += 1;
        }
        nested_levels[deepest] += 1;
        nested_count += 1;
        sink = sink.wrapping_add(u64::from(total));
    }
    let nested_ns = started_nested.elapsed().as_secs_f64() * 1e9 / nested_count as f64;

    // the ladder on the three flat tables, on the same positions
    let mut flat_nll = 0f64;
    let mut flat_hits = 0usize;
    let mut flat_count = 0usize;
    let started_flat = std::time::Instant::now();
    let mut sink2 = 0u64;
    for position in (16..test.len()).step_by(4) {
        let target = test[position];
        let mut row = None;
        for (at, length) in lengths.iter().enumerate() {
            if let Some(found) = tables[at].get(&poly_key(&test[position - length..position])) {
                row = Some(found);
                break;
            }
        }
        let Some(row) = row else { continue };
        let total: u32 = row.iter().map(|(_, count)| *count).sum();
        let count = row
            .iter()
            .find(|(seen, _)| *seen == target)
            .map(|(_, count)| *count)
            .unwrap_or(0);
        flat_nll += cost_of(count, total, unigram[usize::from(target)]);
        let mut best = f64::INFINITY;
        let mut pick = usize::MAX;
        for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
            let seen = row
                .iter()
                .find(|(seen, _)| usize::from(*seen) == symbol)
                .map(|(_, count)| *count)
                .unwrap_or(0);
            let cost = cost_of(seen, total, *prior);
            if cost < best {
                best = cost;
                pick = symbol;
            }
        }
        if pick == usize::from(target) {
            flat_hits += 1;
        }
        flat_count += 1;
        sink2 = sink2.wrapping_add(u64::from(total));
    }
    let flat_ns = started_flat.elapsed().as_secs_f64() * 1e9 / flat_count as f64;

    // the same two walks with the cost only, so the nanoseconds line up with the ladder's own
    // figure, which does not predict a symbol
    let started_cost_nested = std::time::Instant::now();
    let mut sink3 = 0u64;
    for position in (16..test.len()).step_by(4) {
        let target = test[position];
        let mut at = 0usize;
        for depth in 1..=depth_max {
            let symbol = test[position - depth];
            match nodes[at].children.iter().find(|(seen, _)| *seen == symbol) {
                Some((_, index)) => at = *index as usize,
                None => break,
            }
        }
        let row = &nodes[at].counts;
        let total: u32 = row.iter().map(|(_, count)| *count).sum();
        let count = row
            .iter()
            .find(|(seen, _)| *seen == target)
            .map(|(_, count)| *count)
            .unwrap_or(0);
        sink3 = sink3.wrapping_add(u64::from(total)) + count as u64;
        let _ = cost_of(count, total, unigram[usize::from(target)]);
    }
    let nested_cost_ns = started_cost_nested.elapsed().as_secs_f64() * 1e9 / nested_count as f64;
    let started_cost_flat = std::time::Instant::now();
    let mut sink4 = 0u64;
    for position in (16..test.len()).step_by(4) {
        let target = test[position];
        let mut row = None;
        for (at, length) in lengths.iter().enumerate() {
            if let Some(found) = tables[at].get(&poly_key(&test[position - length..position])) {
                row = Some(found);
                break;
            }
        }
        let Some(row) = row else { continue };
        let total: u32 = row.iter().map(|(_, count)| *count).sum();
        let count = row
            .iter()
            .find(|(seen, _)| *seen == target)
            .map(|(_, count)| *count)
            .unwrap_or(0);
        sink4 = sink4.wrapping_add(u64::from(total)) + count as u64;
        let _ = cost_of(count, total, unigram[usize::from(target)]);
    }
    let flat_cost_ns = started_cost_flat.elapsed().as_secs_f64() * 1e9 / flat_count as f64;
    println!(
        "COSTONLY|nested {nested_cost_ns:.1} ns a position|flat {flat_cost_ns:.1} ns a position|sinks {sink3} {sink4}|measured"
    );

    // the bytes, counted rather than estimated: five for a symbol and its count, eight for a
    // table's key, and one child entry per node except the root
    let mut node_count = 0usize;
    let mut node_counts = 0usize;
    let mut node_children = 0usize;
    for node in &nodes {
        node_count += 1;
        node_counts += node.counts.len();
        node_children += node.children.len();
    }
    let nested_payload = 5 * (node_counts + node_children);
    let mut flat_entries = 0usize;
    let mut flat_counts = 0usize;
    for table in &tables {
        flat_entries += table.len();
        for row in table.values() {
            flat_counts += row.len();
        }
    }
    let flat_payload = 8 * flat_entries + 5 * flat_counts;
    println!(
        "SPLIT|arabic_test.txt, every fourth position, {nested_count} positions|train arabic_train.txt|depth {depth_max}|measured"
    );
    println!(
        "NESTED|{:.4} bits|{:.2}% accuracy|levels one {} two {} three {}|{nested_ns:.1} ns a position|sink {sink}|measured",
        nested_nll / nested_count as f64,
        100.0 * nested_hits as f64 / nested_count as f64,
        nested_levels[1], nested_levels[2], nested_levels[3],
    );
    println!(
        "FLAT|{:.4} bits|{:.2}% accuracy|{flat_ns:.1} ns a position|sink {sink2}|measured",
        flat_nll / flat_count as f64,
        100.0 * flat_hits as f64 / flat_count as f64
    );
    println!(
        "MEMORY|nested {node_count} nodes, {node_counts} counts, {node_children} children, {nested_payload} bytes payload|flat {flat_entries} entries, {flat_counts} counts, {flat_payload} bytes payload|ratio {:.3}|measured",
        nested_payload as f64 / flat_payload as f64
    );
}
