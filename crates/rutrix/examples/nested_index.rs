//! The nested tree with its children indexed three ways, priced in bytes and in nanoseconds
//! together: a linear vector, the same vector sorted with a binary search, and a bitmap of the
//! symbols that have a child plus a dense array of indices. Depth three and depth two, against
//! the flat tables at the same depth.
//!
//! Run: `cargo run --release --example nested_index`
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

fn bump(row: &mut Vec<(u8, u32)>, symbol: u8) {
    match row.iter_mut().find(|(seen, _)| *seen == symbol) {
        Some((_, count)) => *count += 1,
        None => row.push((symbol, 1)),
    }
}

struct Node {
    counts: Vec<(u8, u32)>,
    /// insertion order, which is what the plain tree walks
    children: Vec<(u8, u32)>,
    /// the same pairs sorted by symbol, for the binary search
    sorted: Vec<(u8, u32)>,
    /// which symbols have a child, one bit a symbol, and the slot each one sits in
    present: Vec<u64>,
    dense: Vec<u32>,
}

fn build_trie(train: &[u8], depth_max: usize, words: usize) -> Vec<Node> {
    let mut nodes: Vec<Node> = (0..1)
        .map(|_| Node {
            counts: Vec::new(),
            children: Vec::new(),
            sorted: Vec::new(),
            present: vec![0u64; words],
            dense: Vec::new(),
        })
        .collect();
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
                    nodes.push(Node {
                        counts: Vec::new(),
                        children: Vec::new(),
                        sorted: Vec::new(),
                        present: vec![0u64; words],
                        dense: Vec::new(),
                    });
                    let index = (nodes.len() - 1) as u32;
                    nodes[at].children.push((symbol, index));
                    index as usize
                }
            };
            bump(&mut nodes[child].counts, train[position]);
            at = child;
        }
    }
    for node in nodes.iter_mut() {
        node.sorted = node.children.clone();
        node.sorted.sort_by_key(|(symbol, _)| *symbol);
        for (symbol, _) in node.children.iter() {
            node.present[usize::from(*symbol) / 64] |= 1u64 << (*symbol % 64);
        }
        let mut order: Vec<usize> = (0..node.children.len()).collect();
        order.sort_by_key(|slot| node.children[*slot].0);
        node.dense = order.iter().map(|slot| *slot as u32).collect();
    }
    nodes
}

fn walk_linear(nodes: &[Node], bytes: &[u8], position: usize, depth: usize) -> usize {
    let mut at = 0usize;
    for step in 1..=depth {
        let symbol = bytes[position - step];
        match nodes[at].children.iter().find(|(seen, _)| *seen == symbol) {
            Some((_, index)) => at = *index as usize,
            None => break,
        }
    }
    at
}

fn walk_sorted(nodes: &[Node], bytes: &[u8], position: usize, depth: usize) -> usize {
    let mut at = 0usize;
    for step in 1..=depth {
        let symbol = bytes[position - step];
        let row = &nodes[at].sorted;
        let mut low = 0usize;
        let mut high = row.len();
        while low < high {
            let middle = (low + high) / 2;
            match row[middle].0.cmp(&symbol) {
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
                std::cmp::Ordering::Equal => {
                    at = row[middle].1 as usize;
                    break;
                }
            }
        }
        if low >= high {
            break;
        }
    }
    at
}

fn walk_bitmap(nodes: &[Node], bytes: &[u8], position: usize, depth: usize) -> usize {
    let mut at = 0usize;
    for step in 1..=depth {
        let symbol = usize::from(bytes[position - step]);
        let node = &nodes[at];
        let word = symbol / 64;
        let bit = 1u64 << (symbol % 64);
        if node.present[word] & bit == 0 {
            break;
        }
        let mut below = 0usize;
        for earlier in node.present.iter().take(word) {
            below += earlier.count_ones() as usize;
        }
        below += (node.present[word] & (bit - 1)).count_ones() as usize;
        at = node.children[node.dense[below] as usize].1 as usize;
    }
    at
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
    let words = vocab.div_ceil(64);

    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();
    let positions: Vec<usize> = (16..test.len()).step_by(4).collect();
    println!(
        "SPLIT|arabic_test.txt, every fourth position, {} positions|train arabic_train.txt|vocab {vocab}|measured",
        positions.len()
    );

    type Walker = (&'static str, fn(&[Node], &[u8], usize, usize) -> usize);
    let walkers: [Walker; 3] = [
        ("LINEAR", walk_linear),
        ("SORTED", walk_sorted),
        ("BITMAP", walk_bitmap),
    ];

    for depth_max in [3usize, 2] {
        let nodes = build_trie(&train, depth_max, words);
        for (label, walk) in walkers {
            let mut nll = 0f64;
            let mut hits = 0usize;
            let mut sink = 0u64;
            for position in &positions {
                let at = walk(&nodes, &test, *position, depth_max);
                let target = test[*position];
                let row = &nodes[at].counts;
                let total: u32 = row.iter().map(|(_, count)| *count).sum();
                let count = row
                    .iter()
                    .find(|(seen, _)| *seen == target)
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                nll += cost_of(count, total, unigram[usize::from(target)]);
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
                    hits += 1;
                }
                sink = sink.wrapping_add(u64::from(total));
            }
            let bits = nll / positions.len() as f64;
            let accuracy = 100.0 * hits as f64 / positions.len() as f64;
            // the walk with the cost only, five rounds, so the figure lines up with the ladder's
            // own and the machine's noise shows as a range rather than as a result
            let mut times: Vec<f64> = Vec::new();
            for _ in 0..5 {
                let started = std::time::Instant::now();
                let mut sink2 = 0u64;
                for position in &positions {
                    let at = walk(&nodes, &test, *position, depth_max);
                    let target = test[*position];
                    let row = &nodes[at].counts;
                    let total: u32 = row.iter().map(|(_, count)| *count).sum();
                    let count = row
                        .iter()
                        .find(|(seen, _)| *seen == target)
                        .map(|(_, count)| *count)
                        .unwrap_or(0);
                    sink2 = sink2.wrapping_add(u64::from(total)) + u64::from(count);
                    let _ = cost_of(count, total, unigram[usize::from(target)]);
                }
                times.push(started.elapsed().as_secs_f64() * 1e9 / positions.len() as f64);
                sink = sink.wrapping_add(sink2 % 7);
            }
            times.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
            println!(
                "NESTED-{label}|depth {depth_max}|{bits:.4} bits|{accuracy:.2}% accuracy|median {:.1} ns|range {:.1} to {:.1}|sink {sink}|measured",
                times[times.len() / 2],
                times[0],
                times[times.len() - 1]
            );
        }

        // the flat tables at the same depth
        let lengths: Vec<usize> = (1..=depth_max).rev().collect();
        let mut tables: Vec<std::collections::HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
        for length in &lengths {
            let mut table: std::collections::HashMap<u64, Vec<(u8, u32)>> =
                std::collections::HashMap::new();
            for position in *length..train.len() {
                bump(
                    table.entry(poly_key(&train[position - length..position])).or_default(),
                    train[position],
                );
            }
            tables.push(table);
        }
        let mut nll = 0f64;
        let mut hits = 0usize;
        let mut sink = 0u64;
        for position in &positions {
            let target = test[*position];
            let mut row = None;
            for (at, length) in lengths.iter().enumerate() {
                if let Some(found) = tables[at].get(&poly_key(&test[position - length..*position])) {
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
            nll += cost_of(count, total, unigram[usize::from(target)]);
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
                hits += 1;
            }
            sink = sink.wrapping_add(u64::from(total));
        }
        let mut times: Vec<f64> = Vec::new();
        for _ in 0..5 {
            let started = std::time::Instant::now();
            let mut sink2 = 0u64;
            for position in &positions {
                let target = test[*position];
                let mut row = None;
                for (at, length) in lengths.iter().enumerate() {
                    if let Some(found) = tables[at].get(&poly_key(&test[position - length..*position])) {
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
                sink2 = sink2.wrapping_add(u64::from(total)) + u64::from(count);
                let _ = cost_of(count, total, unigram[usize::from(target)]);
            }
            times.push(started.elapsed().as_secs_f64() * 1e9 / positions.len() as f64);
            sink = sink.wrapping_add(sink2 % 7);
        }
        times.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
        let bits = nll / positions.len() as f64;
        let accuracy = 100.0 * hits as f64 / positions.len() as f64;
        let mut entries = 0usize;
        let mut row_counts = 0usize;
        for table in tables.iter() {
            entries += table.len();
            for row in table.values() {
                row_counts += row.len();
            }
        }
        let payload = 8 * entries + 5 * row_counts;
        println!(
            "FLAT|depth {depth_max}|{bits:.4} bits|{accuracy:.2}% accuracy|median {:.1} ns|range {:.1} to {:.1}|{entries} entries|{payload} bytes payload|sink {sink}|measured",
            times[times.len() / 2],
            times[0],
            times[times.len() - 1]
        );

        // the same flat tables with a four byte key: three symbols of eight bits make twenty four
        // bits, so the key never needs eight bytes and the packed table keeps the flat read
        let mut packed: Vec<std::collections::HashMap<u32, Vec<(u8, u32)>>> = Vec::new();
        for length in &lengths {
            let mut table: std::collections::HashMap<u32, Vec<(u8, u32)>> =
                std::collections::HashMap::new();
            for position in *length..train.len() {
                bump(
                    table
                        .entry(poly_key(&train[position - length..position]) as u32)
                        .or_default(),
                    train[position],
                );
            }
            packed.push(table);
        }
        let mut packed_nll = 0f64;
        let mut packed_hits = 0usize;
        for position in &positions {
            let target = test[*position];
            let mut row = None;
            for (at, length) in lengths.iter().enumerate() {
                if let Some(found) =
                    packed[at].get(&(poly_key(&test[position - length..*position]) as u32))
                {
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
            packed_nll += cost_of(count, total, unigram[usize::from(target)]);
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
                packed_hits += 1;
            }
        }
        let mut packed_times: Vec<f64> = Vec::new();
        for _ in 0..5 {
            let started = std::time::Instant::now();
            let mut sink3 = 0u64;
            for position in &positions {
                let target = test[*position];
                let mut row = None;
                for (at, length) in lengths.iter().enumerate() {
                    if let Some(found) =
                        packed[at].get(&(poly_key(&test[position - length..*position]) as u32))
                    {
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
                sink3 = sink3.wrapping_add(u64::from(total)) + u64::from(count);
                let _ = cost_of(count, total, unigram[usize::from(target)]);
            }
            packed_times.push(started.elapsed().as_secs_f64() * 1e9 / positions.len() as f64);
        }
        packed_times.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
        let mut packed_entries = 0usize;
        let mut packed_counts = 0usize;
        for table in packed.iter() {
            packed_entries += table.len();
            for row in table.values() {
                packed_counts += row.len();
            }
        }
        let widest = packed
            .iter()
            .flat_map(|table| table.keys())
            .copied()
            .max()
            .unwrap_or(0);
        let packed_keys: std::collections::HashSet<u32> =
            packed.iter().flat_map(|table| table.keys().copied()).collect();
        let wide_keys: std::collections::HashSet<u64> = tables
            .iter()
            .flat_map(|table| table.keys().copied())
            .collect();
        println!(
            "KEYCHECK|vocab {vocab}|widest four byte key {widest}|fits in {} bits|distinct four byte keys {}|distinct eight byte keys {}|same {}|measured",
            u32::BITS - widest.leading_zeros(),
            packed_keys.len(),
            wide_keys.len(),
            packed_keys.len() == wide_keys.len()
        );
        println!(
            "FLAT32|depth {depth_max}|{:.4} bits|{:.2}% accuracy|median {:.1} ns|range {:.1} to {:.1}|{packed_entries} entries|{} bytes payload|measured",
            packed_nll / positions.len() as f64,
            100.0 * packed_hits as f64 / positions.len() as f64,
            packed_times[packed_times.len() / 2],
            packed_times[0],
            packed_times[packed_times.len() - 1],
            4 * packed_entries + 5 * packed_counts
        );

        // the bytes of each child index, counted: five for a linear pair, four for a dense index
        // because the symbol is in the bitmap, sixteen for the bitmap itself, and the hybrid that
        // pays for the bitmap only where a node has more than eight children
        let mut nodes_seen = 0usize;
        let mut count_pairs = 0usize;
        let mut child_pairs = 0usize;
        let mut big = 0usize;
        for node in &nodes {
            nodes_seen += 1;
            count_pairs += node.counts.len();
            child_pairs += node.children.len();
            if node.children.len() > 8 {
                big += 1;
            }
        }
        let counts_bytes = 5 * count_pairs;
        let linear = counts_bytes + 5 * child_pairs;
        let bitmap = counts_bytes + 8 * words * nodes_seen + 4 * child_pairs;
        let small_children: usize =
            nodes.iter().filter(|node| node.children.len() <= 8).map(|node| node.children.len()).sum();
        let hybrid =
            counts_bytes + 8 * words * big + 4 * (child_pairs - small_children) + 5 * small_children;
        println!(
            "MEMORY|depth {depth_max}|{nodes_seen} nodes|{count_pairs} counts|{child_pairs} children|linear {linear} bytes|sorted {linear} bytes|bitmap {bitmap} bytes|hybrid {hybrid} bytes|nodes over eight children {big}|measured"
        );
    }
}
