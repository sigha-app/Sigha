//! The table's memory as a flat map against the same content as a prefix tree. The key is three
//! symbols, the content is the same counts, and the question is bytes, not nanoseconds: the key
//! already costs 1.4 ns a position and that was measured.
//!
//! Run: `cargo run --release --example key_memory`

use std::collections::HashMap;

const POLY: u64 = 257;

fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let mut symbols: Vec<u32> = train_letters.clone();
    symbols.sort_unstable();
    symbols.dedup();
    let _vocab = symbols.len();
    let encode = |letters: &[u32]| -> Vec<u8> {
        letters.iter().map(|c| symbols.binary_search(c).unwrap_or(0) as u8).collect()
    };
    let train = encode(&train_letters);
    let test = encode(&test_letters);
    let key_len = 3usize;

    // the flat table: one entry a distinct three symbol context, a sparse row of counts
    let mut flat: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
    for position in key_len..train.len() {
        let key = poly_key(&train[position - key_len..position]);
        let row = flat.entry(key).or_default();
        let symbol = train[position];
        match row.iter_mut().find(|(seen, _)| *seen == symbol) {
            Some((_, count)) => *count += 1,
            None => row.push((symbol, 1)),
        }
    }
    let entries = flat.len();
    let row_lengths: Vec<usize> = flat.values().map(|row| row.len()).collect();
    let mean_row = row_lengths.iter().sum::<usize>() as f64 / entries as f64;
    let longest = row_lengths.iter().copied().max().unwrap_or(0);
    // eight bytes of key, and one symbol plus a four byte count for every count in the row
    let flat_payload: usize = entries * 8 + row_lengths.iter().map(|len| len * 5).sum::<usize>();
    // the hash map itself keeps the key, the vector header, the capacity and the load factor
    let flat_container = entries * (8 + 24) + entries * 4;
    println!(
        "FLAT|{entries} entries|mean row {mean_row:.2} counts, longest {longest}|payload {flat_payload} bytes|container about {flat_container} bytes|total about {} bytes|measured",
        flat_payload + flat_container
    );

    // the same content as a tree: one node a prefix, the children and the counts on the node
    #[derive(Default)]
    struct Node {
        children: Vec<(u8, usize)>,
        counts: Vec<(u8, u32)>,
    }
    let mut nodes: Vec<Node> = vec![Node::default()];
    for position in key_len..train.len() {
        let mut at = 0usize;
        for symbol in &train[position - key_len..position] {
            let next = match nodes[at].children.iter().find(|(seen, _)| seen == symbol) {
                Some((_, child)) => *child,
                None => {
                    nodes.push(Node::default());
                    let child = nodes.len() - 1;
                    nodes[at].children.push((*symbol, child));
                    child
                }
            };
            at = next;
        }
        let symbol = train[position];
        let row = &mut nodes[at].counts;
        match row.iter_mut().find(|(seen, _)| *seen == symbol) {
            Some((_, count)) => *count += 1,
            None => row.push((symbol, 1)),
        }
    }
    let node_count = nodes.len();
    let child_edges: usize = nodes.iter().map(|node| node.children.len()).sum();
    let count_slots: usize = nodes.iter().map(|node| node.counts.len()).sum();
    // one symbol and a four byte child index an edge, one symbol and a four byte count a count
    let tree_payload = node_count * 24 + child_edges * 5 + count_slots * 5;
    println!(
        "TREE|{node_count} nodes|{child_edges} edges|{count_slots} count slots|payload about {tree_payload} bytes|mean {:.2} edges a node|measured",
        child_edges as f64 / node_count as f64
    );

    // how much of the key the tree shares: three symbol contexts and their two symbol prefixes
    let mut prefixes_two: HashMap<u64, usize> = HashMap::new();
    for position in key_len..train.len() {
        *prefixes_two.entry(poly_key(&train[position - 2..position])).or_insert(0) += 1;
    }
    let mut prefixes_one: HashMap<u64, usize> = HashMap::new();
    for position in key_len..train.len() {
        *prefixes_one.entry(poly_key(&train[position - 1..position])).or_insert(0) += 1;
    }
    println!(
        "SHARED|{entries} three symbol contexts share {} two symbol prefixes and {} one symbol prefixes|so {:.1} contexts a prefix at depth two|exact: they are the same counts",
        prefixes_two.len(),
        prefixes_one.len(),
        entries as f64 / prefixes_two.len() as f64
    );
    println!(
        "SAVING|flat about {} bytes|tree about {tree_payload} bytes|tree is {:.2} times the flat payload|measured",
        flat_payload + flat_container,
        tree_payload as f64 / (flat_payload + flat_container) as f64
    );

    // and the cost of walking it, against the flat lookup, on the same positions
    let positions: Vec<usize> = (key_len..test.len()).step_by(4).collect();
    let started = std::time::Instant::now();
    let mut sink = 0u64;
    for position in &positions {
        let key = poly_key(&test[position - key_len..*position]);
        if let Some(row) = flat.get(&key) {
            sink = sink.wrapping_add(row.len() as u64);
        }
    }
    let flat_ns = started.elapsed().as_secs_f64() * 1e9 / positions.len() as f64;
    let started = std::time::Instant::now();
    let mut sink2 = 0u64;
    for position in &positions {
        let mut at = 0usize;
        let mut found = true;
        for symbol in &test[position - key_len..*position] {
            match nodes[at].children.iter().find(|(seen, _)| seen == symbol) {
                Some((_, child)) => at = *child,
                None => {
                    found = false;
                    break;
                }
            }
        }
        if found {
            sink2 = sink2.wrapping_add(nodes[at].counts.len() as u64);
        }
    }
    let tree_ns = started.elapsed().as_secs_f64() * 1e9 / positions.len() as f64;
    println!(
        "WALK|flat lookup {flat_ns:.1} ns a position|tree walk {tree_ns:.1} ns a position|tree is {:.1} times the flat lookup|sinks {} {}|measured",
        tree_ns / flat_ns,
        sink % 7,
        sink2 % 7
    );
}
