//! The state-merge sweep: how much of a k-gram table can be given up, and what the held-out
//! perplexity pays for it - under the candidate set a build can actually afford.
//!
//! The corpus is this repository's own text, so the probe needs no download and anyone can
//! re-run it: every `.rs`, `.md` and `.proofs` under `crates/`, `docs/` and `gates/` in sorted
//! path order, lowercased to `a-z` and spaces, cut at 4,000,000 characters.
//!
//! Nothing here is pinned. The sweep prints what it measured, and `gates/probes.tsv` only
//! checks that it ran: a perplexity or a timing written into a table is a number with a shelf
//! life, and this probe exists to be re-measured.
//!
//! Two things make it a measurement of the rule a build can use rather than of an ideal one.
//!
//! **Candidates.** Merging every pair of states is single-linkage over the whole table, and it
//! costs O(n^2) distances: 1.41e9 at 53,096 states, which no build runs. The sweep therefore
//! merges only states that share a suffix of length `k-1` or `k-2` - the neighbours the table
//! already puts next to each other - and prints the pair count it actually compared. On
//! 53,096 states that is 126,810 pairs at `k-1` instead of 1.41e9.
//!
//! **Budget.** A build keeps the top `M` states by count and falls back to the unigram for
//! the rest, so the sweep measures at M = 10,000 and 100,000 as well as at every state it saw.
//!
//! Every configuration prints how often a state was observed before it prints a table, and a
//! configuration whose median state was seen once refuses to report. Merging states seen once
//! compares noise to noise: on 4,886 characters every configuration had a median of one or two
//! observations, and the "no cheap point at k=6" that corpus produced did not survive a larger
//! one.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

const CAP: usize = 4_000_000;
const THRESHOLDS: [f64; 7] = [0.0, 0.2, 0.4, 0.6, 0.8, 1.0, 1.4];
const BUDGETS: [usize; 3] = [10_000, 100_000, usize::MAX];

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = match fs::read_dir(dir) {
        Ok(rd) => rd.filter_map(|e| e.ok()).map(|e| e.path()).collect(),
        Err(_) => return,
    };
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name.starts_with('.') || name == "target" || name == "models" {
            continue;
        }
        if p.is_dir() {
            collect(&p, out);
        } else if let Some(ext) = p.extension().and_then(|s| s.to_str()) {
            if matches!(ext, "rs" | "md" | "proofs") {
                out.push(p);
            }
        }
    }
}

/// The corpus and the number of files it came from.
fn corpus(root: &Path) -> (Vec<char>, usize) {
    let mut files = Vec::new();
    for sub in ["crates", "docs", "gates"] {
        collect(&root.join(sub), &mut files);
    }
    for name in ["README.md", "CLAUDE.md", "AGENTS.md"] {
        let p = root.join(name);
        if p.is_file() {
            files.push(p);
        }
    }
    files.sort();
    let mut text: Vec<char> = Vec::with_capacity(CAP);
    let mut used = 0usize;
    for f in &files {
        if text.len() >= CAP {
            break;
        }
        let Ok(bytes) = fs::read(f) else { continue };
        let Ok(s) = String::from_utf8(bytes) else { continue };
        for ch in s.chars().flat_map(|c| c.to_lowercase()) {
            if ch.is_ascii_lowercase() || ch == ' ' {
                text.push(ch);
                if text.len() >= CAP {
                    break;
                }
            }
        }
        used += 1;
    }
    (text, used)
}

struct Table {
    alphabet: usize,
    k: usize,
    slot: HashMap<Vec<usize>, usize>,
    grams: Vec<Vec<usize>>,
    counts: Vec<Vec<u32>>,
    states: Vec<Vec<f64>>,
    held: Vec<usize>,
    unigram: Vec<f64>,
}

fn build(text: &[char], alphabet: usize, k: usize) -> Table {
    // 3/5 of the corpus in integers: a float round-trip here is a cast that needs a
    // reason in casts.txt, and integer division needs none.
    let cut = text.len() * 3 / 5;
    let (train_chars, held_chars) = text.split_at(cut);

    let mut freq: HashMap<char, usize> = HashMap::new();
    for ch in train_chars {
        *freq.entry(*ch).or_insert(0) += 1;
    }
    let mut symbols: Vec<(usize, char)> = freq.into_iter().map(|(c, n)| (n, c)).collect();
    symbols.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    let index: HashMap<char, usize> = symbols
        .iter()
        .take(alphabet)
        .enumerate()
        .map(|(i, (_, c))| (*c, i))
        .collect();

    let enc = |chars: &[char]| -> Vec<usize> {
        chars.iter().filter_map(|c| index.get(c).copied()).collect()
    };
    let train = enc(train_chars);
    let held = enc(held_chars);

    let mut slot: HashMap<Vec<usize>, usize> = HashMap::new();
    let mut grams: Vec<Vec<usize>> = Vec::new();
    let mut counts: Vec<Vec<u32>> = Vec::new();
    for i in 0..train.len().saturating_sub(k) {
        let gram = train[i..i + k].to_vec();
        let id = *slot.entry(gram.clone()).or_insert_with(|| {
            grams.push(gram);
            counts.push(vec![0; alphabet + 1]);
            counts.len() - 1
        });
        counts[id][train[i + k]] += 1;
    }

    let mut unigram = vec![0.0f64; alphabet + 1];
    for s in &train {
        unigram[*s] += 1.0;
    }
    let total: f64 = unigram.iter().sum();
    let unigram: Vec<f64> = unigram
        .iter()
        .map(|u| (u + 0.5) / (total + 0.5 * (alphabet + 1) as f64))
        .collect();

    let states: Vec<Vec<f64>> = counts
        .iter()
        .map(|c| {
            let s: f64 = c.iter().map(|v| *v as f64).sum();
            c.iter().map(|v| *v as f64 / s).collect()
        })
        .collect();

    Table { alphabet, k, slot, grams, counts, states, held, unigram }
}

fn find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

/// The states a budget keeps: the `budget` most observed, ties broken by the order the table
/// built them in, so the answer does not depend on a hash order.
fn keep_by_budget(table: &Table, budget: usize) -> Vec<bool> {
    let n = table.counts.len();
    let mut keep = vec![false; n];
    if budget >= n {
        keep.iter_mut().for_each(|k| *k = true);
        return keep;
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|i| std::cmp::Reverse(table.counts[*i].iter().map(|v| *v as u64).sum::<u64>()));
    for i in order.into_iter().take(budget) {
        keep[i] = true;
    }
    keep
}

/// Merging is order-free: an edge joins two states whose distributions are within `t`, and the
/// blocks are the connected components of that graph, so the greedy loop is the same partition
/// as unioning a sorted edge list. What the candidate set changes is which edges exist at all:
/// only states that share a suffix of length `m` are compared.
fn components(table: &Table, keep: &[bool], t: f64, m: usize) -> (Vec<usize>, usize) {
    let n = table.grams.len();
    let mut parent: Vec<usize> = (0..n).collect();
    let mut groups: HashMap<&[usize], Vec<usize>> = HashMap::new();
    for i in 0..n {
        if keep[i] {
            let gram = &table.grams[i];
            groups.entry(&gram[gram.len() - m..]).or_default().push(i);
        }
    }
    let mut pairs = 0usize;
    for members in groups.values() {
        for a in 0..members.len() {
            for b in (a + 1)..members.len() {
                let (i, j) = (members[a], members[b]);
                pairs += 1;
                if find(&mut parent, i) == find(&mut parent, j) {
                    continue;
                }
                let d: f64 = table.states[i]
                    .iter()
                    .zip(&table.states[j])
                    .map(|(x, y)| (x - y).abs())
                    .sum();
                if d < t {
                    let ri = find(&mut parent, i);
                    let rj = find(&mut parent, j);
                    parent[rj] = ri;
                }
            }
        }
    }
    (parent, pairs)
}

fn perplexity(table: &Table, keep: &[bool], parent: &[usize]) -> f64 {
    let alphabet = table.alphabet;
    let k = table.k;
    let n = table.counts.len();
    let mut cell: HashMap<usize, Vec<f64>> = HashMap::new();
    for i in 0..n {
        if !keep[i] {
            continue;
        }
        let root = parent[i];
        let slot = cell.entry(root).or_insert_with(|| vec![0.0; alphabet + 1]);
        for (j, v) in table.counts[i].iter().enumerate() {
            slot[j] += *v as f64;
        }
    }
    let totals: HashMap<usize, f64> = cell.iter().map(|(r, c)| (*r, c.iter().sum())).collect();

    let mut nll = 0.0f64;
    let mut seen = 0usize;
    for i in 0..table.held.len().saturating_sub(k) {
        let next = table.held[i + k];
        let (count, sum) = match table.slot.get(&table.held[i..i + k]) {
            Some(id) if keep[*id] => (cell[&parent[*id]][next], totals[&parent[*id]]),
            _ => (table.unigram[next] * 1000.0, 1000.0),
        };
        let p = (count + 0.5) / (sum + 0.5 * (alphabet + 1) as f64);
        nll -= p.ln();
        seen += 1;
    }
    (nll / seen as f64).exp()
}

#[test]
#[ignore = "the sweep takes 37 s in release and 264 s in debug; run it with cargo test --release -p rutrix --test merge_sweep -- --ignored"]
fn sweep() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let (text, files) = corpus(&root);
    assert!(
        text.len() > 1_000_000,
        "the corpus came to {} characters from {files} files; the sweep is not measuring",
        text.len()
    );
    // 3/5 of the corpus in integers: a float round-trip here is a cast that needs a
    // reason in casts.txt, and integer division needs none.
    let cut = text.len() * 3 / 5;
    println!(
        "merge sweep: corpus {} chars from {} files (train {}, held {}), thresholds {:?}",
        text.len(),
        files,
        cut,
        text.len() - cut,
        THRESHOLDS
    );

    for (alphabet, k) in [(4usize, 4usize), (4, 6), (6, 6), (8, 6), (16, 6)] {
        let table = build(&text, alphabet, k);
        let n = table.counts.len();
        let mut observations: Vec<usize> = table
            .counts
            .iter()
            .map(|c| c.iter().map(|v| *v as usize).sum())
            .collect();
        observations.sort_unstable();
        let mean = observations.iter().sum::<usize>() as f64 / n as f64;
        let median = if n % 2 == 1 {
            observations[n / 2] as f64
        } else {
            (observations[n / 2 - 1] + observations[n / 2]) as f64 / 2.0
        };
        let once = observations.iter().filter(|o| **o == 1).count();
        println!(
            "A={alphabet} k={k}: states {n}, observations per state mean {mean:.2} median {median} \
             min {} max {}, seen once {once} of {n}",
            observations[0],
            observations[n - 1]
        );
        if median <= 1.0 {
            println!(
                "   REFUSED: the median state was observed once, so every merge compares noise \
                 to noise; not reported"
            );
            continue;
        }
        for m in [k - 1, k.saturating_sub(2).max(1)] {
            for budget in BUDGETS {
                let keep = keep_by_budget(&table, budget);
                let kept = keep.iter().filter(|k| **k).count();
                let mut base = 0.0f64;
                let mut pairs = 0usize;
                for t in THRESHOLDS {
                    let (parent, p) = components(&table, &keep, t, m);
                    pairs = p;
                    let mut roots: Vec<usize> = (0..n).filter(|i| keep[*i]).collect();
                    let mut walk = parent.clone();
                    for r in roots.iter_mut() {
                        *r = find(&mut walk, *r);
                    }
                    roots.sort_unstable();
                    roots.dedup();
                    let ppl = perplexity(&table, &keep, &parent);
                    let kept_ratio = roots.len() as f64 / n as f64;
                    if t == 0.0 {
                        base = ppl;
                        println!(
                            "   candidates k-{m}, budget {budget} (kept {kept}), pairs {pairs}\n      \
                             t={t:<5} blocks {} ({kept_ratio:.3})   held-out ppl {ppl:.2}",
                            roots.len()
                        );
                    } else {
                        println!(
                            "      t={t:<5} blocks {} ({kept_ratio:.3})   held-out ppl {ppl:.2}   \
                             {:+.1}% vs t=0",
                            roots.len(),
                            100.0 * (ppl - base) / base
                        );
                    }
                }
                let _ = pairs;
            }
        }

        // What a budget keeps is a choice of its own, and coverage is the obvious rival to
        // count: a state for every prefix, so nothing falls to the unigram. The sweep measures
        // both, because the answer decides whether the table is a count or a cover.
        let mut prefixes: HashMap<&[usize], Vec<usize>> = HashMap::new();
        for (i, g) in table.grams.iter().enumerate() {
            prefixes.entry(&g[..k - 1]).or_default().push(i);
        }
        for budget in [10_000usize, 20_000] {
            if budget >= n {
                continue;
            }
            let counted = keep_by_budget(&table, budget);
            let mut covered = vec![false; n];
            let mut best: Vec<usize> = prefixes
                .values()
                .map(|states| {
                    *states
                        .iter()
                        .max_by_key(|i| table.counts[**i].iter().map(|v| *v as u64).sum::<u64>())
                        .unwrap_or(&states[0])
                })
                .collect();
            best.sort_by_key(|i| std::cmp::Reverse(table.counts[*i].iter().map(|v| *v as u64).sum::<u64>()));
            let mut taken = 0usize;
            for i in &best {
                if taken >= budget {
                    break;
                }
                covered[*i] = true;
                taken += 1;
            }
            let mut by_count: Vec<usize> = (0..n).collect();
            by_count.sort_by_key(|i| std::cmp::Reverse(table.counts[*i].iter().map(|v| *v as u64).sum::<u64>()));
            for i in by_count {
                if taken >= budget {
                    break;
                }
                if !covered[i] {
                    covered[i] = true;
                    taken += 1;
                }
            }
            let count_cov = (0..n).filter(|i| counted[*i]).map(|i| &table.grams[i][..k - 1]).collect::<std::collections::HashSet<_>>().len();
            let cover_cov = (0..n).filter(|i| covered[*i]).map(|i| &table.grams[i][..k - 1]).collect::<std::collections::HashSet<_>>().len();
            println!(
                "   retention at budget {budget} of {n} states, {} prefixes: top-count covers {count_cov}, \
                 coverage-first covers {cover_cov}",
                prefixes.len()
            );
            for (label, keep) in [("top-count", &counted), ("coverage-first", &covered)] {
                for t in [0.0, 0.6] {
                    let (parent, _) = components(&table, keep, t, k - 2);
                    let ppl = perplexity(&table, keep, &parent);
                    let mut roots: Vec<usize> = (0..n).filter(|i| keep[*i]).collect();
                    let mut walk = parent.clone();
                    for r in roots.iter_mut() {
                        *r = find(&mut walk, *r);
                    }
                    roots.sort_unstable();
                    roots.dedup();
                    println!(
                        "      {label} t={t:<5} blocks {}   held-out ppl {ppl:.3}",
                        roots.len()
                    );
                }
            }
        }
    }
}
