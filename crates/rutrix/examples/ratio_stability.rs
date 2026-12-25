//! Are the ratios between letters a template or sampling noise? The alphabet is closed and finite,
//! so the question is answerable: compute the pair ratios twice on disjoint halves and once on a
//! different genre, and see whether they agree.
//!
//! A ratio here is P(second letter | first letter), so scale drops out: the halves have different
//! lengths and the Quran is a different size, and neither matters.
//!
//! Run: `cargo run --release --example ratio_stability`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::letters::Alphabet;

fn key(first: u8, second: u8) -> u32 {
    (u32::from(first) << 8) | u32::from(second)
}

/// Pair counts and first-letter counts for one text.
fn tally(text: &[u8], vocab: usize) -> (Vec<u32>, HashMap<u32, u32>) {
    let mut first = vec![0u32; vocab];
    let mut pairs: HashMap<u32, u32> = HashMap::new();
    for window in text.windows(2) {
        first[usize::from(window[0])] += 1;
        *pairs.entry(key(window[0], window[1])).or_insert(0) += 1;
    }
    (first, pairs)
}

fn ratio(pairs: &HashMap<u32, u32>, first: &[u32], first_at: u8, second: u8) -> f64 {
    let total = f64::from(first[usize::from(first_at)]);
    if total == 0.0 {
        return 0.0;
    }
    f64::from(pairs.get(&key(first_at, second)).copied().unwrap_or(0)) / total
}

fn pearson(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    let mean_x: f64 = xs.iter().sum::<f64>() / n;
    let mean_y: f64 = ys.iter().sum::<f64>() / n;
    let mut covariance = 0f64;
    let mut spread_x = 0f64;
    let mut spread_y = 0f64;
    for at in 0..xs.len() {
        covariance += (xs[at] - mean_x) * (ys[at] - mean_y);
        spread_x += (xs[at] - mean_x) * (xs[at] - mean_x);
        spread_y += (ys[at] - mean_y) * (ys[at] - mean_y);
    }
    if spread_x == 0.0 || spread_y == 0.0 {
        return f64::NAN;
    }
    covariance / (spread_x.sqrt() * spread_y.sqrt())
}

/// Rank correlation, so a few very common pairs cannot carry the answer alone.
fn spearman(xs: &[f64], ys: &[f64]) -> f64 {
    let rank = |values: &[f64]| -> Vec<f64> {
        let mut order: Vec<usize> = (0..values.len()).collect();
        order.sort_by(|a, b| values[*a].partial_cmp(&values[*b]).unwrap_or(std::cmp::Ordering::Equal));
        let mut ranks = vec![0f64; values.len()];
        for (place, at) in order.iter().enumerate() {
            ranks[*at] = place as f64;
        }
        ranks
    };
    pearson(&rank(xs), &rank(ys))
}

fn main() {
    let web_raw = std::fs::read("/downloads/arabic_train.txt").expect("web");
    let quran_raw = std::fs::read("/downloads/quran_train.txt").expect("quran");
    let web_text = String::from_utf8_lossy(&web_raw).to_string();
    let quran_text = String::from_utf8_lossy(&quran_raw).to_string();
    let web_letters: Vec<u32> = web_text.chars().map(|c| c as u32).collect();
    let quran_letters: Vec<u32> = quran_text.chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&web_letters);
    let web = alphabet.encode(&web_letters);
    let quran = alphabet.encode(&quran_letters);
    let vocab = alphabet.len();

    // two disjoint halves, taking alternate lines so that topics are mixed rather than split
    let lines: Vec<&str> = web_text.lines().collect();
    let mut first_half = String::new();
    let mut second_half = String::new();
    for (which, line) in lines.iter().enumerate() {
        if which % 2 == 0 {
            first_half.push_str(line);
        } else {
            second_half.push_str(line);
        }
    }
    let encode = |text: &str| -> Vec<u8> {
        let letters: Vec<u32> = text.chars().map(|c| c as u32).collect();
        alphabet.encode(&letters)
    };
    let half_a = encode(&first_half);
    let half_b = encode(&second_half);
    let (first_a, pairs_a) = tally(&half_a, vocab);
    let (first_b, pairs_b) = tally(&half_b, vocab);
    let (first_web, pairs_web) = tally(&web, vocab);
    let (first_quran, pairs_quran) = tally(&quran, vocab);

    // every pair with enough support in both halves
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    let mut log_xs = Vec::new();
    let mut log_ys = Vec::new();
    let mut relative = Vec::new();
    let mut covered = 0usize;
    for (pair, count_a) in &pairs_a {
        let Some(count_b) = pairs_b.get(pair) else { continue };
        if *count_a < 10 || *count_b < 10 {
            continue;
        }
        let first_at = (pair >> 8) as u8;
        let second = (pair & 0xff) as u8;
        let p_a = ratio(&pairs_a, &first_a, first_at, second);
        let p_b = ratio(&pairs_b, &first_b, first_at, second);
        if p_a <= 0.0 || p_b <= 0.0 {
            continue;
        }
        xs.push(p_a);
        ys.push(p_b);
        log_xs.push(p_a.ln());
        log_ys.push(p_b.ln());
        relative.push((p_a - p_b).abs() / ((p_a + p_b) / 2.0));
        covered += 1;
    }
    relative.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let median = relative[relative.len() / 2];
    let mean: f64 = relative.iter().sum::<f64>() / relative.len() as f64;
    let within_ten = relative.iter().filter(|value| **value <= 0.10).count();
    let within_twenty = relative.iter().filter(|value| **value <= 0.20).count();
    println!(
        "HALVES|{covered} pairs with at least ten of each in both halves|pearson {:.4}|spearman {:.4}|pearson on the logs {:.4}|relative difference mean {:.4} median {:.4}|within 10% {} within 20% {}",
        pearson(&xs, &ys),
        spearman(&xs, &ys),
        pearson(&log_xs, &log_ys),
        mean,
        median,
        within_ten,
        within_twenty
    );

    // the same pairs, web against the Quran
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    let mut log_xs = Vec::new();
    let mut log_ys = Vec::new();
    let mut relative = Vec::new();
    for (pair, count_web) in &pairs_web {
        let Some(count_quran) = pairs_quran.get(pair) else { continue };
        if *count_web < 10 || *count_quran < 10 {
            continue;
        }
        let first_at = (pair >> 8) as u8;
        let second = (pair & 0xff) as u8;
        let p_web = ratio(&pairs_web, &first_web, first_at, second);
        let p_quran = ratio(&pairs_quran, &first_quran, first_at, second);
        if p_web <= 0.0 || p_quran <= 0.0 {
            continue;
        }
        xs.push(p_web);
        ys.push(p_quran);
        log_xs.push(p_web.ln());
        log_ys.push(p_quran.ln());
        relative.push((p_web - p_quran).abs() / ((p_web + p_quran) / 2.0));
    }
    relative.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    println!(
        "CORPORA|{} pairs with at least ten of each in both|pearson {:.4}|spearman {:.4}|pearson on the logs {:.4}|relative difference mean {:.4} median {:.4}",
        xs.len(),
        pearson(&xs, &ys),
        spearman(&xs, &ys),
        pearson(&log_xs, &log_ys),
        relative.iter().sum::<f64>() / relative.len() as f64,
        relative[relative.len() / 2]
    );

    // the concrete version: the hundred most frequent pairs, the ratio three times
    let mut ranked: Vec<(u32, u32)> = pairs_web.iter().map(|(pair, count)| (*pair, *count)).collect();
    ranked.sort_by_key(|entry| std::cmp::Reverse(entry.1));
    for (pair, count) in ranked.iter().take(100) {
        let first_at = (*pair >> 8) as u8;
        let second = (*pair & 0xff) as u8;
        let p_a = ratio(&pairs_a, &first_a, first_at, second);
        let p_b = ratio(&pairs_b, &first_b, first_at, second);
        let p_q = ratio(&pairs_quran, &first_quran, first_at, second);
        let name = |symbol: u8| char::from_u32(alphabet.tokens[usize::from(symbol)]).unwrap_or('?');
        println!(
            "PAIR|{}{}|{count}|{:.4}|{:.4}|{:.4}|{:.4}",
            name(first_at),
            name(second),
            p_a,
            p_b,
            p_q,
            (p_a - p_b).abs() / ((p_a + p_b) / 2.0).max(1e-12)
        );
    }

    // does a model of only the stable ratios beat the plain bigram
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let test = alphabet.encode(&test_letters);
    let mut counts = vec![0u32; vocab];
    for symbol in &web {
        counts[usize::from(*symbol)] += 1;
    }
    let total: f64 = web.len() as f64;
    let unigram: Vec<f64> = counts.iter().map(|count| f64::from(*count) / total).collect();
    let stable = |first_at: u8, second: u8| -> bool {
        let pair = key(first_at, second);
        let count_a = pairs_a.get(&pair).copied().unwrap_or(0);
        let count_b = pairs_b.get(&pair).copied().unwrap_or(0);
        if count_a < 10 || count_b < 10 {
            return false;
        }
        let p_a = ratio(&pairs_a, &first_a, first_at, second);
        let p_b = ratio(&pairs_b, &first_b, first_at, second);
        (p_a - p_b).abs() / ((p_a + p_b) / 2.0).max(1e-12) <= 0.20
    };
    let (mut full, mut kept, mut plain) = (0f64, 0f64, 0f64);
    let mut stable_positions = 0usize;
    let mut scored = 0usize;
    for position in 1..test.len() {
        let first_at = test[position - 1];
        let second = test[position];
        let total_first = f64::from(first_web[usize::from(first_at)]);
        let pair_count = f64::from(
            pairs_web.get(&key(first_at, second)).copied().unwrap_or(0),
        );
        full -= ((pair_count + unigram[usize::from(second)]) / (total_first + 1.0)).log2();
        let is_stable = stable(first_at, second);
        if is_stable {
            stable_positions += 1;
        }
        let used = if is_stable {
            ratio(&pairs_web, &first_web, first_at, second)
        } else {
            unigram[usize::from(second)]
        };
        kept -= (used.max(1e-12) * 0.98 + 0.02 * unigram[usize::from(second)]).log2();
        plain -= unigram[usize::from(second)].max(1e-12).log2();
        scored += 1;
    }
    println!(
        "PREDICT|{scored} held-out positions|the bigram {:.4} bits|only the stable ratios {:.4}|the unigram {:.4}|a stable pair covers {:.2}% of positions",
        full / scored as f64,
        kept / scored as f64,
        plain / scored as f64,
        100.0 * stable_positions as f64 / scored as f64
    );
}
