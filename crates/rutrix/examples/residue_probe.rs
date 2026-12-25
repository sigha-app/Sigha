//! Words as residue classes: does collapsing the dictionary to n buckets keep what the words were
//! doing, or erase it?
//!
//! The residue is measured the way it has to be measured: against the character model, at several
//! mixing weights, split by whether the word was seen in training, and against the divergence
//! between words that land in the same class.
//!
//! Run: `cargo run --release --example residue_probe`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::letters::Alphabet;

fn fold_chars(word: &[char]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for character in word {
        key ^= u64::from(*character as u32);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

/// The word each position follows.
fn previous_word(chars: &[char]) -> Vec<Option<usize>> {
    let mut words: Vec<(usize, usize)> = Vec::new();
    let mut opens: Option<usize> = None;
    for (at, character) in chars.iter().enumerate() {
        if character.is_alphabetic() {
            if opens.is_none() {
                opens = Some(at);
            }
        } else if let Some(start) = opens.take() {
            words.push((start, at));
        }
    }
    if let Some(start) = opens {
        words.push((start, chars.len()));
    }
    let mut following: Vec<Option<usize>> = vec![None; chars.len()];
    let mut which = 0usize;
    let mut last: Option<usize> = None;
    for (at, following_at) in following.iter_mut().enumerate() {
        if which < words.len() && at >= words[which].1 {
            last = Some(which);
            which += 1;
        }
        *following_at = last;
    }
    following
}

fn words_of(chars: &[char]) -> Vec<Vec<char>> {
    let mut words = Vec::new();
    let mut opens: Option<usize> = None;
    for (at, character) in chars.iter().enumerate() {
        if character.is_alphabetic() {
            if opens.is_none() {
                opens = Some(at);
            }
        } else if let Some(start) = opens.take() {
            words.push(chars[start..at].to_vec());
        }
    }
    words
}

fn main() {
    const RESIDUES: [u64; 4] = [16, 64, 256, 1024];
    for (corpus, train_path, test_path) in [
        ("web", "/downloads/arabic_train.txt", "/downloads/arabic_test.txt"),
        ("quran", "/downloads/quran_train.txt", "/downloads/quran_test.txt"),
    ] {
        let train_raw = std::fs::read(train_path).expect("train");
        let test_raw = std::fs::read(test_path).expect("test");
        let train_chars: Vec<char> = String::from_utf8_lossy(&train_raw).chars().collect();
        let test_chars: Vec<char> = String::from_utf8_lossy(&test_raw).chars().collect();
        let train_tokens: Vec<u32> = train_chars.iter().map(|c| *c as u32).collect();
        let test_tokens: Vec<u32> = test_chars.iter().map(|c| *c as u32).collect();
        let alphabet = Alphabet::from(&train_tokens);
        let train = alphabet.encode(&train_tokens);
        let test = alphabet.encode(&test_tokens);
        let vocab = alphabet.len();
        let mut counts = vec![0u32; vocab];
        for symbol in &train {
            counts[usize::from(*symbol)] += 1;
        }
        let total: f64 = train.len() as f64;
        let unigram: Vec<f64> = counts.iter().map(|count| f64::from(*count) / total).collect();

        let mut pair: HashMap<u64, Vec<u32>> = HashMap::new();
        for position in 2..train.len() {
            pair.entry(fold(&train[position - 2..position])).or_insert_with(|| vec![0; vocab])
                [usize::from(train[position])] += 1;
        }
        let floor_of = |window: &[u8], target: u8| -> f64 {
            let empty = vec![0u32; vocab];
            let list = pair.get(&fold(window)).unwrap_or(&empty);
            let sum: u32 = list.iter().sum();
            (f64::from(list[usize::from(target)]) + unigram[usize::from(target)])
                / (f64::from(sum) + 1.0)
        };

        let train_words = words_of(&train_chars);
        let test_words = words_of(&test_chars);
        let train_follows = previous_word(&train_chars);
        let test_follows = previous_word(&test_chars);

        let mut by_word: HashMap<u64, Vec<u32>> = HashMap::new();
        for position in 2..train.len() {
            if let Some(which) = train_follows[position] {
                by_word.entry(fold_chars(&train_words[which])).or_insert_with(|| vec![0; vocab])
                    [usize::from(train[position])] += 1;
            }
        }

        // for each residue, the class table and the divergence between words in one class
        for residue in RESIDUES.iter().copied().chain(std::iter::once(0)) {
            let label = if residue == 0 { "word".to_string() } else { format!("{residue}") };
            let class_of = |word: &[char]| -> u64 {
                if residue == 0 { fold_chars(word) } else { fold_chars(word) % residue }
            };
            let mut by_class: HashMap<u64, Vec<u32>> = HashMap::new();
            for position in 2..train.len() {
                if let Some(which) = train_follows[position] {
                    by_class.entry(class_of(&train_words[which]))
                        .or_insert_with(|| vec![0; vocab])[usize::from(train[position])] += 1;
                }
            }
            // each position: the floor, and what the class says
            type Row = (f64, Option<(u32, u32)>, bool, bool);
            let mut rows: Vec<Row> = Vec::new();
            for position in 2..test.len() {
                let target = test[position];
                let floor = floor_of(&test[position - 2..position], target);
                let mut own = None;
                let mut seen = false;
                let mut has_word = false;
                if let Some(which) = test_follows[position] {
                    has_word = true;
                    let word = &test_words[which];
                    // whether the word itself was in the training text, whatever the residue is
                    seen = by_word.contains_key(&fold_chars(word));
                    if let Some(list) = by_class.get(&class_of(word)) {
                        let sum: u32 = list.iter().sum();
                        own = Some((sum, list[usize::from(target)]));
                    }
                }
                rows.push((floor, own, seen, has_word));
            }
            let mut best = (f64::INFINITY, 0.0);
            let mut best_seen = (0f64, 0usize);
            let mut best_unseen = (0f64, 0usize);
            for k in [1.0f64, 4.0, 16.0, 64.0, 256.0, 1024.0] {
                let (mut sum, mut seen_sum, mut seen_count, mut unseen_sum, mut unseen_count) =
                    (0f64, 0f64, 0usize, 0f64, 0usize);
                for (floor, own, seen, has_word) in &rows {
                    let cost = match own {
                        None => -floor.log2(),
                        Some((total, hit)) => {
                            let total = f64::from(*total);
                            let weight = total / (total + k);
                            let own = f64::from(*hit) / total;
                            -(weight * own + (1.0 - weight) * *floor).log2()
                        }
                    };
                    sum += cost;
                    if *seen {
                        seen_sum += cost;
                        seen_count += 1;
                    } else if *has_word {
                        unseen_sum += cost;
                        unseen_count += 1;
                    }
                }
                let mean = sum / rows.len() as f64;
                if mean < best.0 {
                    best = (mean, k);
                    best_seen = (seen_sum, seen_count);
                    best_unseen = (unseen_sum, unseen_count);
                }
            }
            // the divergence: a word against its own class, and against the corpus average
            let mut within = (0f64, 0usize);
            let mut against = (0f64, 0usize);
            let mut members: HashMap<u64, Vec<u64>> = HashMap::new();
            for (key, list) in &by_word {
                let sum: u32 = list.iter().sum();
                if sum >= 5 {
                    members.entry(if residue == 0 { *key } else { *key % residue }).or_default().push(*key);
                }
            }
            for keys in members.values() {
                if keys.len() < 2 {
                    continue;
                }
                let mut class_counts = vec![0u32; vocab];
                for key in keys {
                    for (slot, count) in by_word[key].iter().enumerate() {
                        class_counts[slot] += *count;
                    }
                }
                let class_total: u32 = class_counts.iter().sum();
                let global_total: u32 = counts.iter().sum();
                for key in keys {
                    let list = &by_word[key];
                    let sum: u32 = list.iter().sum();
                    let mut class_distance = 0f64;
                    let mut global_distance = 0f64;
                    for slot in 0..vocab {
                        let own = f64::from(list[slot]) / f64::from(sum);
                        let klass = f64::from(class_counts[slot]) / f64::from(class_total);
                        let global = f64::from(counts[slot]) / f64::from(global_total);
                        class_distance += (own - klass).abs();
                        global_distance += (own - global).abs();
                    }
                    within.0 += class_distance;
                    within.1 += 1;
                    against.0 += global_distance;
                    against.1 += 1;
                }
            }
            println!(
                "RESIDUE|{corpus}|{label}|best {:.4} bits at k {:.0}|the word was seen {:.2}% of positions|seen {:.4} over {}|unseen {:.4} over {}|divergence from the class {:.4} against the corpus average {:.4}",
                best.0,
                best.1,
                100.0 * rows.iter().filter(|row| row.2).count() as f64 / rows.len() as f64,
                if best_seen.1 > 0 { best_seen.0 / best_seen.1 as f64 } else { 0.0 },
                best_seen.1,
                if best_unseen.1 > 0 { best_unseen.0 / best_unseen.1 as f64 } else { 0.0 },
                best_unseen.1,
                if within.1 == 0 { f64::NAN } else { within.0 / within.1 as f64 },
                if against.1 == 0 { f64::NAN } else { against.0 / against.1 as f64 }
            );
        }
        // what it writes: the best residue, and the word itself, on the web text
        if corpus == "web" {
            for residue in [1024u64, 0u64] {
                let label = if residue == 0 { "word".to_string() } else { format!("{residue}") };
                let class_of = |word: &[char]| -> u64 {
                    if residue == 0 { fold_chars(word) } else { fold_chars(word) % residue }
                };
                let mut by_class: HashMap<u64, Vec<u32>> = HashMap::new();
                for position in 2..train.len() {
                    if let Some(which) = train_follows[position] {
                        by_class.entry(class_of(&train_words[which]))
                            .or_insert_with(|| vec![0; vocab])[usize::from(train[position])] += 1;
                    }
                }
                let seed: Vec<u32> = "أعلنت وزارة التربية والتعليم نتائج".chars().map(|c| c as u32).collect();
                let mut window = alphabet.encode(&seed);
                while window.len() < 2 {
                    window.insert(0, 0);
                }
                let mut last_word: Vec<char> = Vec::new();
                let mut current_word: Vec<char> = Vec::new();
                let mut written: Vec<u8> = Vec::new();
                for _ in 0..600 {
                    let mut best = (f64::NEG_INFINITY, 0u8);
                    for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                        let floor = floor_of(&window[window.len() - 2..], symbol as u8);
                        let cost = match by_class.get(&class_of(&last_word)) {
                            None => floor,
                            Some(list) => {
                                let sum: u32 = list.iter().sum();
                                let weight = f64::from(sum) / (f64::from(sum) + 1024.0);
                                let own = f64::from(list[symbol]) / f64::from(sum);
                                weight * own + (1.0 - weight) * floor
                            }
                        };
                        if cost > best.0 {
                            best = (cost, symbol as u8);
                        }
                    }
                    written.push(best.1);
                    window.push(best.1);
                    let character = char::from_u32(alphabet.tokens[usize::from(best.1)]).unwrap_or(' ');
                    if character.is_alphabetic() {
                        current_word.push(character);
                    } else {
                        last_word = std::mem::take(&mut current_word);
                    }
                }
                let seen_grams: std::collections::HashSet<u64> =
                    train.windows(12).map(fold).collect();
                let copied = written.windows(12).filter(|w| seen_grams.contains(&fold(w))).count();
                let mut period = 0usize;
                for candidate in 1..=64 {
                    let mut start = written.len();
                    while start > candidate && written[start - 1] == written[start - 1 - candidate] {
                        start -= 1;
                    }
                    if written.len() - start >= 24 && written.len() - start >= 3 * candidate {
                        period = candidate;
                        break;
                    }
                }
                let mut distinct = [false; 256];
                for symbol in &written {
                    distinct[usize::from(*symbol)] = true;
                }
                let text: String = written
                    .iter()
                    .map(|symbol| char::from_u32(alphabet.tokens[usize::from(*symbol)]).unwrap_or('?'))
                    .collect();
                let cut = text.char_indices().nth(120).map(|(at, _)| at).unwrap_or(text.len());
                println!(
                    "GEN|web|{label}|copy {:.2}%|period {period}|distinct {:.1}%|{}",
                    100.0 * copied as f64 / (written.len() - 11) as f64,
                    100.0 * distinct.iter().filter(|seen| **seen).count() as f64 / written.len() as f64,
                    &text[..cut]
                );
            }
        }

        // the floor, for reference, on the same positions
        let mut floor_sum = 0f64;
        let mut counted = 0usize;
        for position in 2..test.len() {
            floor_sum -= floor_of(&test[position - 2..position], test[position]).log2();
            counted += 1;
        }
        println!("FLOOR|{corpus}|two characters of context {:.4} bits over {counted}", floor_sum / counted as f64);
    }
}
