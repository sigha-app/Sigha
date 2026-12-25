//! Which level the model reached: characters, words, or grammar. Measured, not argued.
//!
//! Four questions, one held-out split, two corpora kept apart because Arabic morphology in the
//! Quran is not the morphology of web text:
//!   1. bits a character inside a word against at a word boundary
//!   2. the previous character as context against the whole previous word
//!   3. the previous word against its class, so memorised strings are taken out
//!   4. bits a character by position inside the word
//!
//! Run: `cargo run --release --example level_probe`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer};

const SPAN: usize = 3000;

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

/// A crude morphological signature: how long the word is, and the letter it opens and closes on.
fn class_of(word: &[char]) -> u64 {
    let mut key = u64::from(word.len().min(12) as u8);
    if let Some(first) = word.first() {
        key = key.wrapping_mul(31).wrapping_add(u64::from(*first as u32));
    }
    if let Some(last) = word.last() {
        key = key.wrapping_mul(31).wrapping_add(u64::from(*last as u32));
    }
    key
}

/// The word each position follows, and where the position sits inside its own word.
fn segment(chars: &[char]) -> (Vec<Option<usize>>, Vec<usize>) {
    let mut words: Vec<(usize, usize)> = Vec::new();
    let mut starts = vec![0usize; chars.len()];
    let mut opens: Option<usize> = None;
    for (at, character) in chars.iter().enumerate() {
        if character.is_alphabetic() {
            match opens {
                None => {
                    opens = Some(at);
                    starts[at] = 0;
                }
                Some(start) => starts[at] = at - start,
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
    (following, starts)
}

fn main() {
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

        // the character model every arm today was measured against: two characters of context
        let mut pair: HashMap<u64, Vec<u32>> = HashMap::new();
        for position in 2..train.len() {
            pair.entry(fold(&train[position - 2..position])).or_insert_with(|| vec![0; vocab])
                [usize::from(train[position])] += 1;
        }
        let char_bits = |window: &[u8], target: u8| -> f64 {
            let empty = vec![0u32; vocab];
            let list = pair.get(&fold(window)).unwrap_or(&empty);
            let sum: u32 = list.iter().sum();
            -(((f64::from(list[usize::from(target)]) + unigram[usize::from(target)])
                / (f64::from(sum) + 1.0))
                .log2())
        };

        // the words of both sides, and what each position follows
        let (train_follows, _train_inside) = segment(&train_chars);
        let (test_follows, test_inside) = segment(&test_chars);
        let train_words: Vec<Vec<char>> = {
            let mut words = Vec::new();
            let mut opens: Option<usize> = None;
            for (at, character) in train_chars.iter().enumerate() {
                if character.is_alphabetic() {
                    if opens.is_none() {
                        opens = Some(at);
                    }
                } else if let Some(start) = opens.take() {
                    words.push(train_chars[start..at].to_vec());
                }
            }
            words
        };
        let mut by_word: HashMap<u64, Vec<u32>> = HashMap::new();
        let mut by_class: HashMap<u64, Vec<u32>> = HashMap::new();
        for position in 2..train.len() {
            if let Some(which) = train_follows[position] {
                let word = &train_words[which];
                let key = word.iter().fold(0xcbf2_9ce4_8422_2325u64, |acc, c| {
                    (acc ^ u64::from(*c as u32)).wrapping_mul(0x0000_0100_0000_01b3)
                });
                by_word.entry(key).or_insert_with(|| vec![0; vocab])[usize::from(train[position])] += 1;
                by_class.entry(class_of(word)).or_insert_with(|| vec![0; vocab])
                    [usize::from(train[position])] += 1;
            }
        }

        // Each position is scored once, then read at several mixing weights: the question is
        // whether the word says anything the two characters did not, so the character model is
        // the floor and the weight is swept rather than chosen.
        type Row = (f64, Option<(u32, u32)>, Option<(u32, u32)>, bool, bool, usize);
        let mut rows: Vec<Row> = Vec::new();
        for position in 2..test.len() {
            let target = test[position];
            let char_cost = char_bits(&test[position - 2..position], target);
            let mut own_word = None;
            let mut own_class = None;
            let mut seen_word = false;
            if test_follows[position].is_some() {
                let word: Vec<char> = {
                    let mut start = position;
                    while start > 0 && test_chars[start - 1].is_alphabetic() {
                        start -= 1;
                    }
                    let mut end = position;
                    while end < test_chars.len() && test_chars[end].is_alphabetic() {
                        end += 1;
                    }
                    test_chars[start..end].to_vec()
                };
                let key = word.iter().fold(0xcbf2_9ce4_8422_2325u64, |acc, c| {
                    (acc ^ u64::from(*c as u32)).wrapping_mul(0x0000_0100_0000_01b3)
                });
                if let Some(list) = by_word.get(&key) {
                    seen_word = true;
                    let sum: u32 = list.iter().sum();
                    own_word = Some((sum, list[usize::from(target)]));
                }
                if let Some(list) = by_class.get(&class_of(&word)) {
                    let sum: u32 = list.iter().sum();
                    own_class = Some((sum, list[usize::from(target)]));
                }
            }
            let opens = test_inside[position] == 0 && test_chars[position].is_alphabetic();
            rows.push((char_cost, own_word, own_class, seen_word, opens, test_inside[position]));
        }

        let floor_of = |char_cost: f64| 2f64.powf(-char_cost);
        let mix = |char_cost: f64, own: Option<(u32, u32)>, k: f64| -> f64 {
            match own {
                None => char_cost,
                Some((total, hit)) => {
                    let total = f64::from(total);
                    let weight = total / (total + k);
                    let own = f64::from(hit) / total;
                    -(weight * own + (1.0 - weight) * floor_of(char_cost)).log2()
                }
            }
        };
        let mut best_word = f64::INFINITY;
        let mut best_class = f64::INFINITY;
        let mut best_k = 0.0;
        for k in [1.0f64, 4.0, 16.0, 64.0, 256.0, 1024.0, 4096.0] {
            let mut word_sum = 0f64;
            let mut class_sum = 0f64;
            for (char_cost, own_word, own_class, _, _, _) in &rows {
                word_sum += mix(*char_cost, *own_word, k);
                class_sum += mix(*char_cost, *own_class, k);
            }
            let n = rows.len() as f64;
            println!(
                "SWEEP|{corpus}|k {k:.0}|previous word {:.4}|previous word class {:.4}",
                word_sum / n,
                class_sum / n
            );
            if word_sum < best_word {
                best_word = word_sum;
                best_k = k;
            }
            best_class = best_class.min(class_sum);
        }

        let mut tally = Tally::default();
        for (char_cost, own_word, own_class, seen, opens, inside) in &rows {
            let word_cost = mix(*char_cost, *own_word, best_k);
            let class_cost = mix(*char_cost, *own_class, best_k);
            tally.add(*char_cost, word_cost, class_cost, *seen, *opens, *inside);
        }
        tally.print(corpus, SPAN);
        println!(
            "BEST|{corpus}|k {best_k:.0}|previous word {:.4}|previous word class {:.4}",
            best_word / rows.len() as f64,
            best_class / rows.len() as f64
        );
    }
    transformer_arm();
}

/// The trained arm, the checkpoint from this morning, read by position inside the word.
fn transformer_arm() {
    let path = "/workspace/checkpoints/tf64.bin";
    let bytes = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(_) => return,
    };
    let mut model = Transformer::new(Config { d: 64, layers: 2, heads: 4, context: 128, vocab: 256 }, 12345);
    let mut tensors: Vec<&mut Vec<f32>> = vec![&mut model.embed, &mut model.norm];
    for layer in model.layers.iter_mut() {
        tensors.push(&mut layer.norm1);
        tensors.push(&mut layer.wq);
        tensors.push(&mut layer.wk);
        tensors.push(&mut layer.wv);
        tensors.push(&mut layer.wo);
        tensors.push(&mut layer.norm2);
        tensors.push(&mut layer.w1);
        tensors.push(&mut layer.b1);
        tensors.push(&mut layer.w2);
        tensors.push(&mut layer.b2);
    }
    let mut at = 4usize;
    for tensor in tensors {
        for value in tensor.iter_mut() {
            *value = f32::from_le_bytes(bytes[at..at + 4].try_into().expect("four"));
            at += 4;
        }
    }
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_chars: Vec<char> = String::from_utf8_lossy(&test_raw).chars().collect();
    let test_letters: Vec<u32> = test_chars.iter().map(|c| *c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let test = alphabet.encode(&test_letters);
    let (_, inside) = segment(&test_chars);
    let context = 128usize;
    let mut inside_sum = (0f64, 0usize);
    let mut opens_sum = (0f64, 0usize);
    let mut by_place = [0f64; 8];
    let mut by_place_count = [0usize; 8];
    for position in context..test.len() {
        let logits = model.logits(&test[position - context..position]);
        let row = &logits[logits.len() - 256..];
        let top = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
        let total: f32 = row.iter().map(|value| (value - top).exp()).sum();
        let target = usize::from(test[position]);
        let bits = -f64::from((row[target] - top).exp() / total).ln() / std::f64::consts::LN_2;
        let place = inside[position];
        let opens = place == 0 && test_chars[position].is_alphabetic();
        if opens {
            opens_sum.0 += bits;
            opens_sum.1 += 1;
        } else {
            inside_sum.0 += bits;
            inside_sum.1 += 1;
        }
        let bucket = place.min(7);
        by_place[bucket] += bits;
        by_place_count[bucket] += 1;
    }
    println!(
        "TRAINED|web|checkpoint tf64.bin|inside a word {:.4} bits over {} positions|opening a word {:.4} bits over {} positions|difference {:.4}",
        inside_sum.0 / inside_sum.1 as f64,
        inside_sum.1,
        opens_sum.0 / opens_sum.1 as f64,
        opens_sum.1,
        opens_sum.0 / opens_sum.1 as f64 - inside_sum.0 / inside_sum.1 as f64
    );
    let places: Vec<String> = (0..8)
        .filter(|at| by_place_count[*at] > 0)
        .map(|at| {
            format!(
                "{}:{:.3}({})",
                if at == 7 { "8+".to_string() } else { (at + 1).to_string() },
                by_place[at] / by_place_count[at] as f64,
                by_place_count[at]
            )
        })
        .collect();
    println!("TRAINEDPLACE|web|{}", places.join(" "));
}

#[derive(Default)]
struct Tally {
    positions: usize,
    char_sum: f64,
    word_sum: f64,
    class_sum: f64,
    word_seen: usize,
    inside_positions: usize,
    inside_char: f64,
    inside_word: f64,
    opens_positions: usize,
    opens_char: f64,
    opens_word: f64,
    by_place: [f64; 8],
    by_place_count: [usize; 8],
    by_place_word: [f64; 8],
}

impl Tally {
    fn add(
        &mut self,
        char_cost: f64,
        word_cost: f64,
        class_cost: f64,
        seen: bool,
        opens: bool,
        inside: usize,
    ) {
        self.positions += 1;
        self.char_sum += char_cost;
        self.word_sum += word_cost;
        self.class_sum += class_cost;
        if seen {
            self.word_seen += 1;
        }
        if opens {
            self.opens_positions += 1;
            self.opens_char += char_cost;
            self.opens_word += word_cost;
        } else {
            self.inside_positions += 1;
            self.inside_char += char_cost;
            self.inside_word += word_cost;
        }
        let place = inside.min(7);
        self.by_place[place] += char_cost;
        self.by_place_word[place] += word_cost;
        self.by_place_count[place] += 1;
    }

    fn print(&self, corpus: &str, span: usize) {
        let n = self.positions as f64;
        println!(
            "LEVEL|{corpus}|{} positions|previous character {:.4} bits|previous word {:.4}|previous word class {:.4}|the word was in the training text {:.2}%",
            self.positions,
            self.char_sum / n,
            self.word_sum / n,
            self.class_sum / n,
            100.0 * self.word_seen as f64 / n
        );
        println!(
            "SPLIT|{corpus}|inside a word {:.4} bits over {} positions|opening a word {:.4} bits over {} positions|difference {:.4}|with the word as context: inside {:.4}, opening {:.4}",
            self.inside_char / self.inside_positions as f64,
            self.inside_positions,
            self.opens_char / self.opens_positions as f64,
            self.opens_positions,
            self.opens_char / self.opens_positions as f64 - self.inside_char / self.inside_positions as f64,
            self.inside_word / self.inside_positions as f64,
            self.opens_word / self.opens_positions as f64
        );
        let places: Vec<String> = (0..8)
            .filter(|at| self.by_place_count[*at] > 0)
            .map(|at| {
                format!(
                    "{}:{:.3}/{:.3}({})",
                    if at == 7 { "8+".to_string() } else { (at + 1).to_string() },
                    self.by_place[at] / self.by_place_count[at] as f64,
                    self.by_place_word[at] / self.by_place_count[at] as f64,
                    self.by_place_count[at]
                )
            })
            .collect();
        println!("PLACE|{corpus}|{}|character model / word model: {}", places.join(" "), span);
    }
}
