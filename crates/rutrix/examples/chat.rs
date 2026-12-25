//! The loop closed: a sentence in, a reply out, and the numbers that say what it cost.
//!
//! Every piece was already here and none of them had been asked for a reply. [`rutrix::tokenizer256`]
//! is the table, [`Config`] and [`Transformer`] the pass, [`Transformer::logits`] the row, and the
//! AdamW loop in `train_tf` the fit. What was missing is the shape of the data: a corpus of
//! continuations teaches a model to continue, and a model that continues is not a model that
//! answers. Here the corpus is pairs, and the number at the end is how many of the corpus's own
//! prompts come back with their own reply, exactly.
//!
//! # What it measures
//!
//! - the parameters, and the bytes they take,
//! - the training positions a second,
//! - the symbols a second when it answers,
//! - and the exact replies, out of the pairs it was trained on.
//!
//! # What the last number is not
//!
//! A corpus this small is memorised, so the exact replies say the loop is closed and say nothing
//! about language. A prompt the corpus never carried gets an answer in the template's shape and
//! nothing more, and the run prints those too, unedited, so the difference is visible.

use std::time::Instant;

use rutrix::letters::Alphabet;
use rutrix::transformer::{Config, Transformer, TransformerGrad};

/// The prompt marker and the reply marker. A reply that runs past its newline starts a prompt,
/// and the answer stops at the newline, so the two markers are what says where a reply ends.
const ASK: &str = "س: ";
const SAY: &str = "ج: ";

/// The vocabulary the alphabet indexes into: one id a byte, because the letters are stored as ids.
const VOCAB: usize = 256;

/// The pairs: a sentence and the reply the corpus gives it.
const PAIRS: [(&str, &str); 24] = [
    ("السلام عليكم", "وعليكم السلام ورحمة الله"),
    ("ازيك", "الحمد لله بخير"),
    ("اسمك ايه", "اسمي روتريكس"),
    ("بتعمل ايه", "بقرا واكتب واتعلم"),
    ("مين عملك", "احمد عملي"),
    ("انت مين", "انا موديل صغير على جهازك"),
    ("انت بتفهم عربي", "ايوه بفهم عربي"),
    ("المحرك مكتوب بايه", "مكتوب برست"),
    ("فين الوزن", "الوزن في ملف بره الريبو"),
    ("عايز افتح ملف", "ابعتلي المسار"),
    ("الملف فين", "في مجلد التنزيلات"),
    ("عايز احول صورة", "ابعت الصورة الاول"),
    ("عايز احسب", "اكتب المسألة"),
    ("ينفع تساعدني", "ايوه قولي عايز ايه"),
    ("عندك كام باراميتر", "ميتين الف تقريبا"),
    ("بتتعلم ازاي", "بالفارق مش من الصفر"),
    ("انت تعبان", "لا انا شغال"),
    ("قولي حاجة", "الصبر مفتاح الفرج"),
    ("شكرا", "العفو"),
    ("صباح الخير", "صباح النور"),
    ("تصبح على خير", "وانت من اهله"),
    ("مع السلامة", "سلام"),
    ("العدد الاولي", "لا يقبل القسمة الا على نفسه وواحد"),
    ("الرياضيات", "لغة دقيقة"),
];

fn zeros(n: usize) -> Vec<f32> {
    vec![0.0; n]
}

struct Opt {
    m: Vec<Vec<f32>>,
    v: Vec<Vec<f32>>,
    step: u32,
}

fn adam(param: &mut [f32], grad: &[f32], m: &mut [f32], v: &mut [f32], step: u32, lr: f32) {
    let b1 = 0.9f32;
    let b2 = 0.999f32;
    let eps = 1e-8f32;
    let c1 = 1.0 - b1.powi(step as i32);
    let c2 = 1.0 - b2.powi(step as i32);
    for i in 0..param.len() {
        m[i] = b1 * m[i] + (1.0 - b1) * grad[i];
        v[i] = b2 * v[i] + (1.0 - b2) * grad[i] * grad[i];
        param[i] -= lr * (m[i] / c1) / ((v[i] / c2).sqrt() + eps);
    }
}

/// The shape of every weight, in the order [`tensors`] gives them.
fn sizes(model: &Transformer) -> Vec<usize> {
    let mut out = vec![model.embed.len(), model.norm.len()];
    for layer in &model.layers {
        for tensor in [&layer.norm1, &layer.wq, &layer.wk, &layer.wv, &layer.wo, &layer.norm2, &layer.w1, &layer.b1, &layer.w2, &layer.b2] {
            out.push(tensor.len());
        }
    }
    out
}

fn apply(model: &mut Transformer, grad: &TransformerGrad, opt: &mut Opt, lr: f32) {
    let step = opt.step;
    adam(&mut model.embed, &grad.embed, &mut opt.m[0], &mut opt.v[0], step, lr);
    adam(&mut model.norm, &grad.norm, &mut opt.m[1], &mut opt.v[1], step, lr);
    for (index, layer) in model.layers.iter_mut().enumerate() {
        let g = &grad.layers[index];
        let base = 2 + index * 10;
        let pairs: [(&mut Vec<f32>, &Vec<f32>); 10] = [
            (&mut layer.norm1, &g.norm1),
            (&mut layer.wq, &g.wq),
            (&mut layer.wk, &g.wk),
            (&mut layer.wv, &g.wv),
            (&mut layer.wo, &g.wo),
            (&mut layer.norm2, &g.norm2),
            (&mut layer.w1, &g.w1),
            (&mut layer.b1, &g.b1),
            (&mut layer.w2, &g.w2),
            (&mut layer.b2, &g.b2),
        ];
        for (offset, (param, grad)) in pairs.into_iter().enumerate() {
            adam(param, grad, &mut opt.m[base + offset], &mut opt.v[base + offset], step, lr);
        }
    }
}

/// The corpus as one text: every pair, the prompt then the reply then the line's end.
fn corpus(pairs: &[(&str, &str)]) -> String {
    let mut text = String::new();
    for (ask, say) in pairs {
        text.push_str(ASK);
        text.push_str(ask);
        text.push('\n');
        text.push_str(SAY);
        text.push_str(say);
        text.push('\n');
    }
    text
}

/// One reply: the prompt in the template, then a symbol at a time until the line ends.
///
/// The window is kept at exactly the context, the way the training windows were, so the pass sees
/// the shape it was fitted on. The symbol taken is the largest logit, not a draw: the number this
/// run reports is whether the reply is the pair's reply, and a draw would make that number a
/// statement about the seed.
fn answer(model: &Transformer, alphabet: &Alphabet, ask: &str, context: usize, limit: usize) -> (String, usize) {
    let prompt: Vec<u32> = format!("{ASK}{ask}\n{SAY}").chars().map(|c| c as u32).collect();
    // No padding here either: the training window is the pair's own symbols, so a prompt padded
    // to the context is a window the pass was never fitted on, and the answer starts on a symbol
    // the model has no reason to give.
    let mut window = alphabet.encode(&prompt);
    while window.len() > context {
        window.remove(0);
    }
    let newline = alphabet.encode(&[u32::from(b'\n')])[0];
    let mut out = String::new();
    let mut drawn = 0usize;
    for _ in 0..limit {
        let logits = model.logits(&window);
        let row = &logits[logits.len() - VOCAB..];
        let mut best = 0usize;
        for slot in 1..VOCAB {
            if row[slot] > row[best] {
                best = slot;
            }
        }
        if std::env::var("DEBUG").is_ok() && drawn < 3 {
            let letter = alphabet.tokens.get(best).and_then(|code| char::from_u32(*code)).unwrap_or('?');
            eprintln!("debug: window {} symbols, argmax id {best} = {letter:?}, newline id {newline}", window.len());
        }
        if best as u8 == newline {
            break;
        }
        let letter = alphabet.tokens.get(best).and_then(|code| char::from_u32(*code)).unwrap_or('?');
        out.push(letter);
        // The window grows and is only cut at the context: the training window is a prefix of the
        // pair that starts at its first symbol, so a window that drops its oldest symbol every
        // step is a window whose positions the pass was never fitted on, and the answer repeats
        // the one symbol it got right.
        window.push(best as u8);
        if window.len() > context {
            window.remove(0);
        }
        drawn += 1;
    }
    (out, drawn)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let steps: usize = args.first().and_then(|a| a.parse().ok()).unwrap_or(400);
    // The learning rate and the batch, from the environment, so a sweep is a run and not an edit.
    let batch: usize = std::env::var("BATCH").ok().and_then(|v| v.parse().ok()).unwrap_or(8);
    let peak: f32 = std::env::var("LR").ok().and_then(|v| v.parse().ok()).unwrap_or(3e-3);
    let context = 48usize;
    let d: usize = std::env::var("D").ok().and_then(|v| v.parse().ok()).unwrap_or(64);
    let layers: usize = std::env::var("LAYERS").ok().and_then(|v| v.parse().ok()).unwrap_or(2);
    let heads = 4usize;

    // Which pairs this run trains on: the whole corpus by default, one pair for the test that
    // asks whether the wiring can hold a single answer at all.
    // The held-out pairs are the last `HELD` of the corpus and are never trained on. A number
    // measured on the pairs the model trained on is a number about the fit; the held-out number
    // is the only one that can say anything about a pair the model has not seen, and with a
    // corpus this small it is expected to be zero for a long time.
    let held: usize = std::env::var("HELD").ok().and_then(|v| v.parse().ok()).unwrap_or(0).min(PAIRS.len());
    let trainable = PAIRS.len() - held;
    let count: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(trainable);
    let pairs = &PAIRS[..count];
    let test_pairs = &PAIRS[trainable..];
    let text = corpus(pairs);
    let letters: Vec<u32> = text.chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&letters);
    let stream = alphabet.encode(&letters);
    let config = Config { d, layers, heads, context, vocab: VOCAB };
    let mut model = Transformer::new(config, 2026);
    let params = model.parameters();
    println!(
        "corpus: {} pairs, {} symbols, {} letters; model: d {d}, layers {layers}, heads {heads}, context {context}, {params} parameters, {} bytes of weights",
        pairs.len(),
        stream.len(),
        alphabet.len(),
        params * 4
    );

    // The corpus as one window a pair, so a training window is a prompt and the reply that
    // follows it. A window taken anywhere in the stream is mostly the middle of a sentence, and
    // a model fitted on those learns what a letter follows, not what a reply follows.
    // A pair and where its reply starts, in symbols: the loss is taken on the reply's own
    // positions only. A window that also spends its capacity predicting the question spends it on
    // the question, and a loss averaged over both is a loss that hides the reply in the prompt's
    // unigram.
    let pairs_stream: Vec<(Vec<u8>, usize)> = pairs
        .iter()
        .map(|(ask, say)| {
            let reply_start = alphabet.encode(&format!("{ASK}{ask}\n{SAY}").chars().map(|c| c as u32).collect::<Vec<u32>>()).len();
            let stream = alphabet.encode(&format!("{ASK}{ask}\n{SAY}{say}\n").chars().map(|c| c as u32).collect::<Vec<u32>>());
            (stream, reply_start)
        })
        .collect();
    let shape = sizes(&model);
    let mut opt = Opt { m: shape.iter().map(|n| zeros(*n)).collect(), v: shape.iter().map(|n| zeros(*n)).collect(), step: 0 };

    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let warmup = 50.0f32;
    let started = Instant::now();
    for step in 1..=steps {
        let lr = peak * if (step as f32) < warmup { step as f32 / warmup } else { 0.5 * (1.0 + ((step as f32 - warmup) / steps as f32 * std::f32::consts::PI).cos()) }.max(0.05);
        let mut total = 0f32;
        let mut accumulated: Option<TransformerGrad> = None;
        for drawn_samples in 0..batch {
            // A batch that is the whole corpus walks it instead of drawing from it: with twenty-four
            // examples the draw is noise, and a step that has not seen every pair is a step whose
            // gradient is about a sample and not about the corpus.
            let pick = if batch >= pairs_stream.len() { (step * batch + drawn_samples) % pairs_stream.len() } else { (next() as usize) % pairs_stream.len() };
            let (pair, reply_start) = &pairs_stream[pick];
            // The target is the symbol at `at`, so the first reply symbol is trained at
            // `reply_start` itself: a span that starts one past it never trains the one symbol
            // the answer opens with, and an answer that opens with a guess opens scrambled.
            let span = pair.len().saturating_sub(*reply_start).max(1);
            let at = (*reply_start + (next() as usize) % span).min(pair.len() - 1);
            // No padding: a padded window trains the pad as if it were the text's next symbol, and
            // the pad is the most common symbol, so most of the gradient went on writing it. The
            // window is the pair's own symbols and nothing else.
            let window = pair[at.saturating_sub(context)..at].to_vec();
            let (loss, grad) = model.loss_and_grad(&window, pair[at]);
            total += loss;
            match &mut accumulated {
                None => accumulated = Some(grad),
                Some(sum) => {
                    for (a, b) in sum.embed.iter_mut().zip(grad.embed.iter()) { *a += *b / batch as f32; }
                    for (a, b) in sum.norm.iter_mut().zip(grad.norm.iter()) { *a += *b / batch as f32; }
                    for (la, lb) in sum.layers.iter_mut().zip(grad.layers.iter()) {
                        for (a, b) in la.norm1.iter_mut().zip(lb.norm1.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.wq.iter_mut().zip(lb.wq.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.wk.iter_mut().zip(lb.wk.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.wv.iter_mut().zip(lb.wv.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.wo.iter_mut().zip(lb.wo.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.norm2.iter_mut().zip(lb.norm2.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.w1.iter_mut().zip(lb.w1.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.b1.iter_mut().zip(lb.b1.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.w2.iter_mut().zip(lb.w2.iter()) { *a += *b / batch as f32; }
                        for (a, b) in la.b2.iter_mut().zip(lb.b2.iter()) { *a += *b / batch as f32; }
                    }
                }
            }
        }
        opt.step += 1;
        if let Some(sum) = accumulated {
            apply(&mut model, &sum, &mut opt, lr);
        }
        if step % 100 == 0 || step == 1 {
            // The number that matters is not the loss but whether the reply comes back, so the
            // check is the same answer the run ends with, taken every hundred steps: the step a
            // pair closes at is the number a budget is chosen from.
            let mut hit = 0usize;
            for (ask, say) in pairs {
                let (reply, _) = answer(&model, &alphabet, ask, context, 64);
                if reply == *say {
                    hit += 1;
                }
            }
            println!("step {step}: loss {:.4}, exact {hit}/{}, {:.1}s", total / batch as f32, pairs.len(), started.elapsed().as_secs_f64());
        }
    }
    let train_seconds = started.elapsed().as_secs_f64();
    let positions = steps * batch * context;
    println!("train: {positions} positions in {train_seconds:.1}s = {:.0} positions/s", positions as f64 / train_seconds);

    let answering = Instant::now();
    let mut right = 0usize;
    let mut drawn = 0usize;
    for (ask, say) in pairs {
        let (reply, symbols) = answer(&model, &alphabet, ask, context, 64);
        drawn += symbols;
        if reply == *say {
            right += 1;
        }
    }
    let mut held_right = 0usize;
    let mut held_drawn = 0usize;
    for (ask, say) in test_pairs {
        let (reply, symbols) = answer(&model, &alphabet, ask, context, 64);
        held_drawn += symbols;
        if reply == *say {
            held_right += 1;
        }
    }
    let answer_seconds = answering.elapsed().as_secs_f64();
    println!("answers: {right}/{} exact; {drawn} symbols in {answer_seconds:.2}s = {:.0} symbols/s", pairs.len(), drawn as f64 / answer_seconds);

    println!("held out: {held_right}/{} exact; {held_drawn} symbols", test_pairs.len());
    for (ask, say) in test_pairs.iter().take(3) {
        let (reply, _) = answer(&model, &alphabet, ask, context, 64);
        println!("  held {ASK}{ask} -> {reply}   (corpus: {say})");
    }
    for (ask, say) in pairs.iter().take(4) {
        let (reply, _) = answer(&model, &alphabet, ask, context, 64);
        println!("  {ASK}{ask} -> {reply}   (corpus: {say})");
    }
    let free = args.get(2).cloned().unwrap_or_else(|| String::from("الملف فين"));
    let (reply, _) = answer(&model, &alphabet, &free, context, 64);
    println!("  {ASK}{free} -> {reply}   (asked by the run, not by the corpus)");
}
