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

/// One rule: the ways a person asks for it, and the reply every one of them gets.
///
/// The corpus is generated from this table and not written by hand, because a number measured on
/// hand-written pairs cannot say which rule it was a number about. A rule's phrasings are split by
/// their place: the first [`TRAIN_UPTO`] are trained on and the rest are held out, so every rule
/// has a trained side and a held-out side and the shared thing is named.
struct Rule {
    phrasings: &'static [&'static str],
    say: &'static str,
}

/// How many of a rule's phrasings are trained on; the rest are held out.
const TRAIN_UPTO: usize = 6;

const RULES: [Rule; 20] = [
    Rule { say: "اسمي روتريكس", phrasings: &["اسمك ايه", "اسمك مين", "ايه اسمك", "انت اسمك ايه", "قولي اسمك", "اسمك ايه بالظبط", "ممكن اعرف اسمك", "اسمك ايه لو سمحت", "انا عايز اعرف اسمك", "ايه اسمك انت"] },
    Rule { say: "انا موديل صغير على جهازك", phrasings: &["انت مين", "مين انت", "انت ايه", "ايه انت", "انت مين بالظبط", "ممكن تقولي انت مين", "انت مين لو سمحت", "انا عايز اعرف انت مين", "انت ايه بالظبط", "قولي انت مين"] },
    Rule { say: "بقرا واكتب واتعلم", phrasings: &["بتعمل ايه", "بتعمل ايش", "ايه شغلك", "بتشتغل في ايه", "شغلك ايه", "بتعمل ايه بالظبط", "ممكن تقولي بتعمل ايه", "ايه اللي بتعمله", "بتعمل ايه دلوقتي", "قولي بتعمل ايه"] },
    Rule { say: "احمد عملي", phrasings: &["مين عملك", "مين اللي عملك", "مين صاحبك", "مين اللي بنالك", "انت منين", "مين اللي سواك", "مين عملك انت", "مين اللي عملك ده", "مين اللي صنعك", "مين اللي عاملك"] },
    Rule { say: "ايوه بفهم عربي", phrasings: &["انت بتفهم عربي", "بتفهم عربي", "تفهم عربي", "انت فاهم عربي", "بتعرف عربي", "انت بتعرف عربي", "بتفهم عربي ولا لا", "انت بتفهم عربي صح", "ممكن تفهم عربي", "بتتكلم عربي"] },
    Rule { say: "مكتوب برست", phrasings: &["المحرك مكتوب بايه", "المحرك بايه", "المحرك معمول بايه", "المحرك مكتوب باي لغة", "المحرك باي لغة", "المحرك مكتوب ازاي", "المحرك بكام لغة", "المحرك معمول باي لغة", "المحرك مكتوب بايه بالظبط", "المحرك اتبني بايه"] },
    Rule { say: "الوزن في ملف بره الريبو", phrasings: &["فين الوزن", "الوزن فين", "الوزن موجود فين", "فين ملف الوزن", "الوزن بيتخزن فين", "فين بتحفظ الوزن", "الوزن فين بالظبط", "ممكن تقولي الوزن فين", "فين الوزن بتاعك", "الوزن مكانه فين"] },
    Rule { say: "ابعتلي المسار", phrasings: &["عايز افتح ملف", "محتاج افتح ملف", "عايز اقرا ملف", "محتاج اقرا ملف", "عايز تفتح ملف", "ممكن تفتح ملف", "عايز افتح ملف لو سمحت", "محتاج تفتحلي ملف", "عايز اشوف ملف", "محتاج اشوف ملف"] },
    Rule { say: "في مجلد التنزيلات", phrasings: &["الملف فين", "فين الملف", "الملف موجود فين", "فين ملفي", "الملف بيتحفظ فين", "فين بلاقي الملف", "الملف فين بالظبط", "ممكن تقولي الملف فين", "فين مكان الملف", "الملف مكانه فين"] },
    Rule { say: "ابعت الصورة الاول", phrasings: &["عايز احول صورة", "محتاج احول صورة", "عايز احول صورة لصيغة", "محتاج احول صورة لصيغة", "عايز تغير صيغة صورة", "ممكن تحول صورة", "عايز احول صورة لو سمحت", "محتاج احول صورة تانيه", "عايز احول الصورة", "محتاج احول الصورة"] },
    Rule { say: "اكتب المسألة", phrasings: &["عايز احسب", "محتاج احسب", "عايز احسب حاجة", "محتاج احسب حاجة", "عايز اعمل حساب", "ممكن تحسبلي", "عايز احسب لو سمحت", "محتاج تحسبلي حاجة", "عايز احسب مسألة", "محتاج احسب مسألة"] },
    Rule { say: "ايوه قولي عايز ايه", phrasings: &["ينفع تساعدني", "ممكن تساعدني", "تقدر تساعدني", "ينفع تساعدني شوية", "محتاج مساعدة", "ممكن تساعدني في حاجة", "ينفع تساعدني لو سمحت", "تقدر تساعدني في حاجة", "عايز مساعدة", "محتاج تساعدني"] },
    Rule { say: "ميتين الف تقريبا", phrasings: &["عندك كام باراميتر", "كام باراميتر عندك", "عندك كام بارامتر", "عدد الباراميتر كام", "الباراميتر كام", "عندك كام وزن", "كام وزن عندك", "عندك كام باراميتر بالظبط", "ممكن تقولي كام باراميتر", "عدد الاوزان كام"] },
    Rule { say: "بالفارق مش من الصفر", phrasings: &["بتتعلم ازاي", "بتتعلم كيف", "ازاي بتتعلم", "ازاي بتتعلم انت", "بتتعلم ازاي بالظبط", "ممكن تقولي بتتعلم ازاي", "بتعلم ازاي", "ازاي بيتم التعلم", "بتتعلم ازاي ده", "ازاي بتزيد معرفتك"] },
    Rule { say: "العفو", phrasings: &["شكرا", "متشكر", "شكرا ليك", "شكرا جدا", "الف شكر", "متشكر جدا", "شكرا يا صاحبي", "تسلم", "شكرا علي مساعدتك", "الف شكر ليك"] },
    Rule { say: "صباح النور", phrasings: &["صباح الخير", "صباح الفل", "صباح النور", "صباحك سعيد", "صباح الخير عليك", "صباح الورد", "صباحك فل", "صباح الخيرات", "صباح الخير يا صاحبي", "صباحك سكر"] },
    Rule { say: "سلام", phrasings: &["مع السلامة", "سلام", "باي", "الى اللقاء", "اشوفك بعدين", "مع السلامة يا صاحبي", "سلام عليكم", "تصبح علي خير", "الى اللقاء قريب", "باي باي"] },
    Rule { say: "لا يقبل القسمة الا على نفسه وواحد", phrasings: &["العدد الاولي", "ايه هو العدد الاولي", "العدد الاولي يعني ايه", "تعريف العدد الاولي", "ايه العدد الاولي", "العدد الاولي ايه", "اشرحلي العدد الاولي", "العدد الاولي معناه ايه", "يعني ايه عدد اولي", "العدد الاولي تعريفه ايه"] },
    Rule { say: "لغة دقيقة", phrasings: &["الرياضيات", "ايه الرياضيات", "الرياضيات يعني ايه", "الرياضيات ايه", "تعريف الرياضيات", "اشرحلي الرياضيات", "الرياضيات معناها ايه", "ايه معني الرياضيات", "الرياضيات دي ايه", "قولي عن الرياضيات"] },
    Rule { say: "لا انا شغال", phrasings: &["انت تعبان", "تعبان", "انت تعبان ولا لا", "انت متعب", "حاسس انك تعبان", "انت تعبان ليه", "ممكن تكون تعبان", "انت تعبان دلوقتي", "انت متعب ولا لا", "انته تعبان"] },
];

/// Rules the model never trains on: the control. A reply here that is right is a guess or a leak,
/// and either one makes every other number in the run worth nothing.
const CONTROL: [Rule; 2] = [
    Rule { say: "الجو حر", phrasings: &["الجو عامل ايه", "الجو ايه النهاردة", "ايه اخبار الجو", "الجو حر ولا برد", "الجو عامل ايه عندك", "الطقس عامل ايه", "الجو النهاردة عامل ايه", "ايه الجو", "الجو كويس", "الدنيا حر ولا لا"] },
    Rule { say: "شارع التحرير", phrasings: &["اسم الشارع ايه", "الشارع اسمه ايه", "فين الشارع", "اسم الشارع", "الشارع فين", "ايه اسم الشارع", "قولي اسم الشارع", "الشارع اسمه", "فين عنوان الشارع", "اسم الشارع ده ايه"] },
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

/// Every weight of the model, in one order.
fn tensors(model: &mut Transformer) -> Vec<&mut Vec<f32>> {
    let mut out: Vec<&mut Vec<f32>> = vec![&mut model.embed, &mut model.norm];
    for layer in model.layers.iter_mut() {
        out.push(&mut layer.norm1);
        out.push(&mut layer.wq);
        out.push(&mut layer.wk);
        out.push(&mut layer.wv);
        out.push(&mut layer.wo);
        out.push(&mut layer.norm2);
        out.push(&mut layer.w1);
        out.push(&mut layer.b1);
        out.push(&mut layer.w2);
        out.push(&mut layer.b2);
    }
    out
}

/// The step, every weight and both moments, to one file: a run that is longer than one sitting is
/// a run that has to be able to stop, and a dump that leaves the moments out resumes as a fresh
/// optimiser on old weights, which is a different run wearing the same name.
fn dump(model: &mut Transformer, opt: &Opt, step: u32, path: &str) {
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(&step.to_le_bytes());
    for tensor in tensors(model) {
        for value in tensor.iter() {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
    }
    for slot in 0..opt.m.len() {
        for value in opt.m[slot].iter() {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        for value in opt.v[slot].iter() {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
    }
    std::fs::write(path, &bytes).expect("write the dump");
}

fn undump(model: &mut Transformer, opt: &mut Opt, path: &str) -> u32 {
    let bytes = std::fs::read(path).expect("read the dump");
    let step = u32::from_le_bytes(bytes[0..4].try_into().expect("four"));
    let mut at = 4usize;
    for tensor in tensors(model) {
        for value in tensor.iter_mut() {
            *value = f32::from_le_bytes(bytes[at..at + 4].try_into().expect("four"));
            at += 4;
        }
    }
    for slot in 0..opt.m.len() {
        for index in 0..opt.m[slot].len() {
            opt.m[slot][index] = f32::from_le_bytes(bytes[at..at + 4].try_into().expect("four"));
            at += 4;
        }
        for index in 0..opt.v[slot].len() {
            opt.v[slot][index] = f32::from_le_bytes(bytes[at..at + 4].try_into().expect("four"));
            at += 4;
        }
    }
    step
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
    // The corpus is the rules, generated: every phrasing of every rule is a pair, and a rule's
    // first `TRAIN_UPTO` phrasings are trained on while the rest are held out. The held-out side
    // asks for an answer the model has seen, in words it has not, which is the only shape in which
    // the held-out number is about carrying a mapping.
    let mut train_all: Vec<(&str, &str)> = Vec::new();
    let mut held_all: Vec<(&str, &str)> = Vec::new();
    for rule in RULES.iter() {
        for (place, ask) in rule.phrasings.iter().enumerate() {
            if place < TRAIN_UPTO {
                train_all.push((*ask, rule.say));
            } else {
                held_all.push((*ask, rule.say));
            }
        }
    }
    let control_all: Vec<(&str, &str)> = CONTROL.iter().flat_map(|rule| rule.phrasings.iter().map(move |ask| (*ask, rule.say))).collect();
    let count: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(train_all.len()).min(train_all.len());
    let pairs = &train_all[..count];
    let test_pairs: &[(&str, &str)] = &held_all;
    // The alphabet is built from everything the run will ever read, held-out and control included:
    // a letter the training text never had would read as symbol zero in a held-out question, and
    // that is a measurement of the alphabet and not of the model.
    let mut all_text = corpus(pairs);
    all_text.push_str(&corpus(test_pairs));
    all_text.push_str(&corpus(&control_all));
    let letters: Vec<u32> = all_text.chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&letters);
    let train_letters: Vec<u32> = corpus(pairs).chars().map(|c| c as u32).collect();
    let stream = alphabet.encode(&train_letters);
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
    let dump_path = std::env::var("DUMP").ok();
    let mut done = 0u32;
    if let Some(path) = &dump_path {
        if std::path::Path::new(path).exists() {
            done = undump(&mut model, &mut opt, path);
            println!("resumed at step {done}");
        }
    }
    let started = Instant::now();
    for step in (done as usize + 1)..=steps {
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
        if step % 1000 == 0 {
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
            let mut held_hit = 0usize;
            for (ask, say) in test_pairs {
                let (reply, _) = answer(&model, &alphabet, ask, context, 64);
                if reply == *say {
                    held_hit += 1;
                }
            }
            let mut control_hit = 0usize;
            for (ask, say) in &control_all {
                let (reply, _) = answer(&model, &alphabet, ask, context, 64);
                if reply == *say {
                    control_hit += 1;
                }
            }
            println!(
                "step {step}: loss {:.4} | train {hit}/{} | held {held_hit}/{} | control {control_hit}/{} | {:.1}s",
                total / batch as f32,
                pairs.len(),
                test_pairs.len(),
                control_all.len(),
                started.elapsed().as_secs_f64()
            );
        }
    }
    if let Some(path) = &dump_path {
        dump(&mut model, &mut opt, steps as u32, path);
        println!("dumped at step {steps} to {path}");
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
