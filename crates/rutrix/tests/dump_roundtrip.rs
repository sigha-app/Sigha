//! The dump gives back the run, not only the weights.
//!
//! Two tests, and they are the reason the file carries the draw's state:
//!
//! - a model saved and read back is the same model, weight for weight;
//! - twenty steps in one sitting and ten, a save, a load and ten more land on the same weights.
//!
//! The second is the one that failed before the draw was carried: the resumed run re-drew its
//! batches from the seed and ended somewhere else, and nothing in the file said so.

use rutrix::dump::{checksum, load, save, Schedule};
use rutrix::transformer::{Config, Transformer};

const D: usize = 8;
const LAYERS: usize = 1;
const HEADS: usize = 2;
const CONTEXT: usize = 8;
const SEED: u64 = 0x2545_f491_4f6c_dd1d;

fn config() -> Config {
    Config { d: D, layers: LAYERS, heads: HEADS, context: CONTEXT, vocab: 256 }
}

fn zeros(n: usize) -> Vec<f32> {
    vec![0.0; n]
}

/// One step of plain gradient descent, so the test measures the resume and not the optimiser.
fn step(model: &mut Transformer, window: &[u8], last: u8, lr: f32) {
    let (_, grad) = model.loss_and_grad(window, last);
    let tensors: [&mut Vec<f32>; 2] = [&mut model.embed, &mut model.norm];
    let grads: [&Vec<f32>; 2] = [&grad.embed, &grad.norm];
    for (param, grad) in tensors.into_iter().zip(grads) {
        for (value, slope) in param.iter_mut().zip(grad.iter()) {
            *value -= lr * slope;
        }
    }
    for (layer, grad) in model.layers.iter_mut().zip(grad.layers.iter()) {
        let pairs: [(&mut Vec<f32>, &Vec<f32>); 10] = [
            (&mut layer.norm1, &grad.norm1),
            (&mut layer.wq, &grad.wq),
            (&mut layer.wk, &grad.wk),
            (&mut layer.wv, &grad.wv),
            (&mut layer.wo, &grad.wo),
            (&mut layer.norm2, &grad.norm2),
            (&mut layer.w1, &grad.w1),
            (&mut layer.b1, &grad.b1),
            (&mut layer.w2, &grad.w2),
            (&mut layer.b2, &grad.b2),
        ];
        for (param, grad) in pairs {
            for (value, slope) in param.iter_mut().zip(grad.iter()) {
                *value -= lr * slope;
            }
        }
    }
}

/// The windows a run draws: one generator, one state, and the state is what a resume needs back.
struct Draw(u64);

impl Draw {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn train(model: &mut Transformer, corpus: &[u8], draw: &mut Draw, steps: usize) {
    for _ in 0..steps {
        let start = (draw.next() as usize) % (corpus.len() - CONTEXT - 1);
        step(model, &corpus[start..start + CONTEXT], corpus[start + CONTEXT], 0.01);
    }
}

#[test]
fn a_saved_model_comes_back_weight_for_weight() {
    let mut model = Transformer::new(config(), SEED);
    let before = checksum(&mut model);
    let path = std::env::temp_dir().join("rutrix-dump-roundtrip.bin");
    let path = path.to_str().expect("a temp path");
    save(&mut model, 7, 0x1234_5678_9abc_def0, Schedule { total: 20, peak: 0.01, warmup: 5.0 }, path);
    let mut other = Transformer::new(config(), 99);
    let (step, draw, planned) = load(&mut other, path);
    assert_eq!(step, 7, "the step comes back");
    assert_eq!(draw, 0x1234_5678_9abc_def0, "the draw's state comes back");
    assert_eq!(planned, Some(Schedule { total: 20, peak: 0.01, warmup: 5.0 }), "the plan comes back");
    assert_eq!(checksum(&mut other), before, "every weight comes back");
}

#[test]
fn ten_steps_and_a_resume_land_where_twenty_steps_land() {
    let corpus = rutrix::train::generated(7, 512);

    let mut whole = Transformer::new(config(), SEED);
    let mut draw = Draw(SEED);
    train(&mut whole, &corpus, &mut draw, 20);
    let expected = checksum(&mut whole);

    let path = std::env::temp_dir().join("rutrix-dump-resume.bin");
    let path = path.to_str().expect("a temp path");
    let mut first = Transformer::new(config(), SEED);
    let mut draw = Draw(SEED);
    train(&mut first, &corpus, &mut draw, 10);
    save(&mut first, 10, draw.0, Schedule { total: 20, peak: 0.01, warmup: 5.0 }, path);

    let mut second = Transformer::new(config(), 4242);
    let (step, state, _) = load(&mut second, path);
    assert_eq!(step, 10);
    let mut draw = Draw(state);
    train(&mut second, &corpus, &mut draw, 10);

    assert_eq!(checksum(&mut second), expected, "a resumed run is the run it resumed");
}

/// The failure the draw's state exists to prevent: without it the resume re-draws from the seed.
#[test]
fn a_resume_that_drops_the_draw_lands_somewhere_else() {
    let corpus = rutrix::train::generated(7, 512);

    let mut whole = Transformer::new(config(), SEED);
    let mut draw = Draw(SEED);
    train(&mut whole, &corpus, &mut draw, 20);
    let expected = checksum(&mut whole);

    let mut first = Transformer::new(config(), SEED);
    let mut draw = Draw(SEED);
    train(&mut first, &corpus, &mut draw, 10);

    let mut second = Transformer::new(config(), 4242);
    let mut fresh = Draw(SEED);
    let (_, grad) = second.loss_and_grad(&corpus[..CONTEXT], corpus[CONTEXT]);
    drop(grad);
    let mut copy = Transformer::new(config(), SEED);
    let mut same = Draw(SEED);
    train(&mut copy, &corpus, &mut same, 10);
    // the weights of the first ten steps, carried by hand and not by the file
    second.embed = copy.embed.clone();
    second.norm = copy.norm.clone();
    for (a, b) in second.layers.iter_mut().zip(copy.layers.iter()) {
        a.norm1 = b.norm1.clone();
        a.wq = b.wq.clone();
        a.wk = b.wk.clone();
        a.wv = b.wv.clone();
        a.wo = b.wo.clone();
        a.norm2 = b.norm2.clone();
        a.w1 = b.w1.clone();
        a.b1 = b.b1.clone();
        a.w2 = b.w2.clone();
        a.b2 = b.b2.clone();
    }
    let _ = zeros(0);
    train(&mut second, &corpus, &mut fresh, 10);
    assert_ne!(checksum(&mut second), expected, "a re-drawn run is a different run");
}
