//! What the pair table costs in bits when its rows are quantised, measured on the same positions.
use rutrix::letters::Alphabet;
use rutrix::model::{load, Model, Shape, RANK, T, V};

fn bits(model: &Model, test: &[u8]) -> f64 {
    let mut nll = 0f64;
    let mut seen = 0usize;
    for window in 0..8 {
        let at = window * (test.len() - T - 4) / 8;
        let (h, _, _, _, _) = model.forward(&test[at..at + T], false);
        let probs = model.logits(&h, &test[at..at + T]);
        for position in 0..T {
            let target = usize::from(test[at + position + 1]);
            nll -= f64::from(probs[position * V + target].max(1e-12)).log2();
            seen += 1;
        }
    }
    nll / seen as f64
}

fn quantise(values: &mut [f32], row: usize, levels: f32) {
    for chunk in values.chunks_mut(row) {
        let mut low = f32::INFINITY;
        let mut high = f32::NEG_INFINITY;
        for value in chunk.iter() {
            low = low.min(*value);
            high = high.max(*value);
        }
        let span = (high - low).max(1e-12);
        for value in chunk.iter_mut() {
            let step = ((*value - low) / span * levels).round();
            *value = low + step / levels * span;
        }
    }
}

fn main() {
    let train_raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read_to_string("/downloads/arabic_test.txt").expect("test");
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let alphabet = Alphabet::from(&letters(&train_raw));
    let test = alphabet.encode(&letters(&test_raw));
    let shape = Shape { lookup: true, pair: true, shift: false };
    let path = std::env::var("CKPT").unwrap_or_else(|_| "/tmp/train_binary_attn.ckpt".to_string());
    let saved = load(&path).expect("a checkpoint");
    let float = Model::restore(&saved, shape);
    let base = bits(&float, &test);
    println!("QUANT|float|{base:.4} bits|measured");
    for (name, levels) in [("8 bit", 255.0f32), ("6 bit", 63.0), ("4 bit", 15.0)] {
        let mut model = Model::restore(&saved, shape);
        quantise(&mut model.pair_u, RANK, levels);
        let figure = bits(&model, &test);
        println!("QUANT|{name}|{figure:.4} bits|{:.4} worse|measured", figure - base);
    }
}
