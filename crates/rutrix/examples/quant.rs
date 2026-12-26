//! What the pair table costs in bits when its rows are quantised, measured on the same positions.
use rutrix::letters::Alphabet;
use rutrix::model::{load, Model, Shape, D, RANK, T, V};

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

fn binarise(values: &mut [f32], row: usize) {
    for chunk in values.chunks_mut(row) {
        let mut total = 0f32;
        for value in chunk.iter() {
            total += value.abs();
        }
        let scale = total / chunk.len() as f32;
        for value in chunk.iter_mut() {
            *value = if *value >= 0.0 { scale } else { -scale };
        }
    }
}

fn main() {
    let env_or_exit = |name: &str, fallback: &str| -> String {
        std::env::var(name).unwrap_or_else(|_| fallback.to_string())
    };
    let read_or_exit = |path: &str| -> String {
        match std::fs::read_to_string(path) {
            Ok(text) => text,
            Err(error) => {
                eprintln!("{path}: {error}");
                eprintln!("usage: TRAIN=<the training text> TEST=<the held-out text> CKPT=<the checkpoint> cargo run --release --example quant");
                std::process::exit(2);
            }
        }
    };
    let train_raw = read_or_exit(&env_or_exit("TRAIN", "/downloads/arabic_train.txt"));
    let test_raw = read_or_exit(&env_or_exit("TEST", "/downloads/arabic_test.txt"));
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let alphabet = Alphabet::from(&letters(&train_raw));
    let test = alphabet.encode(&letters(&test_raw));
    let shape = Shape { pair: true, shift: false, state: false, ..Shape::default() };
    let path = env_or_exit("CKPT", "/tmp/train_binary_attn.ckpt");
    let saved = match load(&path) {
        Some(saved) => saved,
        None => {
            eprintln!("{path}: no checkpoint to read");
            eprintln!("make one first: cargo run --release --example train_binary_attn -- 700 3");
            eprintln!("then: CKPT=/tmp/train_binary_attn.ckpt cargo run --release --example quant");
            std::process::exit(2);
        }
    };
    let float = Model::restore(&saved, shape);
    let base = bits(&float, &test);
    println!("QUANT|float|{base:.4} bits|measured");
    // one bit a weight, one scale a row: the multiply becomes a signed sum, which is what the
    // proposal asks for, and the figure says what the signs alone carry
    for (name, head, pair) in [("binary head only", true, false), ("binary pair only", false, true), ("binary both", true, true)] {
        let mut model = Model::restore(&saved, shape);
        if head {
            binarise(&mut model.head, D);
        }
        if pair {
            binarise(&mut model.pair_u, RANK);
        }
        let figure = bits(&model, &test);
        println!("QUANT|{name}|{figure:.4} bits|{:.4} worse|measured", figure - base);
    }
    for (name, levels) in [("8 bit", 255.0f32), ("6 bit", 63.0), ("4 bit", 15.0)] {
        let mut model = Model::restore(&saved, shape);
        quantise(&mut model.pair_u, RANK, levels);
        let figure = bits(&model, &test);
        println!("QUANT|{name}|{figure:.4} bits|{:.4} worse|measured", figure - base);
    }
}
