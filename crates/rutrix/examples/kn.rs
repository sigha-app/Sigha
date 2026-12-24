//! The Kneser-Ney reference's number, with the ground it is a number about.
//!
//! Run: `cargo run --release --example kn [<corpus directory>]`, `/downloads` when it is not given.
use rutrix::kn::{GROUND_BITS, KneserNey, START, TOLERANCE};

/// One corpus file, and a sentence with its path when it is not there.
fn corpus(directory: &str, name: &str) -> Vec<u8> {
    let path = format!("{directory}/{name}");
    std::fs::read(&path).unwrap_or_else(|error| panic!("the corpus {path}: {error}"))
}

fn main() {
    let directory = std::env::args().nth(1).unwrap_or_else(|| "/downloads".to_string());
    let train_raw = corpus(&directory, "arabic_train.txt");
    let test_raw = corpus(&directory, "arabic_test.txt");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = rutrix::letters::Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let model = KneserNey::build(&train);
    let (bits, positions) = model.measure(&test, START);
    println!("KN|{bits:.4}|ground {positions}|train {} symbols|test {} symbols", train.len(), test.len());
    // the number is a measurement and not a test: it is printed with the ground it is a number
    // about, and the pinned figure beside it, so a reader can see whether it still holds
    let gap = (bits - GROUND_BITS).abs();
    println!(
        "GROUND|{positions} positions|{bits:.4} bits|pinned {GROUND_BITS}|difference {gap:.4}|{}",
        if gap <= TOLERANCE { "within the tolerance" } else { "outside the tolerance" }
    );
}
