//! The reference ladder's number, with the line that says what it measured.
use rutrix::letters::Alphabet;
use rutrix::reference::{measure, LEVELS, START};

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    println!("# {} letters in the alphabet, {} trained on, {} held out", alphabet.len(), train.len(), test.len());
    for (name, stride) in [("every fourth letter", 4usize), ("whole test file", 1)] {
        println!("{}", measure(&train, &test, &LEVELS, START, stride, name).text());
    }
}
