//! The head's weights on three inputs, printed.
//!
//! The weights are what the head's average is a proportion of, so this is where a reader
//! sees whether the head reads its input at all. Three inputs are printed and not one: a
//! head whose weights are the same for all three is a head that ignores the tokens, and one
//! line per input is what makes that visible.

use rutrix::forward::{head_weights, WIDTH};

fn main() -> std::process::ExitCode {
    let inputs: [&[u8]; 3] = [&[1, 3, 5, 7], &[2, 4, 0, 6], &[0, 0, 0, 0]];
    let mut seen: Vec<Vec<i64>> = Vec::new();
    for tokens in inputs {
        match head_weights(tokens) {
            Some(weights) => {
                println!("tokens {tokens:?}");
                for row in weights.chunks(WIDTH) {
                    println!("  {row:?}");
                }
                let total: i64 = weights.iter().sum();
                println!("  total {total}");
                seen.push(weights);
            }
            None => {
                println!("tokens {tokens:?}: refused");
                return std::process::ExitCode::FAILURE;
            }
        }
        println!();
    }
    let distinct = {
        let mut sorted = seen.clone();
        sorted.sort();
        sorted.dedup();
        sorted.len()
    };
    println!("distinct weight vectors: {distinct} of {}", seen.len());
    if distinct == seen.len() {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::FAILURE
    }
}
