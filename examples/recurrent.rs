//! The accumulation with the state cut to a width and the map repeated before the read.

use rutrix::recurrent::{start, Model};

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let model = Model::new();

    let mut state = start();
    let mut states: Vec<[rutrix::eis::Eis; 3]> = Vec::with_capacity(test.len());
    for byte in &test {
        states.push(state);
        state = model.advance(&state, *byte);
    }

    let mut fixed = 0usize;
    for rounds in 1..=12 {
        let mut still = true;
        for window in states.iter().step_by(97) {
            let before = model.latent(window, rounds - 1);
            let after = model.latent(window, rounds);
            if before != after {
                still = false;
                break;
            }
        }
        if still {
            fixed = rounds;
            break;
        }
    }
    println!("the map reaches a fixed point at {fixed} rounds (0 means not within twelve)");

    println!("k | bits | accuracy | unknown | cycles a byte");
    for rounds in [0usize, 1, 2, 4, 8] {
        for bits in [12u32, 16, 18, 20, 24] {
            let mask = (1u64 << bits) - 1;
            let table = model.table_latent(&train, mask, rounds);
            let mut right = 0usize;
            let mut unknown = 0usize;
            for (index, window) in states.iter().enumerate().take(6000) {
                match model.predict_latent(window, &table, mask, rounds) {
                    Some((guess, _)) => {
                        if guess == test[index] {
                            right += 1;
                        }
                    }
                    None => unknown += 1,
                }
            }
            let cycles = if bits == 12 {
                let started = std::time::Instant::now();
                let mut answered = 0usize;
                for window in states.iter().take(1000) {
                    if model.predict_latent(window, &table, mask, rounds).is_some() {
                        answered += 1;
                    }
                }
                std::hint::black_box(answered);
                Some(started.elapsed().as_secs_f64() * 2.7e9 / 1000.0)
            } else {
                None
            };
            match cycles {
                Some(cycles) => println!(
                    "{rounds} | {bits} | {:.2}% | {:.2}% | {cycles:.0}",
                    100.0 * right as f64 / 6000.0,
                    100.0 * unknown as f64 / 6000.0
                ),
                None => println!(
                    "{rounds} | {bits} | {:.2}% | {:.2}% |",
                    100.0 * right as f64 / 6000.0,
                    100.0 * unknown as f64 / 6000.0
                ),
            }
        }
    }
}
