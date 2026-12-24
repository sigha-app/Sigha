use rutrix::pattern::{Ladder, Pass};

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    for (label, lengths) in [
        ("32/16/8/4", vec![32usize, 16, 8, 4]),
        ("16/8/4", vec![16usize, 8, 4]),
    ] {
        for min_top in [1u16, 2] {
            let ladder = Ladder::build(&train, Pass::binary(3), &lengths).with_ratio(0.0).with_min_top(min_top);
            let long = *lengths.first().expect("longest");
            let mut right = 0usize;
            let mut total = 0usize;
            let mut levels = [0usize; 5];
            for position in long..test.len() - 1 {
                let window: Vec<u32> = test[position - long..position].iter().map(|b| u32::from(*b)).collect();
                let (byte, level) = ladder.read(&window);
                if byte == test[position] { right += 1; }
                let slot = match level.length { 0 => 4, 32 => 0, 16 => 1, 8 => 2, _ => 3 };
                levels[slot] += 1;
                total += 1;
            }
            println!("{label} min_top {min_top}: {right}/{total} = {:.2}%, levels {levels:?}", 100.0 * right as f64 / total as f64);
        }
    }
}
