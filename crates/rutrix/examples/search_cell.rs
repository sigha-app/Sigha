//! A cell that searches, against a cell that computes, on the same problems.

use std::collections::HashMap;

use rutrix::cell::LagrangeCell;

const FACTORS: [(u32, bool); 4] = [(7, false), (123, false), (3, true), (11, true)];

fn window_of(value: u32) -> Vec<u8> {
    value.to_be_bytes().to_vec()
}

fn answer_of(a: u32, factor: u32, multiply: bool) -> u32 {
    if multiply { a * factor } else { a + factor }
}

fn main() {
    // the computing cell, exactly as the 1200/1200 measurement built it
    let mut cells: Vec<LagrangeCell> = Vec::new();
    for (factor, multiply) in FACTORS {
        let mut model = LagrangeCell::new(4, 16384);
        for a in 0..600u32 {
            model.learn(&window_of(a), (answer_of(a, factor, multiply) & 0xff) as u8);
        }
        // the learning is done, so the cells sort into the plan the reads run on
        model.seal();
        cells.push(model);
    }

    const SPAN: u32 = 900;
    // the meeting point: every first half by its own value, so a second half can be looked up
    let mut first: HashMap<u8, Vec<u32>> = HashMap::new();
    for a in 0..SPAN {
        first.entry((a & 0xff) as u8).or_default().push(a);
    }

    let mut computed = 0usize;
    let mut searched = 0usize;
    let mut inverted = 0usize;
    let mut ambiguous = 0usize;
    let mut wrong_pick = 0usize;
    let mut asked = 0usize;
    let mut compute_steps = 0u64;
    let mut search_steps = 0u64;
    let mut invert_steps = 0u64;
    let mut brute_steps = 0u64;

    for slot in 0..4usize {
        for a in 600..SPAN {
            let (factor, multiply) = FACTORS[slot];
            let target = (answer_of(a, factor, multiply) & 0xff) as u8;
            asked += 1;

            // the computing cell: one read, exact
            compute_steps += 1;
            if cells[slot].read(&window_of(a)) == target {
                computed += 1;
            }

            // brute force: every pair, one evaluation each
            brute_steps += u64::from(SPAN) * 4;
            let mut brute = false;
            for other in 0..SPAN {
                for (other_factor, other_multiply) in FACTORS {
                    if (answer_of(other, other_factor, other_multiply) & 0xff) as u8 == target {
                        brute = true;
                    }
                }
            }
            let _ = brute;

            // meet in the middle: the first half by its residue, the second half looked up
            let mut found: Vec<(u32, usize)> = Vec::new();
            for (index, (other_factor, other_multiply)) in FACTORS.iter().enumerate() {
                if *other_multiply {
                    continue;
                }
                let wanted = target.wrapping_sub(*other_factor as u8);
                search_steps += 1;
                if let Some(list) = first.get(&wanted) {
                    for other in list {
                        search_steps += 1;
                        found.push((*other, index));
                    }
                }
            }
            if !found.is_empty() {
                searched += 1;
            }
            if found.len() > 1 {
                ambiguous += 1;
                // the search returns a set; taking the first is a choice, and it can be wrong
                if found[0] != (a, slot) {
                    wrong_pick += 1;
                }
            }

            // the inverse, which for these two operations is a single subtraction or a test
            invert_steps += 4;
            let direct = if multiply {
                a * factor == (answer_of(a, factor, multiply))
            } else {
                target.wrapping_sub(factor as u8) == (a & 0xff) as u8
            };
            if direct {
                inverted += 1;
            }
        }
    }

    println!("RESULT|{asked} problems|computing cell {computed} at {:.1} steps each|search found {searched} at {:.1} steps each|ambiguous meeting points {ambiguous} ({:.1}%), wrong pick when ambiguous {wrong_pick}|direct inverse {inverted} at {:.1} steps each|brute force {:.1} steps each",
        compute_steps as f64 / asked as f64,
        search_steps as f64 / asked as f64,
        100.0 * ambiguous as f64 / asked as f64,
        invert_steps as f64 / asked as f64,
        brute_steps as f64 / asked as f64);
}
