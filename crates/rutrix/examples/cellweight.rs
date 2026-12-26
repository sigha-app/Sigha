//! The cell is the weight.
//!
//! Forty nine cells, each three coordinates of sixteen bits reduced modulo 65521. There is no
//! embedding and no projection: a byte enters the cells directly at the places it occupies in the
//! window, and nothing connects a symbol to a cell but its position. The cells are the model's whole
//! state - 49 x 48 bits, 294 bytes - and training is counting: one pass, and the prediction comes
//! from the counts.

use std::env;

const MOD: u32 = 65521;
// the covering number: 120 floors of 7 cells, from the BCC covering density in three dimensions
const FLOORS: usize = 120;
const PER_FLOOR: usize = 7;
const CELLS: usize = FLOORS * PER_FLOOR;
const WINDOW: usize = 63;
const ALPHA: f64 = 0.5;

fn main() {
    let train_path =
        env::var("TRAIN").unwrap_or_else(|_| "/downloads/arabic_train-98ded7d1.txt".to_string());
    let test_path =
        env::var("TEST").unwrap_or_else(|_| "/downloads/arabic_test-7c1e1cf0.txt".to_string());
    let positions: usize = env::var("EVAL_POS").ok().and_then(|v| v.parse().ok()).unwrap_or(512);
    let mix: f64 = env::var("MIX").ok().and_then(|v| v.parse().ok()).unwrap_or(4.0);
    let key_bits: u32 = env::var("KEY_BITS").ok().and_then(|v| v.parse().ok()).unwrap_or(16);
    let slots: usize = 1usize << key_bits;
    let key_mask: usize = slots - 1;

    let train = std::fs::read(&train_path).expect("the training bytes");
    let test = std::fs::read(&test_path).expect("the test bytes");

    // the state: forty nine cells of three coordinates, and nothing else. It is written before it
    // is read on every pass, so it starts unset rather than zeroed and thrown away.
    let mut cells: [[u32; 3]; CELLS];

    // one bit position a table: the key is the fold of the cells, and the bits of this byte already
    // known ride in the low eight bits of the key
    let mut counts = vec![[0u32; 2]; 8 * slots];
    // the key: two folds over halves of the flower, so it spans more than one modulus
    let fold = |cells: &[[u32; 3]; CELLS]| -> usize {
        let mut first = 0u32;
        let mut second = 0u32;
        for (index, cell) in cells.iter().enumerate() {
            let term = cell[0] + 7 * cell[1] + 49 * cell[2] + (index as u32 + 1) * 131;
            if index < CELLS / 2 {
                first = (first + term) % MOD;
            } else {
                second = (second + term) % MOD;
            }
        }
        (first as usize) ^ ((second as usize) << 8)
    };
    let enter = |cells: &mut [[u32; 3]; CELLS], window: &[u8]| {
        for (position, byte) in window.iter().enumerate() {
            // a position enters its own cell and the six around it in the flower, so the flower
            // covers the window and the window does not leave most of it empty
            let floor = position % FLOORS;
            let slot = position / FLOORS;
            let cell = floor * PER_FLOOR + slot % PER_FLOOR;
            let offset = (slot + 1) as u32;
            for around in 0..PER_FLOOR {
                let target = floor * PER_FLOOR + around;
                cells[target][0] = (cells[target][0] + u32::from(*byte)) % MOD;
                cells[target][1] = (cells[target][1] + u32::from(*byte) * offset) % MOD;
                cells[target][2] =
                    (cells[target][2] + u32::from(*byte) * offset % MOD * offset) % MOD;
            }
            let _ = cell;
        }
    };

    // the pass: the state moves along the text, and every position teaches the counts
    let mut trained = 0usize;
    for at in 0..train.len().saturating_sub(WINDOW + 1) {
        // the state is built from this window alone: the same distribution in training and in the
        // measurement, and no drift from the text before it
        cells = [[0u32; 3]; CELLS];
        enter(&mut cells, &train[at..at + WINDOW]);
        let target = train[at + WINDOW];
        let key = fold(&cells);
        let mut partial = 0usize;
        for position in 0..8 {
            let bit = usize::from((target >> (7 - position)) & 1);
            counts[(position * slots + (key ^ (partial << 4))) & key_mask][bit] += 1;
            partial = (partial << 1) | bit;
        }
        trained += 1;
    }

    // the evaluation: the first `positions` characters of the test text and every byte of them
    let mut cost = 0f64;
    let mut bytes = 0usize;
    let mut characters = 0usize;
    let mut cells = [[0u32; 3]; CELLS];
    let start = WINDOW.min(test.len());
    enter(&mut cells, &test[..start]);
    for at in start..test.len() {
        if characters >= positions {
            break;
        }
        let target = test[at];
        if target & 0xC0 != 0x80 {
            characters += 1;
        }
        let key = fold(&cells) & key_mask;
        let mut partial = 0usize;
        for position in 0..8 {
            let bit = usize::from((target >> (7 - position)) & 1);
            let slot = &counts[(position * slots + (key ^ (partial << 4))) & key_mask];
            let total = f64::from(slot[0] + slot[1]);
            let p = (f64::from(slot[bit]) + ALPHA * 0.5) / (total + ALPHA);
            cost -= p.max(1e-12).log2();
            partial = (partial << 1) | bit;
        }
        bytes += 1;
        if at + 1 < test.len() {
            enter(&mut cells, &test[at + 1 - WINDOW..at + 1]);
        }
    }
    let state_bytes = CELLS * 6;
    println!(
        "CELLWEIGHT|{CELLS} cells x 48 bits|state {state_bytes} bytes|key {key_bits} bits|{} keys|{trained} positions trained|{:.4} bits a byte|{:.4} bits a character|{characters} characters|measured",
        counts.iter().filter(|slot| slot[0] + slot[1] > 0).count(),
        cost / bytes as f64,
        cost / characters as f64
    );
    let _ = mix;
}
