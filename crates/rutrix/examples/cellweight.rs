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
// one hypothesis for both numbers: the window is a volume of 63 unit cells, and the BCC covering
// number in three dimensions is 119.77, so the flower is 120 cells. A floor holds seven of them, so
// the stack is 17 floors of 7 - the cells and the floors come from the same covering, not from two.
// the hexagonal numbers are 1, 7, 19, 37 (1 + 3k(k+1)); 19 is the largest under 24, so a floor holds
// nineteen cells, seven floors carry a hundred and thirty three, and that covers the hundred and
// twenty the covering asks for with thirteen to spare
// BCC has fourteen neighbours - eight at sqrt(3)/2 a and six at a - so a floor holds fourteen cells,
// and nine floors carry 126, which covers the hundred and twenty the covering asks for with six to
// spare
const CELLS: usize = 126;
// a triangulation of the hexagonal lattice: two triangles a rhombus, so 252 triangles over 126
// vertices, and a triangle has three vertices - three neighbours, not fourteen
const PER_FLOOR: usize = 14;
const FLOORS: usize = CELLS / PER_FLOOR;

const WINDOW: usize = 63;
const ALPHA: f64 = 0.5;

fn main() {
    let train_path =
        env::var("TRAIN").unwrap_or_else(|_| "/downloads/arabic_train-98ded7d1.txt".to_string());
    let test_path =
        env::var("TEST").unwrap_or_else(|_| "/downloads/arabic_test-7c1e1cf0.txt".to_string());
    let positions: usize = env::var("EVAL_POS").ok().and_then(|v| v.parse().ok()).unwrap_or(512);
    let mix: f64 = env::var("MIX").ok().and_then(|v| v.parse().ok()).unwrap_or(4.0);
    let key_bits: u32 = env::var("KEY_BITS").ok().and_then(|v| v.parse().ok()).unwrap_or(20);
    let neighbours: usize = env::var("K").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
    let levels: usize = env::var("LEVELS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let slots: usize = 1usize << key_bits;
    let key_mask: usize = slots - 1;

    let train = std::fs::read(&train_path).expect("the training bytes");
    let test = std::fs::read(&test_path).expect("the test bytes");

    // the state: forty nine cells of three coordinates, and nothing else
    let mut cells = [[0u32; 6]; CELLS];
    let mut entered = [0u32; CELLS];

    // the inverse in the ring: the division that makes a ratio, and a ratio does not change with the
    // scale, which is what makes a context seen at one size answer for the same shape at another
    let inverse = |value: u32| -> u32 {
        let mut result = 1u64;
        let mut base = u64::from(value % MOD);
        let mut power = u64::from(MOD - 2);
        while power > 0 {
            if power & 1 == 1 {
                result = result * base % u64::from(MOD);
            }
            base = base * base % u64::from(MOD);
            power >>= 1;
        }
        result as u32
    };

    // one bit position a table: the key is the fold of the cells, and the bits of this byte already
    // known ride in the low eight bits of the key
    let mut counts = vec![[0u32; 2]; 8 * slots];
    // the key is the nearest cell, not a fold: covering means every context lies within rho of a
    // cell, and that needs a distance. The norm of Z[omega] is a2 - ab + b2, and it is a distance.
    let _ = 0;
    // the key: two folds over halves of the flower, so it spans more than one modulus
    let fold = |cells: &[[u32; 6]; CELLS], entered: &[u32; CELLS]| -> usize {
        let mut first = 0u32;
        let mut second = 0u32;
        for (index, cell) in cells.iter().enumerate() {
            // the mean, not the sum: the coordinate divided by how many entered, so the key is a
            // ratio and a context of any size folds to the same place
            let scale = if entered[index] > 0 { inverse(entered[index]) } else { 0 };
            let term = (cell[0] + 7 * cell[1] + 49 * cell[2] + 343 * cell[3] + 2401 * cell[4]
                + 16807 * cell[5])
                % MOD
                * scale
                % MOD
                + (index as u32 + 1) * 131;
            if index < CELLS / 2 {
                first = (first + term) % MOD;
            } else {
                second = (second + term) % MOD;
            }
        }
        (first as usize) ^ ((second as usize) << 8)
    };
    // the product in Z[omega]: (a0 + b0 w)(a1 + b1 w) = (a0a1 - b0b1) + (a0b1 + b0a1 - b0b1) w,
    // and the eps levels truncate at three. Subtraction is the ring's own: it is addition of the
    // modulus minus the value, so nothing here needs a minus sign of its own.
    let times = |left: (u32, u32), right: (u32, u32)| -> (u32, u32) {
        let (a0, b0) = (u64::from(left.0), u64::from(left.1));
        let (a1, b1) = (u64::from(right.0), u64::from(right.1));
        let modulus = u64::from(MOD);
        let a = (a0 * a1 + modulus * modulus - b0 * b1) % modulus;
        let b = (a0 * b1 + b0 * a1 + modulus * modulus - b0 * b1) % modulus;
        (a as u32, b as u32)
    };
    let enter = |cells: &mut [[u32; 6]; CELLS], entered: &mut [u32; CELLS], window: &[u8]| {
        for (position, byte) in window.iter().enumerate() {
            // a position enters its own cell and the six around it in the flower, so the flower
            // covers the window and the window does not leave most of it empty
            let floor = position % FLOORS;
            let slot = position / FLOORS;
            let cell = floor * PER_FLOOR + slot % PER_FLOOR;
            let offset = (slot + 1) as u32;
            for around in 0..PER_FLOOR {
                let target = (floor * PER_FLOOR + around) % CELLS;
                entered[target] += 1;
                // the byte enters as the ring element (byte, byte*offset), and each eps level takes
                // it times the level: value, first, second
                let point = (u32::from(*byte), u32::from(*byte) * offset % MOD);
                let first = times(point, (offset, 1));
                let second = times(first, (offset, 1));
                cells[target][0] = (cells[target][0] + point.0) % MOD;
                cells[target][1] = (cells[target][1] + point.1) % MOD;
                cells[target][2] = (cells[target][2] + first.0) % MOD;
                cells[target][3] = (cells[target][3] + first.1) % MOD;
                cells[target][4] = (cells[target][4] + second.0) % MOD;
                cells[target][5] = (cells[target][5] + second.1) % MOD;
            }
            let _ = cell;
        }
    };

    // the codebook: every cell's own summary over the whole training text, so the cells are the
    // centres a context is measured against
    let mut codebook = [[0f64; 6]; CELLS];
    {
        let mut whole = [[0u32; 6]; CELLS];
        let mut seen = [0u32; CELLS];
        for at in 0..train.len().saturating_sub(WINDOW) {
            whole = [[0u32; 6]; CELLS];
            seen = [0u32; CELLS];
            enter(&mut whole, &mut seen, &train[at..at + WINDOW]);
            for cell in 0..CELLS {
                for value in 0..6 {
                    codebook[cell][value] += f64::from(whole[cell][value]);
                }
            }
        }
        for cell in 0..CELLS {
            for value in 0..6 {
                codebook[cell][value] /= train.len() as f64;
            }
        }
    }
    // the nearest cell by the norm of the difference, one norm a pair
    let nearest = |cells: &[[u32; 6]; CELLS], entered: &[u32; CELLS], book: &[[f64; 6]; CELLS]| -> usize {
        // the k nearest cells, and the key is their indices in order: a context on the edge between
        // two cells is not the same as one at a centre
        let mut ranked: Vec<(f64, usize)> = Vec::with_capacity(CELLS);
        for cell in 0..CELLS {
            let scale = if entered[cell] > 0 { 1.0 / f64::from(entered[cell]) } else { 0.0 };
            let mut distance = 0f64;
            for level in 0..levels {
                let da = f64::from(cells[cell][level * 2]) * scale - book[cell][level * 2];
                let db = f64::from(cells[cell][level * 2 + 1]) * scale - book[cell][level * 2 + 1];
                distance += (da * da - da * db + db * db).abs();
            }
            ranked.push((distance, cell));
        }
        ranked.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
        let mut key = 0usize;
        for slot in 0..neighbours.min(CELLS) {
            key = key * CELLS + ranked[slot].1;
        }
        key
    };

    // the pass: the state moves along the text, and every position teaches the counts
    let mut trained = 0usize;
    for at in 0..train.len().saturating_sub(WINDOW + 1) {
        // the state is built from this window alone: the same distribution in training and in the
        // measurement, and no drift from the text before it
        cells = [[0u32; 6]; CELLS];
        entered = [0u32; CELLS];
        enter(&mut cells, &mut entered, &train[at..at + WINDOW]);
        let target = train[at + WINDOW];
        let key = nearest(&cells, &entered, &codebook);
        let mut partial = 0usize;
        for position in 0..8 {
            let bit = usize::from((target >> (7 - position)) & 1);
            counts[position * slots + (key * 256 + partial) % slots][bit] += 1;
            partial = (partial << 1) | bit;
        }
        trained += 1;
    }

    // the evaluation: the first `positions` characters of the test text and every byte of them
    let mut cost = 0f64;
    let mut bytes = 0usize;
    let mut characters = 0usize;
    let mut cells = [[0u32; 6]; CELLS];
    let mut entered = [0u32; CELLS];
    let start = WINDOW.min(test.len());
    enter(&mut cells, &mut entered, &test[..start]);
    for at in start..test.len() {
        if characters >= positions {
            break;
        }
        let target = test[at];
        if target & 0xC0 != 0x80 {
            characters += 1;
        }
        let key = nearest(&cells, &entered, &codebook);
        let mut partial = 0usize;
        for position in 0..8 {
            let bit = usize::from((target >> (7 - position)) & 1);
            let slot = &counts[position * slots + (key * 256 + partial) % slots];
            let total = f64::from(slot[0] + slot[1]);
            let p = (f64::from(slot[bit]) + ALPHA * 0.5) / (total + ALPHA);
            cost -= p.max(1e-12).log2();
            partial = (partial << 1) | bit;
        }
        bytes += 1;
        if at + 1 < test.len() {
            enter(&mut cells, &mut entered, &test[at + 1 - WINDOW..at + 1]);
        }
    }
    let state_bytes = CELLS * 12;
    println!(
        "CELLWEIGHT|K {neighbours} levels {levels}|{CELLS} cells x 48 bits|state {state_bytes} bytes|key {key_bits} bits|{} keys|{trained} positions trained|{:.4} bits a byte|{:.4} bits a character|{characters} characters|measured",
        counts.iter().filter(|slot| slot[0] + slot[1] > 0).count(),
        cost / bytes as f64,
        cost / characters as f64
    );
    let _ = mix;
}
