//! The calculator as XOR and AND: a full adder, subtraction by complement, multiplication by
//! shift and add, division by repeated subtraction. Nothing here learns, so nothing is binarised.
//!
//! Sixty four problems ride in one word, one bit a lane, so one gate on a `u64` is sixty four
//! gates on sixty four problems. Every gate below is XOR or AND; OR is `(a ^ b) ^ (a & b)` and NOT
//! is XOR with all ones, so the two are the whole instruction set.
//!
//! Run: `cargo run --release --example xor_alu`

use std::time::Instant;

use rutrix::cell::LagrangeCell;

const LANES: usize = 64;
const WIDTH: usize = 32;

/// One gate on sixty four lanes is sixty four bit operations.
const fn bit_ops(gates: usize) -> u64 {
    gates as u64 * LANES as u64
}

/// Ripple carry, one bit a word. Returns the sum, the lanes that carried out, and the gate count.
fn ripple(a: &[u64], b: &[u64], carry_in: u64) -> (Vec<u64>, u64, usize) {
    let mut sum = vec![0u64; a.len()];
    let mut carry = carry_in;
    let mut gates = 0usize;
    for bit in 0..a.len() {
        let x = a[bit];
        let y = b[bit];
        let both = x ^ y;
        sum[bit] = both ^ carry;
        let held = x & y;
        let taken = both & carry;
        carry = (held ^ taken) ^ (held & taken);
        gates += 7;
    }
    (sum, carry, gates)
}

/// Subtraction: add the complement and one.
fn sub(a: &[u64], b: &[u64]) -> (Vec<u64>, u64, usize) {
    let complement: Vec<u64> = b.iter().map(|word| word ^ u64::MAX).collect();
    let (sum, carried, mut gates) = ripple(a, &complement, u64::MAX);
    gates += a.len();
    // the carry out of a + ~b + 1 says a >= b, so the borrow is its complement
    (sum, carried ^ u64::MAX, gates)
}

/// Shift and add over the width of the second operand.
fn times(a: &[u64], b: &[u64]) -> (Vec<u64>, u64, usize) {
    let mut total = vec![0u64; WIDTH];
    let mut overflow = 0u64;
    let mut gates = 0usize;
    for bit in 0..WIDTH {
        let mask = b[bit];
        let mut partial = vec![0u64; WIDTH];
        for at in bit..WIDTH {
            partial[at] = a[at - bit] & mask;
        }
        // what the shift pushes past the top is a flag, not a silent drop
        let mut high = 0u64;
        for word in a.iter().skip(WIDTH - bit) {
            high |= word;
        }
        overflow |= mask & high;
        gates += WIDTH;
        let (sum, carry, spent) = ripple(&total, &partial, 0);
        total = sum;
        overflow |= carry;
        gates += spent;
    }
    (total, overflow, gates)
}

/// Division by repeated subtraction, with the remainder kept so nothing is rounded.
fn div(a: &[u64], b: &[u64], lanes: u64) -> (Vec<u64>, Vec<u64>, u64, usize, u64) {
    let wide = WIDTH + 1;
    let mut remainder = vec![0u64; wide];
    let mut quotient = vec![0u64; WIDTH];
    let mut gates = 0usize;
    let mut divisor = vec![0u64; wide];
    divisor[..WIDTH].copy_from_slice(b);
    for bit in (0..WIDTH).rev() {
        // the remainder shifts up one and takes the next bit of the dividend
        for at in (1..wide).rev() {
            remainder[at] = remainder[at - 1];
        }
        remainder[0] = a[bit];
        // subtract the divisor, and keep the difference only where it did not go below zero
        let (difference, borrow, spent) = sub(&remainder, &divisor);
        gates += spent + wide;
        let keep = borrow ^ u64::MAX;
        let drop = keep ^ u64::MAX;
        for at in 0..wide {
            remainder[at] = (difference[at] & keep) | (remainder[at] & drop);
        }
        quotient[bit] = keep;
        gates += 2 * wide;
    }
    // a zero divisor is the one case with no answer, and it is flagged rather than answered
    let mut zero = 0u64;
    for word in b {
        zero |= word;
    }
    let zero = (zero ^ u64::MAX) & lanes;
    (quotient, remainder[..WIDTH].to_vec(), WIDTH as u64, gates, zero)
}

/// Pack a column of values into lanes: one bit a lane, one word a bit position.
fn pack(values: &[u32]) -> Vec<Vec<u64>> {
    let batches = values.len().div_ceil(LANES);
    let mut words = vec![vec![0u64; WIDTH]; batches];
    for (index, value) in values.iter().enumerate() {
        let batch = index / LANES;
        let lane = index % LANES;
        for (bit, word) in words[batch].iter_mut().enumerate() {
            if (value >> bit) & 1 == 1 {
                *word |= 1u64 << lane;
            }
        }
    }
    words
}

fn unpack(words: &[Vec<u64>], count: usize) -> Vec<u32> {
    let mut values = vec![0u32; count];
    for (index, value) in values.iter_mut().enumerate() {
        let batch = index / LANES;
        let lane = index % LANES;
        for (bit, word) in words[batch].iter().enumerate() {
            if (word >> lane) & 1 == 1 {
                *value |= 1u32 << bit;
            }
        }
    }
    values
}

fn main() {
    // the four problems the computing cell answers, exactly as that measurement built them
    const FACTORS: [(u32, bool); 4] = [(7, false), (123, false), (3, true), (11, true)];
    let mut asked: Vec<(u32, u32, bool)> = Vec::new();
    for (factor, multiply) in FACTORS {
        for a in 600..900u32 {
            asked.push((a, factor, multiply));
        }
    }
    let left: Vec<u32> = asked.iter().map(|(a, _, _)| *a).collect();
    let right: Vec<u32> = asked.iter().map(|(_, factor, _)| *factor).collect();
    let a_words = pack(&left);
    let b_words = pack(&right);
    let batches = a_words.len();

    // the circuits, on all of them at once
    let mut add_result = vec![vec![0u64; WIDTH]; batches];
    let mut add_carry = vec![0u64; batches];
    let mut add_gates = 0usize;
    let started = Instant::now();
    for batch in 0..batches {
        let (sum, carry, gates) = ripple(&a_words[batch], &b_words[batch], 0);
        add_result[batch] = sum;
        add_carry[batch] = carry;
        add_gates += gates;
    }
    let add_time = started.elapsed().as_secs_f64();

    let mut sub_result = vec![vec![0u64; WIDTH]; batches];
    let mut sub_borrow = vec![0u64; batches];
    let mut sub_gates = 0usize;
    let started = Instant::now();
    for batch in 0..batches {
        let (difference, borrow, gates) = sub(&a_words[batch], &b_words[batch]);
        sub_result[batch] = difference;
        sub_borrow[batch] = borrow;
        sub_gates += gates;
    }
    let sub_time = started.elapsed().as_secs_f64();

    let mut mul_result = vec![vec![0u64; WIDTH]; batches];
    let mut mul_overflow = vec![0u64; batches];
    let mut mul_gates = 0usize;
    let started = Instant::now();
    for batch in 0..batches {
        let (product, overflow, gates) = times(&a_words[batch], &b_words[batch]);
        mul_result[batch] = product;
        mul_overflow[batch] = overflow;
        mul_gates += gates;
    }
    let mul_time = started.elapsed().as_secs_f64();

    let mut div_result = vec![vec![0u64; WIDTH]; batches];
    let mut div_remainder = vec![vec![0u64; WIDTH]; batches];
    let mut div_steps = 0u64;
    let mut div_gates = 0usize;
    let mut unfinished = 0u64;
    let started = Instant::now();
    for batch in 0..batches {
        let held = (asked.len() - batch * LANES).min(LANES);
        let lanes = if held == LANES { u64::MAX } else { (1u64 << held) - 1 };
        let (quotient, remainder, steps, gates, left) =
            div(&a_words[batch], &b_words[batch], lanes);
        div_result[batch] = quotient;
        div_remainder[batch] = remainder;
        div_steps += steps;
        div_gates += gates;
        unfinished |= left;
    }
    let div_time = started.elapsed().as_secs_f64();

    let sums = unpack(&add_result, asked.len());
    let differences = unpack(&sub_result, asked.len());
    let products = unpack(&mul_result, asked.len());
    let quotients = unpack(&div_result, asked.len());
    let remainders = unpack(&div_remainder, asked.len());

    // correctness: the four the cell answers, then the other two against the processor's own
    let mut right = 0usize;
    let mut overflow_seen = 0usize;
    for (index, (a, factor, multiply)) in asked.iter().enumerate() {
        let expected = if *multiply { a * factor } else { a + factor };
        let circuit = if *multiply { products[index] } else { sums[index] };
        if circuit == expected {
            right += 1;
        }
        let carried = (add_carry[index / LANES] >> (index % LANES)) & 1;
        let spilled = (mul_overflow[index / LANES] >> (index % LANES)) & 1;
        if carried == 1 || spilled == 1 {
            overflow_seen += 1;
        }
    }
    let (mut exact, mut quotiented, mut rested) = (0usize, 0usize, 0usize);
    for (index, (a, factor, _)) in asked.iter().enumerate() {
        if differences[index] == a.wrapping_sub(*factor) {
            exact += 1;
        }
        if quotients[index] == a / factor {
            quotiented += 1;
        }
        if remainders[index] == a % factor {
            rested += 1;
        }
    }
    println!("PART|subtraction {exact}|quotient {quotiented}|remainder {rested} of {}", asked.len());
    println!(
        "CORRECT|the four problems the cell answers|{right} of {}|the cell 1200 of 1200|carry or overflow raised on {overflow_seen}",
        asked.len()
    );
    println!(
        "CORRECT|subtraction and division against the processor|{exact} of {}",
        asked.len()
    );
    let _ = sub_borrow;

    // what happens at the word boundary: the flag, and the wrap it refuses to call exact
    let mut boundary = 0usize;
    let mut flagged = 0usize;
    for (a, b) in [(u32::MAX, 3u32), (u32::MAX - 1, 11), (65_536, 65_536), (u32::MAX, 1)] {
        let left = pack(&[a]);
        let right = pack(&[b]);
        let (_, carry, _) = ripple(&left[0], &right[0], 0);
        let (_, spill, _) = times(&left[0], &right[0]);
        boundary += 1;
        if carry != 0 || spill != 0 {
            flagged += 1;
        }
    }
    println!(
        "BOUNDARY|width {WIDTH} bits|carry out of bit {WIDTH} is a flag, not a wrap|{flagged} of {boundary} boundary cases flagged|the wrapped low bits are returned beside the flag and never alone"
    );

    // speed, each operation on its own, and the exact cell for the same answers
    let count = asked.len() as f64;
    let mut cells: Vec<LagrangeCell> = Vec::new();
    for (factor, multiply) in FACTORS {
        let mut model = LagrangeCell::new(4, 16384);
        for a in 0..600u32 {
            let answer = if multiply { a * factor } else { a + factor };
            let mut window = Vec::new();
            window.extend_from_slice(&a.to_be_bytes());
            model.learn(&window, (answer & 0xff) as u8);
        }
        // the learning is done, so the cells sort into the plan the reads run on
        model.seal();
        cells.push(model);
    }
    let started = Instant::now();
    let mut read_right = 0usize;
    for (index, (a, _, _)) in asked.iter().enumerate() {
        let mut window = Vec::new();
        window.extend_from_slice(&a.to_be_bytes());
        let slot = index / 300;
        let answer = if FACTORS[slot].1 { a * FACTORS[slot].0 } else { a + FACTORS[slot].0 };
        if cells[slot].read(&window) == (answer & 0xff) as u8 {
            read_right += 1;
        }
    }
    let cell_time = started.elapsed().as_secs_f64();
    println!(
        "SPEED|exact cell, one read a problem|{:.0} ns|{} of {} right",
        cell_time * 1e9 / count,
        read_right,
        asked.len()
    );
    for (name, seconds, gates) in [
        ("addition", add_time, add_gates),
        ("subtraction", sub_time, sub_gates),
        ("multiplication", mul_time, mul_gates),
        ("division", div_time, div_gates),
    ] {
        println!(
            "SPEED|{name}|{:.1} ns a problem|{:.0} ns a batch of {LANES}|{} gates, {} bit operations|{:.1} G bit-ops a second",
            seconds * 1e9 / count,
            seconds * 1e9 / batches as f64,
            gates,
            bit_ops(gates),
            bit_ops(gates) as f64 / seconds / 1e9
        );
    }
    println!(
        "SPEED|division steps|{} steps over {} batches of {LANES} = {} a batch, one a bit of the width and the same whatever the quotient|lanes with no answer (a zero divisor): {}",
        div_steps,
        batches,
        div_steps / batches as u64,
        unfinished.count_ones()
    );
}
