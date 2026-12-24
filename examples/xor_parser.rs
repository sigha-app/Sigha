//! The parse as a circuit too: digit recognition, position, and the operator, all XOR and AND,
//! feeding the calculator. Fixed grammar, so nothing has to learn, and nothing can be inexact.
//!
//! The input is eight bytes: four digits of the left number, one operator character, three digits
//! of the right number. Every digit is checked, the two numbers are accumulated by repeated
//! multiply by ten, the operator is one comparison, and anything that does not fit raises a flag
//! instead of answering.
//!
//! Run: `cargo run --release --example xor_parser`

use std::time::Instant;

const WIDTH: usize = 32;
const LANES: usize = 64;

fn ripple(a: &[u64], b: &[u64], carry_in: u64) -> (Vec<u64>, u64, usize) {
    let mut sum = vec![0u64; a.len()];
    let mut carry = carry_in;
    let mut gates = 0usize;
    for bit in 0..a.len() {
        let both = a[bit] ^ b[bit];
        sum[bit] = both ^ carry;
        let held = a[bit] & b[bit];
        let taken = both & carry;
        carry = (held ^ taken) ^ (held & taken);
        gates += 7;
    }
    (sum, carry, gates)
}

fn sub(a: &[u64], b: &[u64]) -> (Vec<u64>, u64, usize) {
    let complement: Vec<u64> = b.iter().map(|word| word ^ u64::MAX).collect();
    let (sum, carried, mut gates) = ripple(a, &complement, u64::MAX);
    gates += a.len();
    (sum, carried ^ u64::MAX, gates)
}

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

/// A constant, in every lane.
fn constant(value: u32) -> Vec<u64> {
    (0..WIDTH).map(|bit| if (value >> bit) & 1 == 1 { u64::MAX } else { 0 }).collect()
}

/// A value shifted up, the low bits filled with zero.
fn shl(a: &[u64], by: usize) -> Vec<u64> {
    let mut out = vec![0u64; a.len()];
    out[by..a.len()].copy_from_slice(&a[..(a.len() - by)]);
    out
}

/// One of two, chosen a lane at a time by a mask of ones.
fn select(mask: u64, yes: &[u64], no: &[u64]) -> (Vec<u64>, usize) {
    let other = mask ^ u64::MAX;
    let out = (0..yes.len()).map(|at| (yes[at] & mask) | (no[at] & other)).collect();
    (out, 2 * yes.len())
}

/// The left number is four digits, the operator one character, the right number three digits.
const PROGRAM: usize = 8;

/// One program, or sixty four of them at once: the parse and the arithmetic, all gates.
/// Returns the answer lanes, the lanes that are not a program, and what it cost.
fn parse(field: &[Vec<u64>], live: u64) -> (Vec<u64>, u64, usize, usize, u64) {
    let mut gates = 0usize;
    // every byte but the operator is checked to be a digit, and its value is the character less
    // the character zero
    let mut digits: Vec<Vec<u64>> = Vec::new();
    let mut valid = live;
    for (position, byte) in field.iter().enumerate().take(PROGRAM) {
        if position == 4 {
            continue;
        }
        let (value, borrowed, spent) = sub(byte, &constant(u32::from(b'0')));
        gates += spent;
        // at or above the character zero exactly when the subtraction did not borrow
        let at_least_zero = borrowed ^ u64::MAX;
        let (_, over, spent) = sub(&constant(u32::from(b'9')), byte);
        gates += spent;
        let at_most_nine = over ^ u64::MAX;
        valid &= at_least_zero & at_most_nine;
        digits.push(value);
    }
    // multiply by ten is a shift of three and a shift of one, added
    let ten = |x: &[u64], gates: &mut usize| -> Vec<u64> {
        let (sum, _, spent) = ripple(&shl(x, 3), &shl(x, 1), 0);
        *gates += spent;
        sum
    };
    let mut left = digits[0].to_vec();
    for digit in digits.iter().take(4).skip(1) {
        left = ten(&left, &mut gates);
        let (sum, _, spent) = ripple(&left, digit, 0);
        gates += spent;
        left = sum;
    }
    let mut right = digits[4].to_vec();
    for digit in digits.iter().skip(5) {
        right = ten(&right, &mut gates);
        let (sum, _, spent) = ripple(&right, digit, 0);
        gates += spent;
        right = sum;
    }
    // the operator: one comparison each way, and anything else is not a program
    let matches = |wanted: u8| -> u64 {
        let mut same = u64::MAX;
        for (bit, value) in field[4].iter().enumerate().take(8) {
            let one = if (u32::from(wanted) >> bit) & 1 == 1 { u64::MAX } else { 0 };
            same &= (value ^ one) ^ u64::MAX;
        }
        same
    };
    let is_times = matches(b'*');
    let is_plus = matches(b'+');
    gates += 4 * 8;
    valid &= is_times | is_plus;
    // the calculator, both operations computed and the operator choosing between them
    let (product, spill, spent) = times(&left, &right);
    let mut alu = spent;
    let (sum, carry, spent) = ripple(&left, &right, 0);
    alu += spent;
    let (answer, spent) = select(is_times, &product, &sum);
    alu += spent;
    // a lane with no program in it is not a lane that overflowed
    (answer, valid ^ live, gates, alu, (spill | carry) & live)
}

fn main() {
    // the four problems the cell answers, written out as text and never as numbers
    const FACTORS: [(u32, bool); 4] = [(7, false), (123, false), (3, true), (11, true)];
    let mut programs: Vec<[u8; PROGRAM]> = Vec::new();
    let mut wanted: Vec<u32> = Vec::new();
    for (factor, multiply) in FACTORS {
        for a in 600..900u32 {
            let text = format!("{a:04}{}{factor:03}", if multiply { '*' } else { '+' });
            let mut bytes = [0u8; PROGRAM];
            bytes.copy_from_slice(&text.as_bytes()[..PROGRAM]);
            programs.push(bytes);
            wanted.push(if multiply { a * factor } else { a + factor });
        }
    }
    let count = programs.len();

    let batches = count.div_ceil(LANES);
    let mut lanes: Vec<Vec<Vec<u64>>> = vec![vec![vec![0u64; WIDTH]; PROGRAM]; batches];
    for (index, program) in programs.iter().enumerate() {
        let batch = index / LANES;
        let lane = index % LANES;
        for (position, byte) in program.iter().enumerate() {
            for (bit, word) in lanes[batch][position].iter_mut().enumerate().take(8) {
                if (byte >> bit) & 1 == 1 {
                    *word |= 1u64 << lane;
                }
            }
        }
    }

    let mut answers: Vec<Vec<u64>> = vec![vec![0u64; WIDTH]; batches];
    let (mut parse_gates, mut alu_gates, mut spilled) = (0usize, 0usize, 0u64);
    let started = Instant::now();
    let mut flagged = 0u64;
    for batch in 0..batches {
        let held = (count - batch * LANES).min(LANES);
        let live = if held == LANES { u64::MAX } else { (1u64 << held) - 1 };
        let (answer, flag, spent_parse, spent_alu, spill) = parse(&lanes[batch], live);
        answers[batch] = answer;
        parse_gates += spent_parse;
        alu_gates += spent_alu;
        spilled |= spill;
        flagged |= flag;
    }
    let elapsed = started.elapsed().as_secs_f64();

    let mut right = 0usize;
    for (index, expected) in wanted.iter().enumerate() {
        let batch = index / LANES;
        let lane = index % LANES;
        let mut value = 0u32;
        for (bit, word) in answers[batch].iter().enumerate() {
            if (word >> lane) & 1 == 1 {
                value |= 1u32 << bit;
            }
        }
        if value == *expected {
            right += 1;
        }
    }
    println!(
        "PARSE|{count} problems written as text|{right} of {count} exact|lanes flagged as not a program {}|overflow lanes {}",
        flagged.count_ones(),
        spilled.count_ones()
    );

    // input that is not a program: the flag, not an answer
    let mut broken = 0usize;
    let mut caught = 0usize;
    for text in ["0750*7x3", "0750?007", "0750*00a", "abc*0007", "0750 0007", "0750*7 3"] {
        let mut bytes = [0u8; PROGRAM];
        bytes.copy_from_slice(&text.as_bytes()[..PROGRAM]);
        let mut single: Vec<Vec<u64>> = vec![vec![0u64; WIDTH]; PROGRAM];
        for (position, byte) in bytes.iter().enumerate() {
            for (bit, word) in single[position].iter_mut().enumerate().take(8) {
                if (byte >> bit) & 1 == 1 {
                    *word = 1;
                }
            }
        }
        let (_, flag, _, _, _) = parse(&single, 1);
        broken += 1;
        if flag == 1 {
            caught += 1;
        }
    }
    println!("FLAG|not a program|{caught} of {broken} flagged instead of answered");

    let total = parse_gates + alu_gates;
    println!(
        "SPEED|parser and calculator|{:.1} ns a problem|{:.0} ns a batch of {LANES}|parser {parse_gates} gates, calculator {alu_gates}, total {total}|{} bit operations|{:.1} G bit-ops a second|{:.0}x the transformer parser's 430 us a problem",
        elapsed * 1e9 / count as f64,
        elapsed * 1e9 / batches as f64,
        total as u64 * LANES as u64,
        (total as f64 * LANES as f64) / elapsed / 1e9,
        430e3 / (elapsed * 1e9 / count as f64)
    );
}
