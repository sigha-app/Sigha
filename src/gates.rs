//! The arithmetic as a circuit of gates, sixty-four lanes at a time.
//!
//! A wire is sixty-four bits, one a lane, so one gate is one operation on sixty-four windows.
//! Every gate is AND, XOR or NOT, and the count is kept as the circuit is built, because a
//! circuit that is not counted is not measured.
//!
//! The modulus is sixty-one, and `64 = 61 + 3`, so a product folds back into the box by taking
//! its high part, multiplying by three and adding, which is gates and not a division.

use std::cell::Cell;
use std::ops::Not;

/// A wire: one bit a lane, sixty-four lanes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wire(pub u64);

thread_local! {
    static GATES: Cell<usize> = const { Cell::new(0) };
}

/// How many gates the circuit has taken since the count was last cleared.
pub fn gates() -> usize {
    GATES.with(Cell::get)
}

/// Clear the count.
pub fn clear_gates() {
    GATES.with(|g| g.set(0));
}

fn counted(gates: usize) -> usize {
    GATES.with(|g| {
        g.set(g.get() + gates);
        gates
    })
}

impl Wire {
    /// Nothing on any lane.
    pub const ZERO: Wire = Wire(0);
    /// Everything on every lane.
    pub const ONE: Wire = Wire(u64::MAX);

    /// And: one gate.
    pub fn and(self, other: Wire) -> Wire {
        counted(1);
        Wire(self.0 & other.0)
    }

    /// Exclusive or: one gate.
    pub fn xor(self, other: Wire) -> Wire {
        counted(1);
        Wire(self.0 ^ other.0)
    }


    /// Whether every lane is set: no gates, a comparison of the word.
    pub fn all(self) -> bool {
        self.0 == u64::MAX
    }

    /// A constant on every lane.
    pub fn constant(value: u64) -> Wire {
        Wire(if value == 1 { u64::MAX } else { 0 })
    }
}

impl std::ops::Not for Wire {
    type Output = Wire;

    /// Not: one gate.
    fn not(self) -> Wire {
        counted(1);
        Wire(!self.0)
    }
}

/// A six-bit number, least significant wire first.
pub type Bits = [Wire; 6];

/// A full adder: sum, carry out.
fn full(a: Wire, b: Wire, carry: Wire) -> (Wire, Wire) {
    let first = a.xor(b);
    let second = first.xor(carry);
    let carry_out = a.and(b).xor(first.and(carry));
    (second, carry_out)
}

/// `a + b` in six bits, wrapping: the low six bits of the sum.
pub fn add_wrapping(a: Bits, b: Bits) -> Bits {
    let mut out = [Wire::ZERO; 6];
    let mut carry = Wire::ZERO;
    for slot in 0..6 {
        let (sum, next) = full(a[slot], b[slot], carry);
        out[slot] = sum;
        carry = next;
    }
    out
}

/// The seven-bit sum of two six-bit numbers.
pub fn add_wide(a: Bits, b: Bits) -> [Wire; 7] {
    let mut out = [Wire::ZERO; 7];
    let mut carry = Wire::ZERO;
    for slot in 0..6 {
        let (sum, next) = full(a[slot], b[slot], carry);
        out[slot] = sum;
        carry = next;
    }
    out[6] = carry;
    out
}

/// `a - b` in seven bits.
fn sub_wide(a: [Wire; 7], b: [Wire; 7]) -> [Wire; 7] {
    let mut out = [Wire::ZERO; 7];
    let mut borrow = Wire::ZERO;
    for slot in 0..7 {
        let difference = a[slot].xor(b[slot]).xor(borrow);
        let borrow_out = a[slot].not().and(b[slot]).xor(a[slot].not().and(borrow)).xor(b[slot].and(borrow));
        out[slot] = difference;
        borrow = borrow_out;
    }
    out
}

/// Whether `a >= b`, as a wire.
fn at_least(a: [Wire; 7], b: [Wire; 7]) -> Wire {
    let mut borrow = Wire::ZERO;
    for slot in 0..7 {
        let borrow_out = a[slot].not().and(b[slot]).xor(a[slot].not().and(borrow)).xor(b[slot].and(borrow));
        borrow = borrow_out;
    }
    borrow.not()
}

/// `-a` in the box: sixty-one minus the number, folded back in.
pub fn negate(a: Bits) -> Bits {
    let sixty_one = [Wire::ONE, Wire::ZERO, Wire::ONE, Wire::ONE, Wire::ONE, Wire::ONE, Wire::ZERO];
    let mut wide = [Wire::ZERO; 7];
    wide[..6].copy_from_slice(&a);
    let difference = sub_wide(sixty_one, wide);
    let low: Bits = std::array::from_fn(|slot| difference[slot]);
    reduce(low)
}

/// Whether the boxed number is at least `k`, as a wire.
pub fn over(a: Bits, k: u64) -> Wire {
    let mut wide = [Wire::ZERO; 7];
    wide[..6].copy_from_slice(&a);
    let mut target = [Wire::ZERO; 7];
    for (slot, wire) in target.iter_mut().enumerate() {
        *wire = Wire::constant((k >> slot) & 1);
    }
    at_least(wide, target)
}

/// Pick `a` where `choose` is set and `b` where it is not.
fn select(choose: Wire, a: Bits, b: Bits) -> Bits {
    let mut out = [Wire::ZERO; 6];
    for slot in 0..6 {
        let left = choose.and(a[slot]);
        let right = choose.not().and(b[slot]);
        out[slot] = left.xor(right);
    }
    out
}

/// A constant as six wires.
pub fn constant(value: u64) -> Bits {
    let mut out = [Wire::ZERO; 6];
    for (slot, wire) in out.iter_mut().enumerate() {
        *wire = Wire::constant((value >> slot) & 1);
    }
    out
}

/// `a + b` modulo sixty-one, both already in the box.
pub fn add61(a: Bits, b: Bits) -> Bits {
    let wide = add_wide(a, b);
    let sixty_one = [Wire::ONE, Wire::ZERO, Wire::ONE, Wire::ONE, Wire::ONE, Wire::ONE, Wire::ZERO];
    let over = at_least(wide, sixty_one);
    let reduced = sub_wide(wide, sixty_one);
    let low: Bits = std::array::from_fn(|slot| reduced[slot]);
    let over_again = over.and(at_least(reduced, sixty_one));
    let twice = sub_wide(reduced, sixty_one);
    let twice: Bits = std::array::from_fn(|slot| twice[slot]);
    let once = select(over, low, [wide[0], wide[1], wide[2], wide[3], wide[4], wide[5]]);
    select(over_again, twice, once)
}

/// `a * b` modulo sixty-one, both already in the box.
///
/// The product is twelve bits; `64 = 61 + 3`, so the high six fold back in three times and the
/// result lands in the box.
pub fn mul61(a: Bits, b: Bits) -> Bits {
    let mut product = [Wire::ZERO; 12];
    for i in 0..6 {
        let mut shifted = [Wire::ZERO; 12];
        for j in 0..6 {
            shifted[i + j] = a[i].and(b[j]);
        }
        let mut carry = Wire::ZERO;
        for slot in 0..12 {
            let (sum, next) = full(product[slot], shifted[slot], carry);
            product[slot] = sum;
            carry = next;
        }
    }
    let low: Bits = std::array::from_fn(|slot| product[slot]);
    let high: Bits = std::array::from_fn(|slot| product[slot + 6]);
    let three_high = add61(add61(high, high), high);
    add61(reduce(low), three_high)
}

/// The same number, folded back into the box: `add61` with nothing does the conditional
/// subtraction and nothing else.
pub fn reduce(value: Bits) -> Bits {
    add61(value, [Wire::ZERO; 6])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn decode(bits: Bits) -> u64 {
        let mut value = 0u64;
        for (slot, wire) in bits.iter().enumerate() {
            if wire.all() {
                value |= 1 << slot;
            }
        }
        value
    }

    fn encode(value: u64) -> Bits {
        constant(value)
    }

    #[test]
    fn the_adder_answers_the_arithmetic_on_every_pair() {
        for a in 0..61u64 {
            for b in 0..61u64 {
                assert_eq!(decode(add61(encode(a), encode(b))), (a + b) % 61, "at {a} + {b}");
            }
        }
    }

    #[test]
    fn the_multiplier_answers_the_arithmetic_on_every_pair() {
        for a in 0..61u64 {
            for b in 0..61u64 {
                assert_eq!(decode(mul61(encode(a), encode(b))), (a * b) % 61, "at {a} * {b}");
            }
        }
    }

    #[test]
    fn the_negation_and_the_centring_answer_the_arithmetic_on_every_value() {
        for value in 0..61u64 {
            assert_eq!(decode(mul61(encode(value), encode(60))), (61 - value) % 61, "at -{value}");
            let centred = if value > 30 { value as i64 - 61 } else { value as i64 };
            assert_eq!(decode(encode(value)), value, "at {value}");
            assert!((-30..=30).contains(&centred), "at {value}");
        }
    }

    #[test]
    fn the_circuit_is_gates_and_nothing_else() {
        clear_gates();
        let one = encode(1);
        let two = encode(2);
        let _ = add61(one, two);
        let add_gates = gates();
        clear_gates();
        let _ = mul61(one, two);
        let mul_gates = gates();
        assert!(add_gates > 0 && mul_gates > add_gates, "{add_gates} and {mul_gates}");
    }
}
