//! The lookup table's key: three symbols in, one slot out, and all twenty four bits used.
//!
//! The old key packed the symbols with overlapping shifts and masked to nine bits, so the first
//! symbol's upper five bits never reached the table. These tests fix the two properties that
//! matter: a distinct triple can reach a distinct slot, and a symbol that differed only in its
//! high bits is not folded onto the same one.

use rutrix::model::{lookup_key, LOOKUP_SLOTS};

#[test]
fn the_key_stays_inside_the_table() {
    for back in 0..=255u8 {
        for middle in [0u8, 7, 64, 200, 255] {
            let key = lookup_key(back, middle, 3);
            assert!(key < LOOKUP_SLOTS, "{back} {middle} gave {key}");
        }
    }
}

#[test]
fn the_high_bits_of_the_first_symbol_reach_the_table() {
    // the same two triples shared a slot under the old key, both at 288
    let a = lookup_key(0x20, 0x20, 0x20);
    let b = lookup_key(0xA0, 0x20, 0x20);
    assert_ne!(a, b, "0x20 and 0xA0 in the first symbol are still one slot");
}

#[test]
fn a_triple_and_its_neighbour_are_not_one_slot() {
    assert_ne!(lookup_key(0x20, 0x20, 0x20), lookup_key(0x20, 0x20, 0x21));
    assert_ne!(lookup_key(0x20, 0x20, 0x20), lookup_key(0x20, 0x28, 0x20));
}

#[test]
fn the_key_is_a_function_of_its_three_symbols_only() {
    assert_eq!(lookup_key(9, 8, 7), lookup_key(9, 8, 7));
}
