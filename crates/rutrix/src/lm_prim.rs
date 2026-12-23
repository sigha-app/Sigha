//! THE PRIMITIVE LAYER. Two axioms and four definitions, and no arithmetic operator is
//! implemented on `Int`, so a bare `+`, `*`, `>>`, `<<`, `-` or `/` on a model integer does not
//! compile. The compiler is what keeps every arithmetic step inside a function that carries a
//! law - not a scan of the source and not a list someone remembered to update.
//!
//! WHAT IS AN AXIOM AND WHAT IS A DEFINITION. Addition and multiplication are the two axioms;
//! they are what the algebra gives. The other four are definitions on them: `sub` on `add` and
//! the additive inverse, `shl` on `mul`, `div` is the truncating division the engine already
//! used, and `shr` on `div` with the sign correction that makes it the floor a shift is.
//!
//! WHY `shr` IS NOT LITERALLY `div(x, 2^k)`. It would be, except that `div` truncates toward
//! zero and a shift floors: for `x = -5`, `k = 1`, the shift gives `-3` and the division gives
//! `-2`. Writing `shr` as `div` alone would silently change every negative shift in the forward.
//! So `shr` is `div` plus the correction that puts the floor back: still a definition on `div`,
//! and the model's numbers stay where they were.
//!
//! WHAT IS STILL AWAITING ITS LAW. Three of the six have no entry this layer may name.
//! `shl` and `shr` do not: the gate has `shl_step` and the three-case floor law queued and has
//! not written them. `sub` does not either, and that one is the quiet case: `sub_add_cancels` is
//! `Sub(x + c, c) = x` about the library's `Sub`, which is truncated subtraction on the naturals
//! and stops at zero, while this `sub` is `add(a, neg(b))` on i64 and goes negative. `Sub(0, 2)`
//! is `0`; `add(0, neg(2))` is `-2`. Two different operations, so naming that entry here claimed
//! a coverage that does not exist. The law that would cover it is `add(a, neg(b)) = Sub(a, b)`
//! when `a >= b`, and it is not written. So all three slots are `PENDING` and
//! `the_primitives_awaiting_a_law_are_...` pins exactly which three are waiting. When the gate
//! writes them, that test fails and the strings get filled in - the gap is recorded, not papered
//! over with an invented name. The order the gate writes them in is `sub`, then `shl`, then
//! `shr`: the floor law in `shr` is stated with `shl` and `sub`, so it cannot come first.

use crate::lm_v11::Trace;

/// The slot of a primitive whose law the gate has not written yet. Never a law.
pub const PENDING: &str = "";

/// An integer that cannot be added, multiplied, shifted, subtracted or divided by an operator.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct Int(pub i64);

impl Int {
    #[inline]
    pub const fn of(v: i64) -> Int {
        Int(v)
    }
    #[inline]
    pub const fn get(self) -> i64 {
        self.0
    }
}

/// AXIOM. `a + b`.
#[inline]
pub fn add(a: Int, b: Int) -> Int {
    Int(a.0 + b.0)
}

/// AXIOM. `a * b`.
#[inline]
pub fn mul(a: Int, b: Int) -> Int {
    Int(a.0 * b.0)
}

/// DEFINITION. The additive inverse, which `sub` is built on.
#[inline]
pub fn neg(a: Int) -> Int {
    Int(-a.0)
}

/// DEFINITION. `sub(a, b) = a + (-b)`.
#[inline]
pub fn sub(a: Int, b: Int) -> Int {
    add(a, neg(b))
}

/// DEFINITION. `div(a, b)`: truncating toward zero, the way the engine's `/` already behaved.
///
/// DIVISION IS A RELATION IN THE LIBRARY, NOT A TOTAL FUNCTION. The kernel has no division node;
/// it has `DivMod(a, k, q, r, w)`, meaning `a = q*k + r` with `S(r) + w = k`. So the law of this
/// primitive is an implication and not an equation: for every `a b q r w`, `DivMod(a, b, q, r, w)`
/// gives `div(a, b) = q`. That is why nothing here defines `div(a, 0)`: the primitive is only
/// called with `b >= 1`, and the one division in the forward satisfies it by proof - `den` is a
/// sum of `p+1` weights each at least one, so `den >= 1`.
#[inline]
pub fn div(a: Int, b: Int) -> Int {
    debug_assert!(b.0 > 0, "div is called with a divisor the forward proves is at least one");
    Int(a.0 / b.0)
}

/// DEFINITION. `shl(a, k) = a * 2^k`.
#[inline]
pub fn shl(a: Int, k: u32) -> Int {
    mul(a, Int(1i64 << k))
}

/// DEFINITION. `shr(a, k) = div(a, 2^k)` corrected to the floor, which is what a shift is.
///
/// `k` is never negative - it is a `u32`, and the call sites pass the activation scale and the
/// row exponents, both non-negative by their types. Nothing here defines a shift by a negative.
#[inline]
pub fn shr(a: Int, k: u32) -> Int {
    let d = div(a, Int(1i64 << k));
    if a.0 < 0 && shl(d, k).0 != a.0 {
        sub(d, Int(1))
    } else {
        d
    }
}

/// THE LIST, GENERATED FROM ONE PLACE. This macro is the only place a primitive's name is
/// written, and it produces the dispatch, the name-to-law table and the enumeration together -
/// so a primitive cannot be added without a law slot, and a law cannot name a primitive that is
/// not dispatched.
macro_rules! primitives {
    ($($name:ident => $law:expr),* $(,)?) => {
        /// Every primitive in the layer, with the library entry it answers to. An empty
        /// string is a slot the gate has not filled yet.
        pub const PRIMS: &[(&str, &str)] = &[ $( (stringify!($name), $law) ),* ];

        /// The count, read off the same list and not written down again.
        pub const N: usize = 0 $( + { let _ = stringify!($name); 1 } )*;

        /// One primitive's turn, recorded inside the primitive and never at the call site.
        ///
        /// THE VARIANTS ARE THE PRIMITIVES' OWN NAMES. `Prim::add` is `add`, and `name()`
        /// reports it as `add` because that is the word the layer's law slots and the
        /// library's entries are keyed by; an `Add` here would be a second spelling of one
        /// name, and the two would drift. Rust's naming lint is answered here, once, with
        /// that reason rather than at every use.
        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Prim {
            $( $name ),*
        }

        impl Prim {
            pub fn name(self) -> &'static str {
                match self { $( Prim::$name => stringify!($name) ),* }
            }
            /// The entry that states this primitive's law, or `None` while the gate has not
            /// written it. `None` is a recorded gap and not a passing grade.
            pub fn law(self) -> Option<&'static str> {
                match self { $( Prim::$name => { let l: &'static str = $law; if l.is_empty() { None } else { Some(l) } } ),* }
            }
            pub const ALL: &'static [Prim] = &[ $( Prim::$name ),* ];
        }
    };
}

primitives! {
    add => "02_assoc_add",
    mul => "07_assoc_mul",
    div => "divmod_identity",
    sub => PENDING,
    shl => PENDING,
    shr => PENDING,
}

/// The primitives whose law slot is still empty.
pub fn awaiting_law() -> Vec<&'static str> {
    PRIMS.iter().filter(|(_, l)| l.is_empty()).map(|(n, _)| *n).collect()
}

/// The traced forms. The forward calls these, so the spend is recorded where the arithmetic is
/// and not where someone remembered to write it down.
#[inline]
pub fn add_t(a: Int, b: Int, t: &mut Trace) -> Int {
    t.spend_prim(Prim::add);
    add(a, b)
}
#[inline]
pub fn mul_t(a: Int, b: Int, t: &mut Trace) -> Int {
    t.spend_prim(Prim::mul);
    mul(a, b)
}
#[inline]
pub fn div_t(a: Int, b: Int, t: &mut Trace) -> Int {
    t.spend_prim(Prim::div);
    div(a, b)
}
#[inline]
pub fn shr_t(a: Int, k: u32, t: &mut Trace) -> Int {
    t.spend_prim(Prim::shr);
    shr(a, k)
}
#[inline]
pub fn shl_t(a: Int, k: u32, t: &mut Trace) -> Int {
    t.spend_prim(Prim::shl);
    shl(a, k)
}
#[inline]
pub fn sub_t(a: Int, b: Int, t: &mut Trace) -> Int {
    t.spend_prim(Prim::sub);
    sub(a, b)
}

#[cfg(test)]
mod prim_tests {
    use super::*;

    /// The shift floors and the division truncates: the one line that says they are not the same.
    #[test]
    fn shr_is_the_floor_and_div_is_the_truncation() {
        assert_eq!(shr(Int::of(-5), 1).get(), -3, "-5 >> 1 is the floor, -3");
        assert_eq!(div(Int::of(-5), Int::of(2)).get(), -2, "-5 / 2 truncates toward zero, -2");
        assert_eq!(shr(Int::of(-4), 1).get(), -2, "an exact negative shift needs no correction");
        assert_eq!(shr(Int::of(5), 1).get(), 2, "a positive shift is the division");
        assert_eq!(shr(Int::of(0), 12).get(), 0);
    }

    /// `shl` is a multiplication by a power of two, for every `k` the forward uses.
    #[test]
    fn shl_is_a_multiplication_by_a_power_of_two() {
        for k in 0..=30u32 {
            assert_eq!(shl(Int::of(3), k).get(), 3i64 * (1i64 << k), "3 << {k}");
            assert_eq!(shl(Int::of(-3), k).get(), -3i64 * (1i64 << k), "-3 << {k}");
        }
    }

    /// `sub` is the addition of the inverse, on both sides of zero.
    #[test]
    fn sub_is_an_addition_of_the_inverse() {
        for &(a, b) in &[(7i64, 4i64), (4, 7), (-3, 5), (5, -3), (0, 0)] {
            assert_eq!(sub(Int::of(a), Int::of(b)).get(), a - b, "{a} - {b}");
        }
    }

    /// Every law slot that is filled names an entry the library carries.
    #[test]
    fn every_law_the_layer_states_is_a_library_entry() {
        for (name, law) in PRIMS {
            if law.is_empty() {
                continue;
            }
            assert!(
                burhan::library::script(law).is_some(),
                "primitive `{name}` names `{law}`, and library.proofs has no entry of that name"
            );
        }
    }

    /// THE GAP, PINNED. Exactly three primitives are waiting on the gate, and they are these
    /// three. `sub` is here because `sub_add_cancels` is about the library's `Sub`, which stops
    /// at zero, and this layer's `sub` does not. When the gate writes the three laws this test
    /// fails and the slots get filled - which is the point: the gap cannot quietly become
    /// permanent.
    #[test]
    fn the_primitives_awaiting_a_law_are_the_three_the_gate_is_writing() {
        assert_eq!(
            awaiting_law(),
            vec!["sub", "shl", "shr"],
            "the primitives with no library entry are `sub`, `shl` and `shr`, whose laws the gate has queued"
        );
    }

    /// WHY `sub` IS IN THAT LIST, MEASURED. The library's `Sub` is truncated subtraction on the
    /// naturals and this layer's `sub` is not, so the two cannot share an entry: at `(0, 2)` one
    /// answers `0` and the other `-2`. Pinning the difference here keeps the row from being
    /// swapped back to `sub_add_cancels` by someone reading the name and not the statement.
    #[test]
    fn sub_is_not_the_librarys_truncated_subtraction() {
        assert_eq!(sub(Int::of(0), Int::of(2)).get(), -2, "0 - 2 is -2 on i64");
        assert_eq!(sub(Int::of(2), Int::of(0)).get(), 2);
        assert_eq!(sub(Int::of(7), Int::of(7)).get(), 0);
        // the library's `Sub` answers 0 where this answers -2, so the entry that states
        // `Sub(x + c, c) = x` is a statement about a different operation and cannot be this
        // primitive's law.
        assert!(
            burhan::library::script("sub_add_cancels").is_some(),
            "the entry exists; it is the statement that does not match"
        );
    }

    /// The list and the enum are the same list, in the same order, and neither is written twice.
    #[test]
    fn the_list_and_the_enum_are_the_same_list() {
        assert_eq!(PRIMS.len(), N);
        assert_eq!(Prim::ALL.len(), N);
        for (i, (name, law)) in PRIMS.iter().enumerate() {
            assert_eq!(Prim::ALL[i].name(), *name, "position {i}");
            assert_eq!(Prim::ALL[i].law().unwrap_or(PENDING), *law, "position {i}");
        }
    }
}
