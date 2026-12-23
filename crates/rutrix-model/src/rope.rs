//! The rope's turn: a position is a point of `Z[w]`, and sixty degrees is `1 + w`.
//!
//! A position is `a + b*w` with `w*w = -1 - w`, the ring `rutrix_base::eis` counts in.
//! Turning it by a sixtieth of a full circle is multiplying by `1 + w`, the unit whose
//! argument is sixty degrees in the triangular lattice: `1 + w` has norm one, and its
//! powers walk the six units of the ring in order.
//!
//! # There are six turns and not a continuum
//!
//! `(1 + w)^6 = 1`. That is a theorem of the ring and not a rounding choice: the powers
//! of `1 + w` are `1`, `1 + w`, `w`, `-1`, `-1 - w`, `-w`, and the seventh is `1` again.
//! The six units of `Z[w]` are exactly the sixth roots of unity, so **a turn built by
//! multiplication can see six positions and no more**: `p` and `p + 6` are the same
//! point, always, for every position.
//!
//! That is the whole of the rotation's reach, and it is written down here rather than
//! discovered later: two positions six apart - `0` and `6`, `1` and `7` - have the same
//! turn, so the rotation alone cannot tell them apart. A reader who needs to distinguish
//! them needs a component that is not a multiplication by a unit: the quotient `p / 6`,
//! or the translation that carried the point there. The tests below pin the limit as
//! well as the behaviour, so a later change that appears to break the six-fold symmetry
//! fails here instead of in a model.
//!
//! What a turn does keep is the length: a unit has norm one and the norm is
//! multiplicative, so `norm` is the same before and after every turn. The invariant a
//! reader gets for free is the pair `(norm, turn)`.
//!
//! # The embedding
//!
//! The points a rope's positions are read through are a fixed table. It is a `static`
//! slice: a caller indexes it and borrows the entry, and nothing copies the table to
//! read one position out of it.

use rutrix_base::eis::Eis;

/// How many distinct turns there are: `(1 + w)^6 = 1`.
pub const TURNS: u32 = 6;

/// The six units of `Z[w]`, in the order the turns reach them.
///
/// `(1 + w)^0 = 1`, `(1 + w)^1 = 1 + w`, `(1 + w)^2 = w`, `(1 + w)^3 = -1`,
/// `(1 + w)^4 = -1 - w`, `(1 + w)^5 = -w`. This is the embedding: the table a rope's
/// positions are read through, and the table `unit` answers from.
pub static EMBEDDING: [Eis; 6] = [
    Eis::new(1, 0),
    Eis::new(1, 1),
    Eis::new(0, 1),
    Eis::new(-1, 0),
    Eis::new(-1, -1),
    Eis::new(0, -1),
];

/// The turn `p` sixtieths of a circle makes, as an element of the ring.
///
/// The match is the table written out, and it is written out so that no conversion from
/// `u32` to `usize` stands between a position and its turn. The six arms are all of
/// `0..6`, which `p % TURNS` cannot leave.
pub fn unit(p: u32) -> Eis {
    match p % TURNS {
        0 => Eis::new(1, 0),
        1 => Eis::new(1, 1),
        2 => Eis::new(0, 1),
        3 => Eis::new(-1, 0),
        4 => Eis::new(-1, -1),
        _ => Eis::new(0, -1),
    }
}

/// `v` turned by `p` sixtieths of a circle: the point multiplied by `(1 + w)^p`.
///
/// The turn is `p % 6`, so `p` and `p + 6` are one turn; see the module note on why
/// that is the ring's own limit and not a shortcut.
///
/// `None` when the product leaves `i64`. A turn at most doubles a coordinate, and a
/// point that large has no room for it; the multiplication is checked in `i128` by
/// `Eis::checked_mul`, so an overflow is an answer and not a wrapped number.
pub fn rotate(v: Eis, p: u32) -> Option<Eis> {
    v.checked_mul(unit(p))
}

/// The table a rope's positions are read through, borrowed and not copied.
pub fn embedding() -> &'static [Eis] {
    &EMBEDDING
}

/// The embedding's entry at `at`, or `None` when the index is outside the table.
///
/// An index past the end is an answer about the rope and not a bug in the caller, so it
/// comes back as `None`; nothing here panics on one.
pub fn embed(table: &[Eis], at: usize) -> Option<&Eis> {
    table.get(at)
}

/// The norm of a position: how far it is from the origin, squared.
///
/// A turn is a multiplication by a unit, and a unit has norm one, so this is the same
/// number before and after any turn. The tests hold that as the property, not as a
/// coincidence of the six constants.
pub fn length_squared(v: Eis) -> Option<i64> {
    v.norm()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The points the properties are held at: the origin, the units, and points in every
    /// quadrant with a negative coordinate.
    const POINTS: [Eis; 7] = [
        Eis::new(0, 0),
        Eis::new(1, 0),
        Eis::new(1, 1),
        Eis::new(2, -3),
        Eis::new(-4, 5),
        Eis::new(-7, -7),
        Eis::new(13, 2),
    ];

    /// One turn, or a failure that names the point and the turn it could not take.
    fn turned(v: Eis, p: u32) -> Eis {
        match rotate(v, p) {
            Some(t) => t,
            None => panic!("{v:?} turned {p} sixtieths left i64"),
        }
    }

    #[test]
    fn six_turns_give_the_point_back() {
        for v in POINTS {
            let mut at = v;
            for _ in 0..TURNS {
                at = turned(at, 1);
            }
            assert_eq!(at, v, "{v:?} turned six times is itself");
        }
    }

    #[test]
    fn a_turn_keeps_the_length() {
        for v in POINTS {
            for p in 0..TURNS {
                assert_eq!(
                    length_squared(turned(v, p)),
                    length_squared(v),
                    "{v:?} turned {p} sixtieths has the length it had"
                );
            }
        }
    }

    #[test]
    fn turns_add() {
        for v in POINTS {
            assert_eq!(turned(turned(v, 2), 3), turned(v, 5), "{v:?}: 2 then 3 is 5");
            assert_eq!(turned(turned(v, 1), 5), turned(v, 0), "{v:?}: 1 then 5 is none");
            assert_eq!(turned(turned(v, 4), 4), turned(v, 2), "{v:?}: 4 then 4 is 2");
        }
    }

    /// The limit, pinned: a turn cannot tell a position from the one six past it.
    #[test]
    fn a_position_and_its_sixth_copy_turn_alike() {
        for v in POINTS {
            for p in 0..TURNS {
                assert_eq!(
                    rotate(v, p),
                    rotate(v, p + TURNS),
                    "{v:?}: {p} and {} are one turn",
                    p + TURNS
                );
            }
        }
    }

    #[test]
    fn the_units_are_the_embedding_in_order() {
        let turns: Vec<Eis> = (0..TURNS).map(|p| turned(Eis::ONE, p)).collect();
        assert_eq!(turns.as_slice(), embedding(), "the table and the turns agree");
        for (at, unit) in embedding().iter().enumerate() {
            assert_eq!(length_squared(*unit), Some(1), "entry {at} is a unit");
        }
    }

    #[test]
    fn an_index_past_the_end_is_none() {
        let table = embedding();
        assert_eq!(embed(table, 0), Some(&Eis::new(1, 0)));
        assert_eq!(embed(table, 5), Some(&Eis::new(0, -1)));
        assert_eq!(embed(table, 6), None);
        assert_eq!(embed(table, 99), None);
    }

    #[test]
    fn the_origin_stays_at_the_origin() {
        for p in 0..TURNS {
            assert_eq!(turned(Eis::ZERO, p), Eis::ZERO, "no turn moves the origin");
        }
    }
}
