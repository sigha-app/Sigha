//! The rope's turn: a position is a point of `Z[w]`, and sixty degrees is `1 + w`.
//!
//! A position is `a + b*w` with `w*w = -1 - w`, the same ring `eisenstein` counts in.
//! Turning it by a sixtieth of a full circle is multiplying by `1 + w`, because that is
//! the unit whose argument is sixty degrees in the triangular lattice: `(1 + w)` has
//! norm one, and its powers walk the six units of the ring in order.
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
//! # The embedding
//!
//! The points a rope's positions are read through are a fixed table. It is a `static`
//! slice: a caller indexes it and borrows the entry, and nothing copies the table to
//! read one position out of it.

use crate::eisenstein::{mul, norm};

/// A position in the rope, as a point of `Z[w]`: `a + b*w`.
///
/// The contract's `Eis { a, b }` is this pair. When that type lands, these signatures
/// take it and `unit` becomes its `mul_by_unit`; the arithmetic below is the same
/// arithmetic either way.
pub type Point = (i64, i64);

/// How many distinct turns there are: `(1 + w)^6 = 1`.
pub const TURNS: u32 = 6;

/// The six units of `Z[w]`, in the order the turns reach them.
///
/// `(1 + w)^0 = 1`, `(1 + w)^1 = 1 + w`, `(1 + w)^2 = w`, `(1 + w)^3 = -1`,
/// `(1 + w)^4 = -1 - w`, `(1 + w)^5 = -w`. This is the embedding: the table a rope's
/// positions are read through, and the table `unit` answers from.
pub static EMBEDDING: [Point; 6] = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)];

/// The turn `p` sixtieths of a circle makes, as a point of the ring.
///
/// The match is the table written out, and it is written out so that no conversion from
/// `u32` to `usize` stands between a position and its turn. The six arms are all of
/// `0..6`, which `p % TURNS` cannot leave.
pub fn unit(p: u32) -> Point {
    match p % TURNS {
        0 => (1, 0),
        1 => (1, 1),
        2 => (0, 1),
        3 => (-1, 0),
        4 => (-1, -1),
        _ => (0, -1),
    }
}

/// `v` turned by `p` sixtieths of a circle: the point multiplied by `(1 + w)^p`.
///
/// The turn is `p % 6`, so `p` and `p + 6` are one turn; see the module note on why
/// that is the ring's own limit and not a shortcut.
pub fn rotate(v: Point, p: u32) -> Point {
    mul(v, unit(p))
}

/// The table a rope's positions are read through, borrowed and not copied.
pub fn embedding() -> &'static [Point] {
    &EMBEDDING
}

/// The embedding's entry at `at`, or `None` when the index is outside the table.
///
/// An index past the end is an answer about the rope and not a bug in the caller, so it
/// comes back as `None`; nothing here panics on one.
pub fn embed(table: &[Point], at: usize) -> Option<&Point> {
    table.get(at)
}

/// The norm of a position: how far it is from the origin, squared.
///
/// A turn is a multiplication by a unit, and a unit has norm one, so this is the same
/// number before and after any turn. The tests hold that as the property, not as a
/// coincidence of the six constants.
pub fn length_squared(v: Point) -> i64 {
    norm(v.0, v.1)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The points the properties are held at: the origin, the units, and points in every
    /// quadrant with a negative coordinate.
    const POINTS: [Point; 7] = [
        (0, 0),
        (1, 0),
        (1, 1),
        (2, -3),
        (-4, 5),
        (-7, -7),
        (13, 2),
    ];

    #[test]
    fn six_turns_give_the_point_back() {
        for v in POINTS {
            let mut turned = v;
            for _ in 0..TURNS {
                turned = rotate(turned, 1);
            }
            assert_eq!(turned, v, "{v:?} turned six times is itself");
        }
    }

    #[test]
    fn a_turn_keeps_the_length() {
        for v in POINTS {
            for p in 0..TURNS {
                assert_eq!(
                    length_squared(rotate(v, p)),
                    length_squared(v),
                    "{v:?} turned {p} sixtieths has the length it had"
                );
            }
        }
    }

    #[test]
    fn turns_add() {
        for v in POINTS {
            assert_eq!(rotate(rotate(v, 2), 3), rotate(v, 5), "{v:?}: 2 then 3 is 5");
            assert_eq!(rotate(rotate(v, 1), 5), rotate(v, 0), "{v:?}: 1 then 5 is none");
            assert_eq!(rotate(rotate(v, 4), 4), rotate(v, 2), "{v:?}: 4 then 4 is 2");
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
        let turned: Vec<Point> = (0..TURNS).map(|p| rotate((1, 0), p)).collect();
        assert_eq!(turned.as_slice(), embedding(), "the table and the turns agree");
        for (at, unit) in embedding().iter().enumerate() {
            assert_eq!(length_squared(*unit), 1, "entry {at} is a unit");
        }
    }

    #[test]
    fn an_index_past_the_end_is_none() {
        let table = embedding();
        assert_eq!(embed(table, 0), Some(&(1, 0)));
        assert_eq!(embed(table, 5), Some(&(0, -1)));
        assert_eq!(embed(table, 6), None);
        assert_eq!(embed(table, 99), None);
    }

    #[test]
    fn the_origin_stays_at_the_origin() {
        for p in 0..TURNS {
            assert_eq!(rotate((0, 0), p), (0, 0), "no turn moves the origin");
        }
    }
}
