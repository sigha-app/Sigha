//! The embedding: a token is a point of the ring, read through a table and never copied.
//!
//! [`embed`] is the call [`crate::forward`] makes, and it is the shape that file promised:
//! a token in, a point out.
//!
//! The table is the rope's own six units, borrowed through [`crate::rope::embedding`]: a
//! token reads one entry of it and multiplies it by the embedding scale, so a token is a
//! point of the ring at a distance and not a number with a meaning of its own. The scale
//! is the one the forward pass measures its head's average at, and it lives here because
//! the embedding is what it scales.
//!
//! Nothing here copies the table. [`row`] answers a borrow of the table's own slice, and
//! the only vector a caller gets back is a sum it asked for, which is a new point.

use crate::eis::Eis;

/// How far from the origin a token sits: the size an embedded point carries into a head
/// that weighs by size.
///
/// A table of units would average to a fraction of one, and a whole-number quotient of
/// that is zero; the scale is what makes an average a point the division can state.
pub const EMBED_SCALE: i64 = 12;

/// The six units of `Z[w]`, in the order the turns reach them.
///
/// `(1 + w)^0 = 1`, `(1 + w)^1 = 1 + w`, `(1 + w)^2 = w`, `(1 + w)^3 = -1`,
/// `(1 + w)^4 = -1 - w`, `(1 + w)^5 = -w`. This is the table a token is read through, and
/// it is the embedding's own: the turns are `Eis::pow_omega`'s, and the six answers it
/// gives are written once here instead of rebuilt at every read.
pub static EMBEDDING: [Eis; 6] = [
    Eis::new(1, 0),
    Eis::new(1, 1),
    Eis::new(0, 1),
    Eis::new(-1, 0),
    Eis::new(-1, -1),
    Eis::new(0, -1),
];

/// The table a token is read through, borrowed and not copied.
pub fn embedding() -> &'static [Eis] {
    &EMBEDDING
}

/// The point a token embeds to: its entry of the rope's table, at [`EMBED_SCALE`].
///
/// A token past the table reads the table modulo its length, which is the same table and
/// not a second one: the table is six units and a token id space is two hundred and
/// fifty-six, so cycling is the only reading that gives every token a point. This is the
/// call [`crate::forward`] makes, and the cycle is the behaviour it promised.
///
/// `None` when the table is empty, and when the product leaves `i64`.
pub fn embed(token: u8) -> Option<Eis> {
    let table = embedding();
    if table.is_empty() {
        return None;
    }
    let at = usize::from(token) % table.len();
    let unit = table.get(at)?;
    unit.checked_mul(Eis::new(EMBED_SCALE, 0))
}

/// The row of `table` that begins at `at`, `width` points wide.
///
/// `None` when the row would run past the end of the table, and when `width` is zero: a
/// row of no points is not a point stream, and slicing one out of a table would hand back
/// an empty slice that reads as an embedding of length zero.
pub fn row(table: &[Eis], width: usize, at: usize) -> Option<&[Eis]> {
    if width == 0 {
        return None;
    }
    let start = at.checked_mul(width)?;
    let end = start.checked_add(width)?;
    table.get(start..end)
}

/// The point a token at a position embeds to: its token row plus its position row.
///
/// `None` when either row is outside its own table, or when a coordinate of the sum does
/// not fit in `i64`.
pub fn embed_at(
    tokens: &[Eis],
    positions: &[Eis],
    width: usize,
    token: usize,
    at: usize,
) -> Option<Vec<Eis>> {
    let token_row = row(tokens, width, token)?;
    let position_row = row(positions, width, at)?;
    token_row
        .iter()
        .zip(position_row)
        .map(|(&t, &p)| t.checked_add(p))
        .collect()
}

/// A stream embedded at consecutive positions: token `run[i]` at position `start + i`.
///
/// `None` when any token or position of the run is outside its table, so a run either
/// embeds whole or not at all.
pub fn embed_run(
    tokens: &[Eis],
    positions: &[Eis],
    width: usize,
    run: &[usize],
    start: usize,
) -> Option<Vec<Vec<Eis>>> {
    run.iter()
        .enumerate()
        .map(|(offset, &token)| {
            let at = start.checked_add(offset)?;
            embed_at(tokens, positions, width, token, at)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A table of `rows` rows, `width` points each, where entry `(r, c)` is `r + c` on
    /// the real axis and `r - c` on `w`: every entry distinct, so a wrong index shows.
    fn table(rows: usize, width: usize) -> Vec<Eis> {
        let mut out = Vec::with_capacity(rows * width);
        for r in 0..rows {
            for c in 0..width {
                let (r, c) = (i64::try_from(r).unwrap_or(i64::MAX), i64::try_from(c).unwrap_or(i64::MAX));
                out.push(Eis::new(r + c, r - c));
            }
        }
        out
    }

    /// The value inside `x`, or a failure that says what was expected.
    fn some<T>(x: Option<T>, what: &str) -> T {
        match x {
            Some(v) => v,
            None => panic!("{what}"),
        }
    }

    #[test]
    fn a_token_embeds_to_its_unit_at_the_scale() {
        assert_eq!(some(embed(0), "token 0 is in the table"), Eis::new(EMBED_SCALE, 0), "the first unit is one, at the scale");
        assert_eq!(some(embed(2), "token 2 is in the table"), Eis::new(0, EMBED_SCALE), "the third unit is w, at the scale");
    }

    #[test]
    fn a_token_past_the_table_reads_it_around() {
        let width = u8::try_from(embedding().len()).unwrap_or(u8::MAX);
        assert!(embed(width.saturating_sub(1)).is_some(), "the last entry is inside");
        assert_eq!(embed(width), embed(0), "one past the last entry is the first again");
        assert_eq!(embed(u8::MAX), embed(u8::MAX % width), "the largest token cycles too");
    }

    #[test]
    fn every_token_is_a_unit_at_the_scale() {
        for token in u8::MIN..=u8::MAX {
            let point = some(embed(token), "every token embeds");
            assert_eq!(
                point.norm(),
                Some(EMBED_SCALE * EMBED_SCALE),
                "token {token} is a unit at the scale"
            );
        }
    }

    #[test]
    fn a_row_is_the_table_itself_and_not_a_copy() {
        let t = table(4, 3);
        let second = some(row(&t, 3, 1), "row 1 of a 4 by 3 table exists");
        assert_eq!(second, &t[3..6], "the row is the table's own three points");
        assert!(
            core::ptr::eq(second.as_ptr(), t[3..6].as_ptr()),
            "reading a row borrows the table, it does not copy it"
        );
    }

    #[test]
    fn a_row_past_the_end_is_none() {
        let t = table(4, 3);
        assert!(row(&t, 3, 0).is_some(), "the first row is inside");
        assert!(row(&t, 3, 3).is_some(), "the last row is inside");
        assert_eq!(row(&t, 3, 4), None, "row 4 of a four-row table is outside");
        assert_eq!(row(&t, 3, usize::MAX), None, "an index that large is outside");
        assert_eq!(row(&[], 3, 0), None, "an empty table has no rows");
        assert_eq!(row(&t, 0, 0), None, "a width of zero is not a row");
    }

    #[test]
    fn an_embedding_is_the_sum_of_the_two_rows() {
        let tokens = table(4, 3);
        let positions = table(8, 3);
        let point = some(embed_at(&tokens, &positions, 3, 2, 5), "both rows are inside");
        let expected: Vec<Eis> = tokens[6..9]
            .iter()
            .zip(&positions[15..18])
            .map(|(&t, &p)| some(t.checked_add(p), "the sum fits"))
            .collect();
        assert_eq!(point, expected);
        assert_eq!(point.len(), 3, "a stream of width 3");
    }

    #[test]
    fn a_token_or_a_position_past_the_end_is_none() {
        let tokens = table(4, 3);
        let positions = table(8, 3);
        assert_eq!(embed_at(&tokens, &positions, 3, 4, 0), None, "token 4 is past the token table");
        assert_eq!(embed_at(&tokens, &positions, 3, 0, 8), None, "position 8 is past the position table");
        assert_eq!(embed_at(&tokens, &positions, 5, 2, 0), None, "a width of 5 leaves row 2 of 12 points short");
    }

    #[test]
    fn a_sum_that_leaves_i64_is_none() {
        let tokens = [Eis::new(i64::MAX, 0)];
        let positions = [Eis::new(1, 0)];
        assert_eq!(embed_at(&tokens, &positions, 1, 0, 0), None, "the sum does not fit");
    }

    #[test]
    fn a_run_embeds_position_by_position() {
        let tokens = table(4, 3);
        let positions = table(8, 3);
        let run = some(embed_run(&tokens, &positions, 3, &[0, 1, 2], 1), "the run is inside");
        assert_eq!(run.len(), 3, "three tokens");
        for (offset, point) in run.iter().enumerate() {
            let single = some(
                embed_at(&tokens, &positions, 3, offset, 1 + offset),
                "the same token at the same position",
            );
            assert_eq!(point, &single, "the run and the single embedding agree");
        }
    }

    #[test]
    fn a_run_with_one_token_past_the_end_is_none() {
        let tokens = table(4, 3);
        let positions = table(8, 3);
        assert_eq!(embed_run(&tokens, &positions, 3, &[0, 4], 0), None, "token 4 is past the table");
        assert_eq!(embed_run(&tokens, &positions, 3, &[0, 1], 7), None, "the run leaves the position table");
        assert_eq!(embed_run(&tokens, &positions, 3, &[], 0), Some(Vec::new()), "an empty run embeds to nothing");
    }
#[test]
    fn the_units_are_the_embedding_in_order() {
        let turns: Vec<Eis> = (0..crate::eis::OMEGA_ORDER).map(|p| Eis::pow_omega(p).expect("a turn")).collect();
        assert_eq!(turns.as_slice(), embedding(), "the table and the turns agree");
        for (at, unit) in embedding().iter().enumerate() {
            assert_eq!(unit.norm(), Some(1), "entry {at} is a unit");
        }
    }

#[test]
    fn an_index_past_the_end_is_none() {
        assert_eq!(EMBEDDING.first(), Some(&Eis::new(1, 0)));
        assert_eq!(EMBEDDING.get(5), Some(&Eis::new(0, -1)));
        assert_eq!(EMBEDDING.get(6), None);
        assert_eq!(EMBEDDING.get(99), None);
    }


}
