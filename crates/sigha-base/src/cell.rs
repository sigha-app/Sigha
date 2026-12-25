//! One cell, seen by every table that has cells.
//!
//! The row says what it is and where its edges are: `kind` for the router, `table` for which
//! table the kind belongs to, `rule` for the kernel's own rule, `first_edge` and `edge_count`
//! for the slice of the edge array it owns. Twelve bytes, and twelve because the fields were
//! chosen to fit a `u16`, a pair of `u8`s and a `u32` pair with no padding: a row that carried
//! four bytes of padding would be a quarter of the table spent on nothing. `repr(C)` is
//! written out, because without it the order of the fields is the compiler's to choose and the
//! twelve bytes are a hope.
//!
//! `table` is which of the tables a cell belongs to: 0 `burhan`, 1 `rutrix`, 2 `sigha-xorsat`.
//! Two tables that agree on the layout can pass a row to each other, and the number says whose
//! it is when one of them reads it back.
//!
//! The plan is the router's whole state: rows are grouped by `kind` and each group is one
//! `Segment`. It is built by counting sort, which is a pass over the kinds and a pass over the
//! rows, and not a comparison sort: the number of kinds is a small constant and the number of
//! rows is not, so the sort that does not compare is the one that does not care how many rows
//! there are.
//!
//! A table whose rows are all one kind - which is what the model's cells are - plans to ONE
//! segment, and the router then has nothing to choose between. That is asserted in a test
//! here, because it is the property the model's hot loop depends on: a second segment would be
//! a branch per cell that the model never takes.

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CellRow {
    /// What sort of cell this is: the router's key.
    pub kind: u16,
    /// Which table the cell belongs to: 0 `burhan`, 1 `rutrix`, 2 `sigha-xorsat`.
    pub table: u8,
    /// Which rule of the environment's table this cell applies.
    pub rule: u8,
    /// Where this row's edges start in the shared edge array.
    pub first_edge: u32,
    /// How many edges the row owns.
    pub edge_count: u32,
}

/// A run of rows of one kind, in the plan's order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    pub kind: u16,
    pub start: u32,
    pub end: u32,
}

impl Segment {
    /// How many rows the segment covers.
    pub fn len(&self) -> usize {
        (self.end - self.start) as usize
    }

    /// Whether the segment covers nothing.
    pub fn is_empty(&self) -> bool {
        self.end == self.start
    }
}

/// The plan: one segment per kind that appears, in ascending kind order.
///
/// Counting sort over `u16` kinds. Two passes: count each kind, then walk the rows once more
/// writing each into the slot its kind's counter has reached. The result's segments are
/// contiguous and ordered by kind, so a lookup is a binary search over a list whose length is
/// the number of kinds and not the number of rows.
pub fn plan(rows: &[CellRow]) -> Vec<Segment> {
    let mut planner = Planner::new();
    let mut segments = Vec::new();
    planner.plan(rows, &mut segments);
    segments
}

/// The plan's counters, kept between calls.
///
/// `plan` above is the table planned once. A caller that plans in a loop - which is what a
/// sweep per scanline is - keeps one of these instead: the sixty five thousand counters are
/// allocated once and only the kinds a call actually met are reset, so the cost of a call is
/// the rows in it and not the space of every kind there could be.
pub struct Planner {
    counts: Vec<u32>,
    touched: Vec<u16>,
}

impl Planner {
    pub fn new() -> Planner {
        Planner { counts: vec![0u32; 1 << 16], touched: Vec::new() }
    }

    /// Group `rows` by kind into `out`, which is cleared first, and return it.
    pub fn plan<'a>(&mut self, rows: &[CellRow], out: &'a mut Vec<Segment>) -> &'a [Segment] {
        out.clear();
        for row in rows {
            // The counters are one per kind, so every `u16` kind has a slot; the `if let` is
            // how the slot is reached without an index that may panic.
            let Some(slot) = self.counts.get_mut(row.kind as usize) else { continue };
            if *slot == 0 {
                self.touched.push(row.kind);
            }
            *slot += 1;
        }
        self.touched.sort_unstable();
        let mut at = 0u32;
        for &kind in &self.touched {
            let Some(count) = self.counts.get_mut(kind as usize) else { continue };
            out.push(Segment { kind, start: at, end: at + *count });
            at += *count;
            *count = 0;
        }
        self.touched.clear();
        out
    }
}

impl Default for Planner {
    fn default() -> Self {
        Planner::new()
    }
}

/// Where a kind's rows are, or `None` when no row has that kind.
///
/// A binary search over the plan: the segments are in ascending kind order, which is what the
/// counting sort leaves.
pub fn segment_of(plan: &[Segment], kind: u16) -> Option<&Segment> {
    plan.binary_search_by_key(&kind, |segment| segment.kind)
        .ok()
        .and_then(|at| plan.get(at))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The header is twelve bytes and the four fields are where they were written.
    #[test]
    fn the_row_is_twelve_bytes_with_no_padding() {
        assert_eq!(core::mem::size_of::<CellRow>(), 12);
        assert_eq!(core::mem::align_of::<CellRow>(), 4);
        assert_eq!(core::mem::offset_of!(CellRow, kind), 0);
        assert_eq!(core::mem::offset_of!(CellRow, table), 2);
        assert_eq!(core::mem::offset_of!(CellRow, rule), 3);
        assert_eq!(core::mem::offset_of!(CellRow, first_edge), 4);
        assert_eq!(core::mem::offset_of!(CellRow, edge_count), 8);
    }

    /// A table of one kind plans to one segment: the model's case, and the one that must cost
    /// the router nothing.
    #[test]
    fn one_kind_is_one_segment() {
        let rows: Vec<CellRow> = (0..1000)
            .map(|at| CellRow { kind: 7, table: 1, rule: 1, first_edge: at, edge_count: 1 })
            .collect();
        let plan = plan(&rows);
        assert_eq!(plan.len(), 1);
        assert_eq!(plan.first(), Some(&Segment { kind: 7, start: 0, end: 1000 }));
        assert_eq!(segment_of(&plan, 7).map(|s| s.len()), Some(1000));
        assert_eq!(segment_of(&plan, 8), None);
    }

    /// The counters a call leaves behind are cleared for the kinds it met and for no others, so
    /// the second plan over a different table is the plan of that table and not a mix.
    #[test]
    fn a_planner_used_twice_plans_the_second_table() {
        let first = [CellRow { kind: 5, table: 1, rule: 0, first_edge: 0, edge_count: 1 }; 3];
        let second = [CellRow { kind: 9, table: 1, rule: 0, first_edge: 0, edge_count: 1 }; 2];
        let mut planner = Planner::new();
        let mut out = Vec::new();
        assert_eq!(planner.plan(&first, &mut out), &[Segment { kind: 5, start: 0, end: 3 }]);
        assert_eq!(planner.plan(&second, &mut out), &[Segment { kind: 9, start: 0, end: 2 }]);
        assert_eq!(planner.plan(&first, &mut out), &[Segment { kind: 5, start: 0, end: 3 }]);
    }

    /// Many kinds plan to one segment each, in ascending kind order, and the segments cover
    /// every row exactly once.
    #[test]
    fn every_kind_gets_one_segment_and_the_segments_cover_the_rows() {
        let kinds = [9u16, 3, 9, 1, 3, 3];
        let rows: Vec<CellRow> = kinds
            .iter()
            .enumerate()
            .map(|(at, kind)| CellRow { kind: *kind, table: 1, rule: 0, first_edge: at as u32, edge_count: 0 })
            .collect();
        let plan = plan(&rows);
        assert_eq!(plan.len(), 3);
        assert_eq!(plan.iter().map(|s| s.kind).collect::<Vec<_>>(), vec![1, 3, 9]);
        assert_eq!(plan.iter().map(|s| s.len()).collect::<Vec<_>>(), vec![1, 3, 2]);
        let covered: u32 = plan.iter().map(|s| s.len() as u32).sum();
        assert_eq!(covered, rows.len() as u32);
        for segment in &plan {
            assert_eq!(segment_of(&plan, segment.kind), Some(segment));
        }
    }
}
