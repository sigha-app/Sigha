//! The plan, called the way a hot loop calls it: seven thousand two hundred times.

use rutrix::cell_row::{plan, CellRow, Planner};

fn rows(n: usize, kinds: &[u16]) -> Vec<CellRow> {
    (0..n)
        .map(|at| CellRow { kind: kinds[at % kinds.len()], table: 1, rule: 1, first_edge: at as u32, edge_count: 1 })
        .collect()
}

fn main() {
    let one = rows(400, &[0]);
    let two = rows(400, &[0, 1]);
    for (name, table) in [("one kind, 400 rows", &one), ("two kinds, 400 rows", &two)] {
        let start = std::time::Instant::now();
        let mut segments = 0usize;
        for _ in 0..7_200 {
            segments += plan(table).len();
        }
        let ms = start.elapsed().as_secs_f64() * 1e3;
        println!("{name}: one plan per call in {ms:.2} ms | {segments} segments");
        let mut planner = Planner::new();
        let mut out = Vec::new();
        let start = std::time::Instant::now();
        let mut segments = 0usize;
        for _ in 0..7_200 {
            segments += planner.plan(table, &mut out).len();
        }
        let ms = start.elapsed().as_secs_f64() * 1e3;
        println!("{name}: one planner for the loop in {ms:.2} ms | {segments} segments");
    }
}
