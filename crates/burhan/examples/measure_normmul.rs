//! Every number the norm-multiplicativity work quotes.
//!
//!     cargo run -p burhan --example measure_normmul
//!
//! `steps` is the canonical counter (`Thm::steps`, one record each).
//! `occurrences` counts a lemma once per use and is printed only so the two
//! are never confused. Report `steps`.
fn main() {
    match burhan::measure::transform_leaf_counts() {
        Ok((l, r)) => println!("transform leaf counts: {l} / {r}"),
        Err(e) => println!("transform leaf counts: FAILED {e:?}"),
    }
    match burhan::measure::report() {
        Ok(rows) => {
            println!("{:>8}  {:>8}  {:<12}  {}", "steps", "occ", "carrier", "what");
            for (name, steps, occ, carrier) in rows {
                println!("{steps:>8}  {occ:>8}  {carrier:<12}  {name}");
            }
        }
        Err(e) => println!("report FAILED {e:?}"),
    }
}
