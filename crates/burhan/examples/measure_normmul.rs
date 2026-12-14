//! Every number the norm-multiplicativity work quotes.
//!
//! Run with:
//!     cargo run -p burhan --example measure_normmul
//!
//! Each row is `name, steps, carrier`. A step count is a fact about a carrier
//! and a shape, so the carrier column is part of the number, not decoration.
fn main() {
    match burhan::measure::transform_leaf_counts() {
        Ok((l, r)) => println!("transform leaf counts: {l} / {r}"),
        Err(e) => println!("transform leaf counts: FAILED {e:?}"),
    }
    match burhan::measure::report() {
        Ok(rows) => {
            for (name, steps, carrier) in rows {
                println!("{steps:>8}  {carrier:<12}  {name}");
            }
        }
        Err(e) => println!("report FAILED {e:?}"),
    }
}
