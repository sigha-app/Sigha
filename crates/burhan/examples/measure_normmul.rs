//! Every number the norm-multiplicativity work quotes.
//!
//!     cargo run -p burhan --example measure_normmul
//!
//! `steps` is the only counter the new kernel keeps (`Thm::steps`, one record
//! each). The column this table used to print beside it was `occurrences`, a
//! lemma counted once per use; that trace is gone with the old kernel and the
//! column is retired rather than replaced.
fn main() {
    match burhan::measure::transform_leaf_counts() {
        Ok((l, r)) => println!("transform leaf counts: {l} / {r}"),
        Err(e) => println!("transform leaf counts: FAILED {e:?}"),
    }
    match burhan::measure::report() {
        Ok(rows) => {
            println!("{:>8}  {:<12}  {}", "steps", "carrier", "what");
            for (name, steps, carrier) in rows {
                println!("{steps:>8}  {carrier:<12}  {name}");
            }
        }
        Err(e) => println!("report FAILED {e:?}"),
    }
}
