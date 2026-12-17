//! Prints what burhan trusts and what it derives. Run: cargo run -p burhan --example axioms
fn main() -> Result<(), burhan::Error> {
    print!("{}", burhan::show::report()?);
    Ok(())
}
