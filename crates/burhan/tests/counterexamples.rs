//! The two cells the matrix marks `refuted`, and the assertions that state asks for.
//!
//! A refuted cell is a finding and not a gap: the property is false, and the tree
//! carries the refusal. The refusal is a library entry like any other proof - it
//! concludes an arrow into `False` - and these tests are what says so, because the
//! matrix refuses a `refuted` cell that names no test.

use burhan::kernel::*;
use burhan::library;

/// The entry, run and read: it closes, it assumes nothing, and it concludes an
/// arrow into `False`.
fn refutation(name: &str) -> Thm {
    let text = library::script(name).unwrap_or_else(|| panic!("{name} is a library entry"));
    let t = run_script(&Env::nat(), &text).expect("the entry closes");
    assert!(t.hyps().is_empty(), "the refutation assumes nothing");
    assert!(
        matches!(t.concl(), Prop::Imp(_, f) if **f == Prop::False),
        "the refutation concludes an arrow into False, and this one concludes {:?}",
        t.concl()
    );
    t
}

#[test]
fn a_power_does_not_commute() {
    let t = refutation("refute_three_squared_is_eight");
    println!("{}", t.measure_line());
}

#[test]
fn the_order_does_not_run_both_ways() {
    let t = refutation("refute_one_le_zero");
    println!("{}", t.measure_line());
}
