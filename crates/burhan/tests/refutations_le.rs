//! `<=` is not commutative: `0 <= 1` holds, and `1 <= 0` does not.
//!
//! This is the half of the refutations that is owed. `0 <= 1` is a theorem -
//! `exists k. 0 + k = 1` at `k = 1`, which `identity` decides - and `1 <= 0` is
//! false, but proving it false needs the case split on whether the witness is zero
//! or a successor, which no rule in this kernel decides. So the test below is the
//! one that used to be here, kept as the evidence the `le/commutative` cell names,
//! and it does not compile because `order::lit_le` and `Expr` left with the library
//! at `333e7b89`. It comes back with the case principle, and until then the cell's
//! refutation is owed rather than withdrawn.

use burhan::kernel::{self, Expr, Prop, Thm};
use burhan::order;
use burhan::pow;

/// `<=` is not commutative: `0 <= 1` holds, and `1 <= 0` is refused.
#[test]
fn le_is_not_commutative() {
    let holds = order::lit_le(0, 1).expect("zero is at most one");
    match holds.concl() {
        Prop::Le(a, c, _) => {
            assert_eq!(a, &Expr::lit(0), "the smaller side");
            assert_eq!(c, &Expr::lit(1), "the larger side");
        }
        other => panic!("not a `<=`: {other:?}"),
    }
    let refused = order::lit_le(1, 0);
    assert!(
        refused.is_err(),
        "one is not at most zero, and the kernel has to refuse it rather than widen"
    );
    println!("{}", holds.measure_line());
}
