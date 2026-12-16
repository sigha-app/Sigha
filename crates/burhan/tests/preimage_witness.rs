//! The preimage's statement shape, checked on an instance.
//!
//! `docs/the-mirror.md` section 4 records that `preimage` was never code: the word
//! only ever appeared in comments, and `element_euclid` and `element_to_region` are
//! not in the tree. What the tree does have is the region half of the argument -
//! `region_sharp` and `region_mixed`, both registered, both proving
//! `3*n <= N*N` from the region's hypotheses, plus `distance_le_of_region` that
//! turns the region into that inequality.
//!
//! The half that is missing is the quotient: that for every point `alpha` and every
//! denominator `beta` with `N(beta) > 0` there is a `q` whose difference sits in
//! the region. The owner's rule is that this is written the way subtraction
//! already is - as an equation with a witness, `alpha = beta*q + r` with `r` in
//! the region - and never with a division symbol, a `mod`, or a signed term.
//!
//! This file checks that the witness form is one the kernel accepts, on the
//! smallest instance of the region's existential: `exists k. 3*1 + k = 2*2`. The
//! general existence is the covering argument and is not built yet; what is proved
//! here is that the shape the general theorem has to end in is the right shape and
//! that the kernel takes it with `exists_intro` at a numeral witness.

use burhan::kernel::{add_congr, eval_lit, exists_intro, refl, sym, trans, Expr, Op, Prop};

/// `exists k. 3*1 + k = 2*2`, at `k = 1`: the region's existential, instantiated.
#[test]
fn the_region_existential_takes_a_witness() {
    let three_one = Expr::lit(3) * Expr::lit(1);
    let body = Prop::Eq(
        three_one.clone() + Expr::var("k"),
        2u128.into_lit() * 2u128.into_lit(),
    );
    let witness = Expr::lit(1);
    // `3*1 + 1 = 3 + 1` by the numeral rule and congruence, then `3 + 1 = 4`,
    // then `2*2 = 4` read backwards.
    let congruence = add_congr(
        &eval_lit(Op::Mul, 3, 1).expect("3*1 = 3"),
        &refl(&Expr::lit(1)).expect("1 = 1"),
    )
    .expect("congruence");
    let left = trans(&congruence, &eval_lit(Op::Add, 3, 1).expect("3 + 1 = 4"))
        .expect("3*1 + 1 = 4");
    let right = eval_lit(Op::Mul, 2, 2).expect("2*2 = 4");
    let both = trans(&left, &sym(&right).expect("symmetry")).expect("3*1 + 1 = 2*2");
    let t = exists_intro(&body, "k", &witness, &both).expect("the existential takes the witness");
    println!("preimage region instance: {} records, {}", t.steps(), t.occurrences());
    assert!(matches!(t.concl(), Prop::Exists(..)), "the conclusion is an existential");
}

/// A tiny helper so the numeral `2` reads as a term rather than as a cast.
trait IntoLit {
    fn into_lit(self) -> Expr;
}

impl IntoLit for u128 {
    fn into_lit(self) -> Expr {
        Expr::lit(self)
    }
}
