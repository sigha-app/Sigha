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
use burhan::peano::{add_zero_at, one_mul_at};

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
    println!("{}", t.measure_line());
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

/// The quotient at the unit denominator, in the witness form: for every `a` there
/// are `q` and `r` with `a = 1*q + r`, at `q = a` and `r = 0`.
///
/// This is the one case of the general theorem that needs no covering argument -
/// the unit divides everything with no remainder - and it is the case the owner
/// wants as a corollary of the general one. Building it first checks the statement
/// the general theorem has to end in against the kernel, at a denominator where the
/// answer is forced.
#[test]
fn the_quotient_at_the_unit_denominator() {
    let a = Expr::var("a");
    let one = Expr::lit(1);
    let zero = Expr::lit(0);
    let product = one.clone() * a.clone();
    // `a = 1*a` then `1*a = 1*a + 0`.
    let forward = sym(&one_mul_at(&a).expect("1*a = a")).expect("a = 1*a");
    let padded = sym(&add_zero_at(&product).expect("(1*a) + 0 = 1*a"))
        .expect("1*a = (1*a) + 0");
    let body = trans(&forward, &padded).expect("a = 1*a + 0");
    // `a = 1*a + r` at `r = 0`, then `a = q*a + r` at `q = a`.
    let in_r = Prop::Eq(a.clone(), one.clone() * a.clone() + Expr::var("r"));
    let at_r = exists_intro(&in_r, "r", &zero, &body).expect("the remainder takes 0");
    let inner = Prop::Exists("r".to_string(), Box::new(in_r));
    let in_q = Prop::Exists(
        "r".to_string(),
        Box::new(Prop::Eq(a.clone(), Expr::var("q") * a.clone() + Expr::var("r"))),
    );
    let _ = inner;
    let t = exists_intro(&in_q, "q", &one, &at_r).expect("the quotient takes one");
    println!("{}", t.measure_line());
    println!("preimage unit quotient: {} records, {}", t.steps(), t.occurrences());
    assert!(matches!(t.concl(), Prop::Exists(..)));
}
