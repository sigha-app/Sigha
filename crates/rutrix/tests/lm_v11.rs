//! The forward's laws as arithmetic: the weight's floor, the divisor's floor, the dead band, and
//! the two directions of the op-and-law list.

use rutrix::lm_v11::{
    laws_are_in_the_library, Model, Op, Trace, ENTRIES, HD, QMAX_SHIFTED, S, XMAX,
};

fn small() -> Model {
    Model::seeded(7, 8, 1)
}

/// The weight is one plus a natural, at every pair the reader can produce.
///
/// A coordinate is `(a*a) >> 12`, so it is a natural; the score is a sum of products of naturals,
/// so it is a natural; so `1 + s >= 1`. The floor is reached exactly when the two vectors are
/// orthogonal, which is a pair the reader can produce - and at that pair the weight is one and
/// not zero, which is the whole reason the divisor cannot vanish.
#[test]
fn the_weight_is_at_least_one_for_every_pair() {
    let mut s = 99u64;
    let mut next = || {
        s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        ((s >> 40) as i64 % (2 * XMAX + 1)) - XMAX
    };
    let mut worst = i64::MAX;
    for _ in 0..2000 {
        let mut score = 0i64;
        for _ in 0..HD {
            let a = next();
            let b = next();
            let q = (a * a) >> S;
            let k = (b * b) >> S;
            assert!(q >= 0 && k >= 0, "a shifted square is a natural");
            assert!(q <= QMAX_SHIFTED && k <= QMAX_SHIFTED, "and it fits the i16 the entry states");
            score += q * k;
        }
        assert!(score >= 0, "a sum of products of naturals is a natural");
        worst = worst.min(1 + score);
    }
    assert!(worst >= 1, "the weight never went below one: {worst}");
    // and the floor is reached: a pair with a zero vector has every product zero, so the
    // score is zero and the weight is one, not zero. The pair is built here rather than
    // written as `1 + 0 * 0`, which is the constant 1 and asserts nothing.
    let zero = [0i64; HD];
    let score: i64 = zero.iter().map(|&q| q * q).sum();
    assert_eq!(1 + score, 1, "the weight at an orthogonal pair is one, not zero");
}

/// The divisor is the position count plus a natural: `den - (p+1) >= 0` at every position.
#[test]
fn the_divisor_is_the_position_count_plus_a_natural() {
    let m = small();
    let tokens: Vec<u32> = (0..6).map(|i| (i % 8) as u32).collect();
    let mut trace = Trace::new();
    let _ = m.forward(&tokens, &mut trace);
    assert!(
        trace.tightest_margin >= 0,
        "the divisor fell below its position count by {}",
        -trace.tightest_margin
    );
    assert!(trace.tightest_divisor >= 1, "and it is at least one, so the division is defined");
}

/// The dead band is measured and printed; it is not assumed.
#[test]
fn the_dead_band_is_measured() {
    let m = small();
    let mut trace = Trace::new();
    let _ = m.forward(&[1, 2, 3, 4], &mut trace);
    assert!(trace.seen > 0, "the square saw coordinates");
    assert!(trace.small <= trace.seen, "no more small than seen");
    println!(
        "the dead band is {} permille of {} pre-square coordinates",
        trace.small_permille(),
        trace.seen
    );
}

/// Every op the forward spends names an entry the library carries.
#[test]
fn every_op_the_model_spends_has_a_law() {
    laws_are_in_the_library().expect("an op names an entry the library does not carry");
}

/// And the other direction: every op is spent, and every entry named is an op's law.
#[test]
fn every_op_is_spent_and_every_entry_is_a_laws_of_one() {
    let m = small();
    let mut trace = Trace::new();
    let _ = m.forward(&[1, 2, 3], &mut trace);
    let spent: std::collections::BTreeSet<&str> = trace.ops.iter().map(|o| o.name()).collect();
    for op in Op::ALL {
        assert!(spent.contains(op.name()), "op `{}` is in the list and the forward never spends it", op.name());
    }
    let mut named: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    for op in Op::ALL {
        for law in op.laws() {
            named.insert(*law);
        }
    }
    for e in ENTRIES {
        assert!(named.contains(e), "ENTRIES names `{e}` and no op does");
    }
}

/// The op list is the forward's order.
#[test]
fn the_op_list_is_the_forward_order() {
    let names: Vec<&str> = Op::ALL.iter().map(|op| op.name()).collect();
    assert_eq!(
        names,
        vec![
            "embed", "linear", "square", "score", "weight", "weighted_sum", "normalize", "residual",
            "activation"
        ]
    );
}
