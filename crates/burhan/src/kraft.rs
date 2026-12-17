//! Kraft on finite binary prefix trees. A leaf denotes a word and has no
//! descendants. An empty branch denotes no words; a split prefixes each
//! subtree with its own bit. There is no list-to-tree checker in this theorem.
//!
//! A leaf at depth `l` contributes `1 / 2^l`: leaf mass starts at one and
//! is halved at each split along its path. The denominator fold writes the
//! common denominator as a successor rather than assuming it is positive.
//! The slack fold makes the unused mass explicit; for example, a single root
//! leaf has zero slack. Infinite prefix sets are outside this representation.

use crate::recorder::nat_env;
use crate::{
    data::{Case, Ctor, Env, Fn, Signature, Ty},
    kernel::{Error, Term, Prop, Side, Thm},
    recorder::*,
};

const TREE: &str = "PrefixTree";
const EMPTY: &str = "prefix_empty";
const LEAF: &str = "prefix_leaf";
const SPLIT: &str = "prefix_split";
const NUM: &str = "kraft_numerator";
const INTERNAL: &str = "kraft_internal_nodes";
const SLACK: &str = "kraft_slack";
const ICAP: &str = "kraft_cap";

fn symb(name: &str, args: Vec<Term>) -> Term {
    Term::sym(name, args)
}
fn at(name: &str, t: &Term) -> Term {
    symb(name, vec![t.clone()])
}
fn num(t: &Term) -> Term {
    at(NUM, t)
}
fn slack(t: &Term) -> Term {
    at(SLACK, t)
}
fn den(t: &Term) -> Term {
    suc(pred(t))
}
fn pred(t: &Term) -> Term {
    at("kraft_denominator_predecessor", t)
}
fn suc(t: Term) -> Term {
    Term::Succ(Box::new(t))
}
fn mass(name: &str, l: &Term, r: &Term) -> Term {
    at(name, l) * den(r) + at(name, r) * den(l)
}

fn cases(empty: Term, leaf: Term, split: Term) -> Vec<Case> {
    vec![
        Case {
            depth: 0,
            ctor: EMPTY.into(),
            binders: vec![],
            body: empty,
        },
        Case {
            depth: 0,
            ctor: LEAF.into(),
            binders: vec![],
            body: leaf,
        },
        Case {
            depth: 0,
            ctor: SPLIT.into(),
            binders: vec!["left".into(), "right".into()],
            body: split,
        },
    ]
}

fn define(env: &mut Env, name: &str, cases: Vec<Case>) -> Result<(), Error> {
    env.define(Fn {
        name: name.into(),
        params: vec![],
        ind: TREE.into(),
        cases,
    })
    .map_err(|_| Error::Shape("Kraft: tree fold definition failed"))
}

/// The definitions associated with the theorem. Their meaning is part of the
/// result: the theorem must be interpreted under this environment.
pub fn kraft_environment() -> Result<Env, Error> {
    let mut env = Env::new();
    env.declare(Signature {
        name: TREE.into(),
        params: vec![],
        ctors: vec![
            Ctor {
                name: EMPTY.into(),
                args: vec![],
            },
            Ctor {
                name: LEAF.into(),
                args: vec![],
            },
            Ctor {
                name: SPLIT.into(),
                args: vec![Ty::SelfType, Ty::SelfType],
            },
        ],
    })
    .map_err(|_| Error::Shape("Kraft: tree declaration failed"))?;
    let (l, r) = (Term::var("left"), Term::var("right"));
    let (z, o) = (Term::lit(0), Term::lit(1));
    // Denominator = S(predecessor). For dL=S(p), dR=S(q), the
    // predecessor of 2*dL*dR is (q + p*dR) + dL*dR.
    let p = pred(&l);
    let q = pred(&r);
    let dr = suc(q.clone());
    let twice_pred = (q + p.clone() * dr.clone()) + suc(p) * dr;
    let pred_name = "kraft_denominator_predecessor";
    define(&mut env, pred_name, cases(z.clone(), z.clone(), twice_pred))?;
    // Recursive calls in numerator and slack go only to direct subtrees.
    define(
        &mut env,
        NUM,
        cases(z.clone(), o.clone(), mass(NUM, &l, &r)),
    )?;
    define(&mut env, SLACK, cases(o, z.clone(), mass(SLACK, &l, &r)))?;
    define(
        &mut env,
        INTERNAL,
        cases(z.clone(), z, suc(at(INTERNAL, &l) + at(INTERNAL, &r))),
    )?;
    depth_definitions(&mut env)?;
    define(
        &mut env,
        ICAP,
        cases(
            symb(DZ, vec![]),
            symb(DZ, vec![]),
            at(DS, &uadd(&at(ICAP, &l), &at(ICAP, &r))),
        ),
    )?;
    define(
        &mut env,
        MD,
        cases(
            symb(DZ, vec![]),
            symb(DZ, vec![]),
            at(
                DS,
                &uadd(&at(MD, &l), &symb(DSUB, vec![at(MD, &r), at(MD, &l)])),
            ),
        ),
    )?;
    define(
        &mut env,
        LEAF_DEPTHS,
        cases(
            symb(NIL, vec![]),
            symb(CONS, vec![symb(DZ, vec![]), symb(NIL, vec![])]),
            append_depths(
                &at(SHIFT, &at(LEAF_DEPTHS, &l)),
                &at(SHIFT, &at(LEAF_DEPTHS, &r)),
            ),
        ),
    )?;
    Ok(env)
}

// Independent depth-list model. Depths and the common exponent use unary
// constructors so cancellation of one level computes, even with a symbolic K.
const DEPTH: &str = "KraftDepth";
const DZ: &str = "depth_zero";
const DS: &str = "depth_next";
const DEPTHS: &str = "KraftDepthList";
const NIL: &str = "depth_nil";
const CONS: &str = "depth_cons";
const PARENT: &str = "depth_parent";
const MEASURE: &str = "depth_measure";
const UADD: &str = "depth_add";
const EXCESS: &str = "depth_excess";
const EXCESSES: &str = "depth_excess_sum";
const TWO_POW: &str = "depth_two_pow";
const POW2M1: &str = "depth_two_pow_pred";
const WITNESS: &str = "depth_weight_witness";
const COUNT: &str = "depth_count";
const WSLACK: &str = "depth_weight_slack";
const DSUB: &str = "depth_diff";
const MD: &str = "kraft_max_depth";
const WEIGHT: &str = "depth_weight";
const SHIFT: &str = "depth_shift";
const SUM: &str = "depth_sum";
const APPEND: &str = "depth_append";
const LEAF_DEPTHS: &str = "kraft_leaf_depths";

fn fold(
    env: &mut Env,
    name: &str,
    ind: &str,
    params: &[&str],
    arms: &[(&str, &[&str], Term)],
) -> Result<(), Error> {
    env.define(Fn {
        name: name.into(),
        ind: ind.into(),
        params: params.iter().map(|p| (*p).into()).collect(),
        cases: arms
            .iter()
            .map(|(ctor, binders, body)| Case {
            depth: 0,
                ctor: (*ctor).into(),
                binders: binders.iter().map(|b| (*b).into()).collect(),
                body: body.clone(),
            })
            .collect(),
    })
    .map_err(|e| {
        eprintln!("FOLD {name}: {e:?}");
        Error::Shape("Kraft: depth fold definition failed")
    })
}

fn depth_definitions(env: &mut Env) -> Result<(), Error> {
    for (name, ctors) in [
        (DEPTH, vec![(DZ, vec![]), (DS, vec![Ty::SelfType])]),
        (
            DEPTHS,
            vec![
                (NIL, vec![]),
                (CONS, vec![Ty::Named(DEPTH.into(), vec![]), Ty::SelfType]),
            ],
        ),
    ] {
        env.declare(Signature {
            name: name.into(),
            params: vec![],
            ctors: ctors
                .into_iter()
                .map(|(name, args)| Ctor {
                    name: name.into(),
                    args,
                })
                .collect(),
        })
        .map_err(|_| Error::Shape("Kraft: depth declaration failed"))?;
    }
    let (z, p, k, d, xs) = (
        symb(DZ, vec![]),
        Term::var("previous"),
        Term::var("cap"),
        Term::var("depth"),
        Term::var("rest"),
    );
    fold(
        env,
        PARENT,
        DEPTH,
        &[],
        &[(DZ, &[], z), (DS, &["previous"], p.clone())],
    )?;
    fold(
        env,
        MEASURE,
        DEPTH,
        &[],
        &[
            (DZ, &[], Term::lit(0)),
            (DS, &["previous"], suc(at(MEASURE, &p))),
        ],
    )?;
    let extra = Term::var("extra");
    fold(
        env,
        UADD,
        DEPTH,
        &["extra"],
        &[
            (DZ, &[], extra.clone()),
            (DS, &["previous"], at(DS, &uadd(&p, &extra))),
        ],
    )?;
    fold(
        env,
        EXCESS,
        DEPTH,
        &["depth"],
        &[
            (DZ, &[], at(MEASURE, &d)),
            (DS, &["previous"], excess(&p, &at(PARENT, &d))),
        ],
    )?;
    fold(
        env,
        TWO_POW,
        DEPTH,
        &[],
        &[
            (DZ, &[], Term::lit(1)),
            (DS, &["previous"], Term::lit(2) * at(TWO_POW, &p)),
        ],
    )?;
    fold(
        env,
        POW2M1,
        DEPTH,
        &[],
        &[
            (DZ, &[], Term::lit(0)),
            (DS, &["previous"], suc(at(POW2M1, &p) + at(POW2M1, &p))),
        ],
    )?;
    fold(
        env,
        WEIGHT,
        DEPTH,
        &["cap"],
        &[
            (DZ, &[], at(TWO_POW, &k)),
            (
                DS,
                &["previous"],
                symb(WEIGHT, vec![at(PARENT, &k), p.clone()]),
            ),
        ],
    )?;
    fold(
        env,
        SHIFT,
        DEPTHS,
        &[],
        &[
            (NIL, &[], symb(NIL, vec![])),
            (
                CONS,
                &["depth", "rest"],
                symb(CONS, vec![at(DS, &d), at(SHIFT, &xs)]),
            ),
        ],
    )?;
    let ys = Term::var("suffix");
    fold(
        env,
        APPEND,
        DEPTHS,
        &["suffix"],
        &[
            (NIL, &[], ys.clone()),
            (
                CONS,
                &["depth", "rest"],
                symb(CONS, vec![d.clone(), symb(APPEND, vec![ys, xs.clone()])]),
            ),
        ],
    )?;
    fold(
        env,
        EXCESSES,
        DEPTHS,
        &["cap"],
        &[
            (NIL, &[], Term::lit(0)),
            (
                CONS,
                &["depth", "rest"],
                excess(&k, &d) + excess_sum(&k, &xs),
            ),
        ],
    )?;
    fold(
        env,
        DSUB,
        DEPTH,
        &["cap"],
        &[
            (DZ, &[], Term::var("cap")),
            (
                DS,
                &["previous"],
                symb(DSUB, vec![at(PARENT, &k), p.clone()]),
            ),
        ],
    )?;
    fold(
        env,
        COUNT,
        DEPTHS,
        &[],
        &[
            (NIL, &[], Term::lit(0)),
            (CONS, &["depth", "rest"], suc(symb(COUNT, vec![xs.clone()]))),
        ],
    )?;
    fold(
        env,
        WITNESS,
        DEPTH,
        &["cap"],
        &[
            (DZ, &[], at(POW2M1, &k)),
            (
                DS,
                &["previous"],
                symb(WITNESS, vec![at(PARENT, &k), p.clone()]),
            ),
        ],
    )?;
    fold(
        env,
        WSLACK,
        DEPTHS,
        &["cap"],
        &[
            (NIL, &[], Term::lit(0)),
            (
                CONS,
                &["depth", "rest"],
                symb(WITNESS, vec![k.clone(), d.clone()])
                    + symb(WSLACK, vec![k.clone(), xs.clone()]),
            ),
        ],
    )?;
    fold(
        env,
        SUM,
        DEPTHS,
        &["cap"],
        &[
            (NIL, &[], Term::lit(0)),
            (
                CONS,
                &["depth", "rest"],
                symb(WEIGHT, vec![k.clone(), d]) + symb(SUM, vec![k, xs]),
            ),
        ],
    )
}

fn append_depths(xs: &Term, ys: &Term) -> Term {
    symb(APPEND, vec![ys.clone(), xs.clone()])
}

fn depth_sum(cap: &Term, xs: &Term) -> Term {
    symb(SUM, vec![cap.clone(), xs.clone()])
}

fn append_sum(k: &Term, xs: &Term, ys: &Term) -> Prop {
    Prop::Eq(
        depth_sum(k, &append_depths(xs, ys)),
        depth_sum(k, xs) + depth_sum(k, ys),
    )
}


fn shifted_sum(k: &Term, xs: &Term) -> Prop {
    Prop::Eq(
        symb(SUM, vec![at(DS, k), at(SHIFT, xs)]),
        symb(SUM, vec![k.clone(), xs.clone()]),
    )
}


fn uadd(k: &Term, j: &Term) -> Term {
    symb(UADD, vec![j.clone(), k.clone()])
}
fn excess(k: &Term, d: &Term) -> Term {
    symb(EXCESS, vec![d.clone(), k.clone()])
}
fn excess_sum(k: &Term, xs: &Term) -> Term {
    symb(EXCESSES, vec![k.clone(), xs.clone()])
}
fn upow(k: &Term) -> Term {
    at(TWO_POW, k)
}
fn eq(a: Term, b: Term) -> Prop {
    Prop::Eq(a, b)
}
fn implies(a: Prop, b: Prop) -> Prop {
    Prop::Imp(Box::new(a), Box::new(b))
}
fn eq_sides(t: &Thm) -> Result<(&Term, &Term), Error> {
    match t.concl() {
        Prop::Eq(a, b) => Ok((a, b)),
        _ => Err(Error::Shape("Kraft: expected equality")),
    }
}

// A zero excess remains zero when the cap is enlarged; the weight is then
// multiplied by 2^extra. No equality about an out-of-range depth is asserted.

fn weight(k: &Term, d: &Term) -> Term {
    symb(WEIGHT, vec![k.clone(), d.clone()])
}

fn depth_le(d: &Term, k: &Term, gap: &Term) -> Prop {
    crate::kernel::Env::le(at(MEASURE, d), at(MEASURE, k))
}

fn weight_scale_claim(d: &Term, k: &Term, gap: &Term) -> Prop {
    Prop::Imp(
        Box::new(depth_le(d, k, gap)),
        Box::new(Prop::Eq(weight(&at(DS, k), d), Term::lit(2) * weight(k, d))),
    )
}

fn all(name: &str, p: Prop) -> Prop {
    Prop::All(name.into(), Box::new(p))
}


fn excess_append_claim(k: &Term, xs: &Term, ys: &Term) -> Prop {
    Prop::Eq(
        excess_sum(k, &append_depths(xs, ys)),
        excess_sum(k, xs) + excess_sum(k, ys),
    )
}


fn excess_shift_claim(k: &Term, xs: &Term) -> Prop {
    Prop::Eq(excess_sum(&at(DS, k), &at(SHIFT, xs)), excess_sum(k, xs))
}


fn guard(k: &Term, xs: &Term) -> Prop {
    Prop::Eq(excess_sum(k, xs), Term::lit(0))
}
fn raised_guard(k: &Term, j: &Term, xs: &Term) -> Prop {
    guard(&uadd(k, j), xs)
}

fn raise_claim(k: &Term, j: &Term, xs: &Term) -> Prop {
    implies(guard(k, xs), raised_guard(k, j, xs))
}

fn show(t: &Thm) -> String {
    crate::peano::show(t.concl())
}

fn trace(label: &str, t: &Thm) {
    if std::env::var("KRAFT_TRACE").is_ok() {
        println!("{label}: {}", show(t));
    }
}


fn scale_claim(k: &Term, j: &Term, xs: &Term) -> Prop {
    implies(
        guard(k, xs),
        Prop::Eq(depth_sum(&uadd(k, j), xs), depth_sum(k, xs) * upow(j)),
    )
}


fn icap(t: &Term) -> Term {
    at(ICAP, t)
}

fn depths(t: &Term) -> Term {
    at(LEAF_DEPTHS, t)
}

fn den_pow_claim(t: &Term) -> Prop {
    Prop::Eq(den(t), at(TWO_POW, &icap(t)))
}






fn uadd_right_zero(k: &Term) -> Prop {
    Prop::Eq(uadd(k, &symb(DZ, vec![])), k.clone())
}


fn uadd_succ_right(k: &Term, p: &Term) -> Prop {
    Prop::Eq(uadd(k, &at(DS, p)), at(DS, &uadd(k, p)))
}


fn uadd_comm_claim(k: &Term, j: &Term) -> Prop {
    Prop::Eq(uadd(k, j), uadd(j, k))
}


fn bridge(t: &Term) -> Prop {
    Prop::And(
        Box::new(Prop::Eq(num(t), depth_sum(&icap(t), &depths(t)))),
        Box::new(guard(&icap(t), &depths(t))),
    )
}


fn uadd_measure_claim(k: &Term, j: &Term) -> Prop {
    Prop::Eq(at(MEASURE, &uadd(k, j)), at(MEASURE, k) + at(MEASURE, j))
}


fn cap_measure_claim(t: &Term) -> Prop {
    Prop::Eq(at(MEASURE, &icap(t)), at(INTERNAL, t))
}


fn pow2m1_claim(k: &Term) -> Prop {
    Prop::Eq(at(TWO_POW, k), suc(at(POW2M1, k)))
}


fn one_le_weight_claim(cap: &Term, d: &Term) -> Prop {
    crate::kernel::Env::le(Term::lit(1), weight(cap, d))
}


fn count(xs: &Term) -> Term {
    symb(COUNT, vec![xs.clone()])
}

fn weight_slack(cap: &Term, xs: &Term) -> Term {
    symb(WSLACK, vec![cap.clone(), xs.clone()])
}

fn count_le_sum_claim(cap: &Term, xs: &Term) -> Prop {
    crate::kernel::Env::le(count(xs), depth_sum(cap, xs))
}



fn two_pow_add_claim(k: &Term, j: &Term) -> Prop {
    Prop::Eq(at(TWO_POW, &uadd(k, j)), at(TWO_POW, k) * at(TWO_POW, j))
}


fn two_pow_is_a_pow_claim(k: &Term) -> Prop {
    Prop::Eq(Term::pow(Term::lit(2).clone(), at(MEASURE, k).clone()), at(TWO_POW, k).clone())
}


fn count_shift_claim(xs: &Term) -> Prop {
    Prop::Eq(count(&at(SHIFT, xs)), count(xs))
}


fn count_append_claim(xs: &Term, ys: &Term) -> Prop {
    Prop::Eq(count(&append_depths(xs, ys)), count(xs) + count(ys))
}


fn invariant(t: &Term) -> Prop {
    Prop::Eq(num(t) + slack(t), den(t))
}




fn denominator_pow(t: &Term) -> Prop {
    Prop::Eq(Term::pow(Term::lit(2).clone(), at(INTERNAL, t).clone()), den(t).clone())
}



// ---------------------------------------------------------------------------
// The sharp bound: at most `2^L` leaves when the deepest one is at depth `L`.
//
// `kraft_leaves_le_two_to_the_cap` counts the splits, and a tree with `I` splits
// has at most `2^I` leaves. The sharp bound counts the deepest leaf instead, and
// `kraft_max_depth` is the fold that finds it. Two facts carry it, and the
// induction step needs no multiplication lemma:
//
//   `kraft_two_pow_grows` writes the gap between a power and a larger one as a
//   fold on the depth the exponent adds to, so `2^d + grow(d, j) = 2^(d + j)`
//   follows the same recursion `depth_add` does.
//
//   `kraft_max_depth_adds` says the larger of two depths is the smaller plus the
//   difference, at the level of the measure. A fold cannot compare two
//   arguments, so the fact is an equation: it is what puts both children of a
//   split inside the parent's depth without deciding which of them is larger.

const GROW: &str = "depth_two_pow_grow";
const GAP: &str = "kraft_leaf_gap";

fn grow(d: &Term, j: &Term) -> Term {
    symb(GROW, vec![j.clone(), d.clone()])
}
fn gap(t: &Term) -> Term {
    at(GAP, t)
}
fn dsub(a: &Term, b: &Term) -> Term {
    symb(DSUB, vec![a.clone(), b.clone()])
}
fn deepest(t: &Term) -> Term {
    at(MD, t)
}
fn measured(t: &Term) -> Term {
    at(MEASURE, t)
}
fn pow_of(d: &Term) -> Term {
    at(TWO_POW, d)
}






/// The two folds the sharp bound adds. They are not part of
/// `kraft_environment`: that environment's fingerprint is a recorded
/// measurement, and a fold added to it would move a number nothing here needs to
/// move.
pub fn kraft_bound_environment() -> Result<Env, Error> {
    let mut env = kraft_environment()?;
    let j = Term::var("ggap");
    let previous = Term::var("previous");
    fold(
        &mut env,
        GROW,
        DEPTH,
        &["ggap"],
        &[
            (DZ, &[], at(POW2M1, &j)),
            (
                DS,
                &["previous"],
                grow(&previous, &j) + grow(&previous, &j),
            ),
        ],
    )?;
    let (l, r) = (Term::var("left"), Term::var("right"));
    // the left child has to grow by the difference up to the deeper side, and
    // the right child by its own difference: `depth_diff` saturates, so one of
    // the two is zero and the larger side grows by nothing.
    let to_left = dsub(&deepest(&r), &deepest(&l));
    let to_right = dsub(&deepest(&l), &deepest(&r));
    fold(
        &mut env,
        GAP,
        TREE,
        &[],
        &[
            (EMPTY, &[], Term::lit(1)),
            (LEAF, &[], Term::lit(0)),
            (
                SPLIT,
                &["left", "right"],
                (gap(&l) + grow(&deepest(&l), &to_left))
                    + (gap(&r) + grow(&deepest(&r), &to_right)),
            ),
        ],
    )?;
    Ok(env)
}


fn grow_claim(d: &Term, j: &Term) -> Prop {
    Prop::Eq(pow_of(d) + grow(d, j), pow_of(&uadd(d, j)))
}


fn max_adds_claim(a: &Term, b: &Term) -> Prop {
    Prop::Eq(
        measured(b) + measured(&dsub(a, b)),
        measured(&uadd(a, &dsub(b, a))),
    )
}



fn sharp_claim(t: &Term) -> Prop {
    Prop::Eq(count(&depths(t)) + gap(t), pow_of(&deepest(t)))
}
