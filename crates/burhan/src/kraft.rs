//! Kraft on finite binary prefix trees. A leaf denotes a word and has no
//! descendants. An empty branch denotes no words; a split prefixes each
//! subtree with its own bit. There is no list-to-tree checker in this theorem.
//!
//! A leaf at depth `l` contributes `1 / 2^l`: leaf mass starts at one and
//! is halved at each split along its path. The denominator fold writes the
//! common denominator as a successor rather than assuming it is positive.
//! The slack fold makes the unused mass explicit; for example, a single root
//! leaf has zero slack. Infinite prefix sets are outside this representation.

use crate::recorder::{pow_congr};

use crate::recorder::nat_env;
use crate::{
    data::{Case, Ctor, Env, Fn, Signature, Ty},
    kernel::{Error, Term, Prop, Side, Thm},
    prove,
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
    Term::sym(name.into(), args)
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
    Prop::Le(at(MEASURE, d), at(MEASURE, k), gap.clone())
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
    Prop::Le(
        Term::lit(1),
        weight(cap, d),
        symb(WITNESS, vec![cap.clone(), d.clone()]),
    )
}


fn count(xs: &Term) -> Term {
    symb(COUNT, vec![xs.clone()])
}

fn weight_slack(cap: &Term, xs: &Term) -> Term {
    symb(WSLACK, vec![cap.clone(), xs.clone()])
}

fn count_le_sum_claim(cap: &Term, xs: &Term) -> Prop {
    Prop::Le(count(xs), depth_sum(cap, xs), weight_slack(cap, xs))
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


#[cfg(test)]
mod tests {
    use super::*;

    /// The artifact's own fingerprint: the count can stay the same while the
    /// derivation behind it changes, and a number is not a witness for a proof.
    ///
    /// `std::hash` and not a digest crate: this is compared inside one process,
    /// where the hasher's answer only has to be equal for equal bytes.
    fn fingerprint(t: &Thm) -> String {
        use std::hash::{Hash, Hasher};
        let text = crate::recorder::emit(t).expect("the derivation emits");
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        text.hash(&mut hasher);
        format!("{} bytes hash {:016x}", text.len(), hasher.finish())
    }

    /// The same theorem built on eight threads a hundred times: one count and one
    /// artifact, or the derivation depends on who won a race.
    ///
    /// The four cached laws in `peano` are process-global, and a thread that lost
    /// the race for one of them used to keep its own copy - a second derivation
    /// with its own `Step` objects. The Windows runner, which runs the whole suite
    /// in one process, reported 1019 recorded steps on one run and 993 on the
    /// next for the same tree; Linux runs a test per process and never raced.
    ///
    /// The bytes are compared as well as the hash, against the first artifact the
    /// test sees: a hash that agreed on two different proofs would still be two
    /// proofs, and the count is what the rest of the suite asserts.
    #[test]
    fn the_sharp_bound_is_one_proof_on_eight_threads() {
        use std::collections::BTreeMap;
        use std::sync::{Arc, Mutex};
        let seen: Arc<Mutex<BTreeMap<(usize, String), usize>>> =
            Arc::new(Mutex::new(BTreeMap::new()));
        let first: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
        for _round in 0..100 {
            let mut handles = Vec::new();
            for _ in 0..8 {
                let seen = Arc::clone(&seen);
                let first = Arc::clone(&first);
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(8 * 1024 * 1024)
                        .spawn(move || {
                            let (_, t) = kraft_sharp_leaf_bound().expect("the sharp bound builds");
                            let text = crate::recorder::emit(&t).expect("the derivation emits");
                            let key = (t.steps(), fingerprint(&t));
                            {
                                let mut held = first.lock().expect("the reference");
                                match held.as_ref() {
                                    None => *held = Some(text),
                                    Some(reference) => assert_eq!(
                                        &text, reference,
                                        "two threads built the same theorem and got different bytes"
                                    ),
                                }
                            }
                            *seen.lock().expect("the tally").entry(key).or_insert(0) += 1;
                        })
                        .expect("the thread starts"),
                );
            }
            for h in handles {
                h.join().expect("the thread finishes");
            }
        }
        let seen = seen.lock().expect("the tally");
        for ((steps, artifact), runs) in seen.iter() {
            println!("SHARP steps={steps} runs={runs} artifact={artifact}");
        }
        assert_eq!(seen.len(), 1, "the sharp bound must be one proof on every run");
    }

    #[test]
    fn the_sharp_bound_on_leaves() {
        for (name, r) in [
            ("depth diff of zero", kraft_depth_diff_of_zero()),
            ("two pow grows", kraft_two_pow_grows()),
            ("max depth adds", kraft_max_depth_adds()),
            ("two pow respects the measure", kraft_two_pow_respects_the_measure()),
        ] {
            let t = match r {
                Ok((_, t)) => t,
                Err(e) => panic!("{name}: {e:?}"),
            };
            assert!(t.hyps().is_empty(), "{name} must have no hypotheses");
            println!("{name} kernel_steps={}", t.steps());
            println!("{name} {}", crate::peano::show(t.concl()));
        }
        let (_, t) = kraft_sharp_leaf_bound().unwrap();
        assert!(t.hyps().is_empty());
        println!("sharp bound kernel_steps={}", t.steps());
        println!("statement {}", crate::peano::show(t.concl()));
        // `steps()` on this theorem, held here so a change that moves it is a failure
        // and not a stale sentence: 993 distinct recorded steps, no hypothesis, and
        // the statement the sharp bound is.
        //
        // It read 3828 until kraft went through the recorder, and 3828 is still the
        // number of rule applications and the README's number: `cargo xtask catalogue
        // --dump-rows` sums that theorem's rules column to 3828 (trans 714, all_elim
        // 543, induction_on 16, ...). What changed is what `steps()` answers. With no
        // trace it fell back to the occurrences, which for this theorem are also 3828,
        // so the old assertion passed on a number it had not measured; with the trace
        // recorded it reports the distinct steps. Both numbers are real and they are
        // not the same question.
        assert_eq!(t.steps(), 993, "the sharp bound counts 993 distinct recorded steps");
        assert_eq!(
            crate::peano::show(t.concl()),
            "forall tree. depth_count(kraft_leaf_depths(tree)) <= depth_two_pow(kraft_max_depth(tree)) (witness kraft_leaf_gap(tree))"
        );
    }

    #[test]
    fn the_sharp_bound_at_a_small_tree() {
        // split(leaf, split(leaf, leaf)): three codewords, the deepest two long,
        // so the bound is 2^2 = 4 and the count is 3.
        let env = kraft_bound_environment().unwrap();
        let leaf = || symb(LEAF, vec![]);
        let deep = symb(SPLIT, vec![leaf(), leaf()]);
        let tree = symb(SPLIT, vec![leaf(), deep]);
        let z = symb(DZ, vec![]);
        assert_eq!(
            env.normalize(&count(&depths(&tree))).unwrap(),
            Term::lit(3)
        );
        assert_eq!(env.normalize(&deepest(&tree)).unwrap(), at(DS, &at(DS, &z)));
        let (_, t) = kraft_sharp_leaf_bound().unwrap();
        let at_tree = all_elim(nat_env(), &t, &tree).unwrap();
        assert!(at_tree.hyps().is_empty());
        println!("at a tree {}", crate::peano::show(at_tree.concl()));
    }

    #[test]
    fn weight_extension_respects_the_domain() {
        let env = kraft_environment().unwrap();
        let t = extended_weight(&env).unwrap();
        assert!(t.hyps().is_empty());
    }
    #[test]
    fn sum_scale_is_closed() {
        let (_, t) = kraft_sum_scale().expect("scale builds");
        assert!(t.hyps().is_empty());
    }
    #[test]
    fn the_trusted_congruences_follow_from_substitution() {
        for (name, t) in congruence_lemmas().expect("the lemmas build") {
            assert!(t.hyps().is_empty(), "{name} must have no hypotheses");
            println!("{name} = {}", crate::peano::show(t.concl()));
            println!("{name} kernel_steps={}", t.steps());
        }
        assert!(
            subst_eq_refuses_two_types().is_err(),
            "a substitution between two types must be refused"
        );
        assert!(
            subst_eq_refuses_capture().is_err(),
            "a substitution a binder would capture must be refused"
        );
    }
    #[test]
    fn the_cap_addition_commutes() {
        for (name, t) in [
            ("cap add zero", kraft_cap_add_zero().unwrap().1),
            ("cap succ right", kraft_cap_succ_right().unwrap().1),
            ("cap comm", kraft_cap_add_commutes().unwrap().1),
        ] {
            assert!(t.hyps().is_empty(), "{name} must have no hypotheses");
            println!("{name} kernel_steps={}", t.steps());
        }
    }
    #[test]
    fn the_bridge_between_the_fold_and_the_leaf_depths() {
        let (_, t) = kraft_tree_bridge().expect("bridge builds");
        assert!(t.hyps().is_empty());
        println!("bridge kernel_steps={}", t.steps());
    }
    #[test]
    fn two_to_the_cap_is_a_power_of_the_measure() {
        let (_, t) = kraft_two_pow_is_a_pow_of_the_measure().unwrap();
        assert!(t.hyps().is_empty());
        println!("two pow is a pow kernel_steps={}", t.steps());
        println!("statement {}", crate::peano::show(t.concl()));
    }
    #[test]
    fn depth_difference_saturates() {
        let env = kraft_environment().unwrap();
        let z = symb(DZ, vec![]);
        let one = at(DS, &z);
        let two = at(DS, &one);
        let diff = |a: &Term, b: &Term| symb(DSUB, vec![a.clone(), b.clone()]);
        for (a, b, want) in [
            (&two, &z, &two),
            (&two, &one, &one),
            (&one, &one, &z),
            (&one, &two, &z),
            (&z, &z, &z),
        ] {
            let got = env.normalize(&diff(a, b)).unwrap();
            assert_eq!(&got, want, "the difference did not saturate at zero");
        }
    }

    #[test]
    fn the_count_of_an_append() {
        let (_, t) = kraft_count_append().unwrap();
        assert!(t.hyps().is_empty());
        println!("count append kernel_steps={}", t.steps());
    }
    #[test]
    fn the_count_of_a_shift() {
        let (_, t) = kraft_count_shift().unwrap();
        assert!(t.hyps().is_empty());
        println!("count shift kernel_steps={}", t.steps());
    }
    #[test]
    fn the_max_depth_of_small_trees() {
        let env = kraft_environment().unwrap();
        let z = symb(DZ, vec![]);
        let leaf = symb(LEAF, vec![]);
        let empty = symb(EMPTY, vec![]);
        let split = |a: &Term, b: &Term| symb(SPLIT, vec![a.clone(), b.clone()]);
        let one = split(&leaf, &leaf);
        let two = split(&one, &leaf);
        let three = split(&leaf, &one);
        for (tree, want) in [
            (&empty, &z),
            (&leaf, &z),
            (&one, &at(DS, &z)),
            (&two, &at(DS, &at(DS, &z))),
            (&three, &at(DS, &at(DS, &z))),
        ] {
            let got = env.normalize(&at(MD, tree)).unwrap();
            assert_eq!(&got, want, "the max depth is not the deepest leaf");
        }
    }

    #[test]
    fn two_to_the_cap_adds() {
        let (_, t) = kraft_two_pow_adds().unwrap();
        assert!(t.hyps().is_empty());
        println!("two pow adds kernel_steps={}", t.steps());
        println!("statement {}", crate::peano::show(t.concl()));
    }
    #[test]
    fn leaves_are_at_most_two_to_the_cap() {
        let (_, t) = kraft_leaves_le_two_to_the_cap().unwrap();
        assert!(t.hyps().is_empty());
        println!("leaves le two to the cap kernel_steps={}", t.steps());
        println!("statement {}", crate::peano::show(t.concl()));
    }
    #[test]
    fn the_count_is_at_most_the_sum() {
        let (_, t) = kraft_count_le_sum().unwrap();
        assert!(t.hyps().is_empty());
        println!("count le sum kernel_steps={}", t.steps());
    }
    #[test]
    fn the_weight_is_at_least_one() {
        let (_, t) = kraft_weight_at_least_one().unwrap();
        assert!(t.hyps().is_empty());
        println!("weight at least one kernel_steps={}", t.steps());
    }
    #[test]
    fn two_to_the_cap_is_a_successor() {
        let (_, t) = kraft_two_pow_is_a_successor().unwrap();
        assert!(t.hyps().is_empty());
        println!("two pow successor kernel_steps={}", t.steps());
    }
    #[test]
    fn the_unary_cap_measures_to_the_natural_count() {
        for (name, t) in [
            ("cap measure adds", kraft_cap_measure_adds().unwrap().1),
            ("cap measure", kraft_cap_measure().unwrap().1),
        ] {
            assert!(t.hyps().is_empty(), "{name} must have no hypotheses");
            println!("{name} kernel_steps={}", t.steps());
        }
    }
    #[test]
    fn denominator_is_two_to_the_unary_cap() {
        let (_, t) = kraft_denominator_is_two_to_the_cap().expect("cap denominator builds");
        assert!(t.hyps().is_empty());
    }
    #[test]
    fn excess_raise_is_closed() {
        let (_, t) = kraft_excess_raise().expect("raise builds");
        assert!(t.hyps().is_empty());
    }
    #[test]
    fn the_depth_list_lemmas_are_closed() {
        let _ = kraft_excess_append();
        let _ = kraft_excess_shift();
        for (name, t) in [
            ("excess append", kraft_excess_append().unwrap().1),
            ("excess shift", kraft_excess_shift().unwrap().1),
        ] {
            assert!(t.hyps().is_empty(), "{name} must have no hypotheses");
        }
    }
    #[test]
    fn valid_depth_weight_doubles_when_the_cap_rises() {
        let (_, t) = kraft_weight_scale().unwrap();
        let (d, k, g) = (Term::var("depth"), Term::var("cap"), Term::var("gap"));
        assert_eq!(
            t.concl(),
            &all(
                "depth",
                all("cap", all("gap", weight_scale_claim(&d, &k, &g)))
            )
        );
        assert!(t.hyps().is_empty());
    }
    #[test]
    fn independent_depth_list_append_is_closed() {
        let (_, t) = kraft_depth_append().unwrap();
        let (k, xs, ys) = (Term::var("cap"), Term::var("rest"), Term::var("suffix"));
        let expected = ["cap", "suffix", "rest"]
            .into_iter()
            .rev()
            .fold(append_sum(&k, &xs, &ys), |p, n| {
                Prop::All(n.into(), Box::new(p))
            });
        assert_eq!(t.concl(), &expected);
        assert!(t.hyps().is_empty());
    }
    #[test]
    fn independent_depth_list_shift_is_closed() {
        let (_, t) = kraft_depth_shift().unwrap();
        let (k, xs) = (Term::var("cap"), Term::var("rest"));
        assert_eq!(
            t.concl(),
            &Prop::All(
                "cap".into(),
                Box::new(Prop::All("rest".into(), Box::new(shifted_sum(&k, &xs))))
            )
        );
        assert!(t.hyps().is_empty());
    }
    #[test]
    fn denominator_is_the_power_of_the_internal_node_count() {
        let (_, t) = kraft_denominator_power().unwrap();
        assert_eq!(
            t.concl(),
            &Prop::All("tree".into(), Box::new(denominator_pow(&Term::var("tree"))))
        );
        assert!(t.hyps().is_empty());
    }
    #[test]
    fn finite_tree_kraft_is_closed() {
        let (_, t) = kraft_finite_tree().expect("structural derivation builds");
        assert_eq!(
            t.concl(),
            &Prop::All(
                "tree".into(),
                Box::new({
                    let tree = Term::var("tree");
                    Prop::Le(num(&tree), den(&tree), slack(&tree))
                })
            )
        );
        assert!(t.hyps().is_empty());
    }
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the Kraft inequality";


