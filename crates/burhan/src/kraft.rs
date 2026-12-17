//! Kraft on finite binary prefix trees. A leaf denotes a word and has no
//! descendants. An empty branch denotes no words; a split prefixes each
//! subtree with its own bit. There is no list-to-tree checker in this theorem.
//!
//! A leaf at depth `l` contributes `1 / 2^l`: leaf mass starts at one and
//! is halved at each split along its path. The denominator fold writes the
//! common denominator as a successor rather than assuming it is positive.
//! The slack fold makes the unused mass explicit; for example, a single root
//! leaf has zero slack. Infinite prefix sets are outside this representation.

use crate::recorder::{pow_congr, pow_succ, succ_lit};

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

/// At any finite unary cap, the independent weight sum of concatenated
/// finite depth lists is the sum of their two weight sums.
pub fn kraft_depth_append() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let (k, d, xs, ys) = (
        Term::var("cap"),
        Term::var("depth"),
        Term::var("rest"),
        Term::var("suffix"),
    );
    let nil = symb(NIL, vec![]);
    let cons = symb(CONS, vec![d.clone(), xs.clone()]);
    let y_sum = depth_sum(&k, &ys);
    let Prop::Eq(a, b) = append_sum(&k, &nil, &ys) else {
        unreachable!()
    };
    let base = crate::peano::chain(&[
        convert(&env, &a, &y_sum)?,
        sym(nat_env(), &zero_add_ax(&y_sum)?)?,
        convert(&env, &(Term::lit(0) + y_sum.clone()), &b)?,
    ])?;
    let Prop::Eq(a, b) = append_sum(&k, &cons, &ys) else {
        unreachable!()
    };
    let Prop::Eq(u, _) = append_sum(&k, &xs, &ys) else {
        unreachable!()
    };
    let x_sum = depth_sum(&k, &xs);
    let weight = symb(WEIGHT, vec![k.clone(), d]);
    let step = crate::peano::chain(&[
        convert(&env, &a, &(weight.clone() + u))?,
        add_congr(nat_env(), &refl(nat_env(), &weight)?, &assume(nat_env(), append_sum(&k, &xs, &ys))?)?,
        sym(nat_env(), &crate::peano::add_assoc_at(&weight, &x_sum, &y_sum)?)?,
        convert(&env, &((weight + x_sum) + y_sum), &b)?,
    ])?;
    let theorem = induction_on(
        &env,
        DEPTHS,
        "rest",
        &append_sum(&k, &xs, &ys),
        &[(&[], &base), (&["depth", "rest"], &step)],
    )?;
    Ok((env, all_intro(nat_env(), "cap", &all_intro(nat_env(), "suffix", &theorem)?)?))
}

fn shifted_sum(k: &Term, xs: &Term) -> Prop {
    Prop::Eq(
        symb(SUM, vec![at(DS, k), at(SHIFT, xs)]),
        symb(SUM, vec![k.clone(), xs.clone()]),
    )
}

/// `forall cap, depths. sum(S(cap), map(S, depths)) = sum(cap, depths)`.
/// The weight is `2^max(cap-depth,0)`. On valid tree depths the exponent
/// never saturates; that is a separate obligation for the tree bridge.
pub fn kraft_depth_shift() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let (k, d, xs) = (Term::var("cap"), Term::var("depth"), Term::var("rest"));
    let Prop::Eq(a, b) = shifted_sum(&k, &symb(NIL, vec![])) else {
        unreachable!()
    };
    let base = convert(&env, &a, &b)?;
    let cons = symb(CONS, vec![d.clone(), xs.clone()]);
    let Prop::Eq(a, b) = shifted_sum(&k, &cons) else {
        unreachable!()
    };
    let Prop::Eq(l, r) = shifted_sum(&k, &xs) else {
        unreachable!()
    };
    let weight = symb(WEIGHT, vec![k.clone(), d]);
    let rewrite = add_congr(nat_env(), &refl(nat_env(), &weight)?, &assume(nat_env(), shifted_sum(&k, &xs))?)?;
    let step = trans(nat_env(), 
        &trans(nat_env(), &convert(&env, &a, &(weight.clone() + l))?, &rewrite)?,
        &convert(&env, &(weight + r), &b)?,
    )?;
    let t = induction_on(
        &env,
        DEPTHS,
        "rest",
        &shifted_sum(&k, &xs),
        &[(&[], &base), (&["depth", "rest"], &step)],
    )?;
    Ok((env, all_intro(nat_env(), "cap", &t)?))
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
fn adapt(env: &Env, a: &Term, b: &Term, t: &Thm) -> Result<Thm, Error> {
    let (l, r) = eq_sides(t)?;
    crate::peano::chain(&[convert(env, a, l)?, t.clone(), convert(env, r, b)?])
}
fn pow_sum(env: &Env) -> Result<Thm, Error> {
    let [k, j] = ["pk", "pj"].map(Term::var);
    let z = symb(DZ, vec![]);
    let lhs = |k: &Term| upow(&uadd(k, &j));
    let rhs = |k: &Term| upow(k) * upow(&j);
    let motive = eq(lhs(&k), rhs(&k));
    let base = adapt(
        env,
        &lhs(&z),
        &rhs(&z),
        &sym(nat_env(), &trans(nat_env(), 
            &crate::peano::mul_comm_at(&Term::lit(1), &upow(&j))?,
            &crate::divmod::mul_one(&upow(&j))?,
        )?)?,
    )?;
    let next = at(DS, &k);
    let two = Term::lit(2);
    let step = adapt(
        env,
        &lhs(&next),
        &rhs(&next),
        &trans(nat_env(), 
            &mul_congr(nat_env(), &refl(nat_env(), &two)?, &assume(nat_env(), motive.clone())?)?,
            &sym(nat_env(), &crate::peano::mul_assoc_at(&two, &upow(&k), &upow(&j))?)?,
        )?,
    )?;
    all_intro(nat_env(), 
        "pj",
        &induction_on(env, DEPTH, "pk", &motive, &[(&[], &base), (&["pk"], &step)])?,
    )
}

// A zero excess remains zero when the cap is enlarged; the weight is then
// multiplied by 2^extra. No equality about an out-of-range depth is asserted.
fn extended_weight(env: &Env) -> Result<Thm, Error> {
    let [k, j, d] = ["ek", "ej", "ed"].map(Term::var);
    let z = symb(DZ, vec![]);
    let zero = Term::lit(0);
    let ext = |k: &Term| uadd(k, &j);
    let guard = |k: &Term, d: &Term| eq(excess(k, d), zero.clone());
    let target = |k: &Term, d: &Term| {
        Prop::And(
            Box::new(guard(&ext(k), d)),
            Box::new(eq(weight(&ext(k), d), weight(k, d) * upow(&j))),
        )
    };
    let body = |k: &Term, d: &Term| implies(guard(k, d), target(k, d));
    let motive = |k: &Term| all("ed", body(k, &d));
    let at_zero_depth = |cap: &Term| -> Result<Thm, Error> {
        let h = assume(nat_env(), guard(cap, &z))?;
        let Prop::And(e, w) = target(cap, &z) else {
            unreachable!()
        };
        let Prop::Eq(a, b) = *e else { unreachable!() };
        // For a zero depth, excess at *any* cap is zero. Prove that by cap induction.
        let u = Term::var("e_any");
        let inv = eq(excess(&u, &z), zero.clone());
        let ex0 = convert(env, &excess(&z, &z), &zero)?;
        let exs = adapt(env, &excess(&at(DS, &u), &z), &zero, &assume(nat_env(), inv.clone())?)?;
        let ex = induction_on(
            env,
            DEPTH,
            "e_any",
            &inv,
            &[(&[], &ex0), (&["e_any"], &exs)],
        )?;
        let ex = adapt(env, &a, &b, &all_elim(nat_env(), &ex, &ext(cap))?)?;
        let Prop::Eq(a, b) = *w else { unreachable!() };
        let weight = adapt(env, &a, &b, &all_elim(nat_env(), &all_elim(nat_env(), &pow_sum(env)?, &j)?, cap)?)?;
        imp_intro(nat_env(), 
            h.concl(),
            &and_elim_left(nat_env(), &and_intro(nat_env(), &and_intro(nat_env(), &ex, &weight)?, &h)?)?,
        )
    };
    let base = {
        // Need transport through a unary depth variable. The nonzero case is
        // impossible, so split on the depth constructors instead.
        let sd = at(DS, &d);
        let hp = assume(nat_env(), guard(&z, &sd))?;
        let no = succ_ne_zero(&adapt(env, &suc(at(MEASURE, &d)), &zero, &hp)?)?;
        let carry = and_elim_left(nat_env(), &and_intro(nat_env(), 
            &false_elim(nat_env(), &no, &target(&z, &sd))?,
            &assume(nat_env(), body(&z, &d))?,
        )?)?;
        induction_on(
            env,
            DEPTH,
            "ed",
            &body(&z, &d),
            &[
                (&[], &at_zero_depth(&z)?),
                (&["ed"], &imp_intro(nat_env(), hp.concl(), &carry)?),
            ],
        )?
    };
    let next = {
        let sk = at(DS, &k);
        let sd = at(DS, &d);
        let h = assume(nat_env(), guard(&sk, &sd))?;
        let sm = adapt(env, &excess(&k, &d), &zero, &h)?;
        let ih = all_elim(nat_env(), &assume(nat_env(), motive(&k))?, &d)?;
        let old = imp_elim(nat_env(), &ih, &sm)?;
        let Prop::And(e, w) = target(&sk, &sd) else {
            unreachable!()
        };
        let (Prop::Eq(a, b), Prop::Eq(c, f)) = (*e, *w) else {
            unreachable!()
        };
        let result = and_intro(nat_env(), 
            &adapt(env, &a, &b, &and_elim_left(nat_env(), &old)?)?,
            &adapt(env, &c, &f, &and_elim_right(nat_env(), &old)?)?,
        )?;
        let carry = and_elim_left(nat_env(), &and_intro(nat_env(), &result, &assume(nat_env(), body(&sk, &d))?)?)?;
        let proof = induction_on(
            env,
            DEPTH,
            "ed",
            &body(&sk, &d),
            &[
                (&[], &at_zero_depth(&sk)?),
                (&["ed"], &imp_intro(nat_env(), h.concl(), &carry)?),
            ],
        )?;
        proof
    };
    all_intro(nat_env(), 
        "ej",
        &induction_on(
            env,
            DEPTH,
            "ek",
            &motive(&k),
            &[(&[], &base), (&["ek"], &next)],
        )?,
    )
}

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

/// For finite unary depths, raising the cap doubles the weight provided the
/// depth was already within the cap. Outside that domain no scaling is claimed.
pub fn kraft_weight_scale() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [d, k, g, c] = ["depth", "cap", "gap", "previous_cap"].map(Term::var);
    let z = symb(DZ, vec![]);
    let two = Term::lit(2);
    let motive = |d: &Term| all("cap", all("gap", weight_scale_claim(d, &k, &g)));
    let base = {
        let h = depth_le(&z, &k, &g);
        let body = convert(
            &env,
            &weight(&at(DS, &k), &z),
            &(two.clone() * weight(&k, &z)),
        )?;
        let carry = and_elim_right(nat_env(), &and_intro(nat_env(), &assume(nat_env(), h.clone())?, &body)?)?;
        all_intro(nat_env(), "cap", &all_intro(nat_env(), "gap", &imp_intro(nat_env(), &h, &carry)?)?)?
    };
    let sd = at(DS, &d);
    let gap_goal = |cap: &Term| all("gap", weight_scale_claim(&sd, cap, &g));
    let lower = |cap: &Term| -> Result<Thm, Error> {
        let h = le_elim(nat_env(), &assume(nat_env(), depth_le(&sd, cap, &g))?)?;
        trans(nat_env(), 
            &add_congr(nat_env(), 
                &sym(nat_env(), &convert(&env, &at(MEASURE, &sd), &suc(at(MEASURE, &d)))?)?,
                &refl(nat_env(), &g)?,
            )?,
            &h,
        )
    };
    let empty_cap = {
        let hypothesis = depth_le(&sd, &z, &g);
        let absurd = succ_ne_zero(&crate::peano::chain(&[
            sym(nat_env(), &succ_add_ax(&at(MEASURE, &d), &g)?)?,
            lower(&z)?,
            convert(&env, &at(MEASURE, &z), &Term::lit(0))?,
        ])?)?;
        let Prop::Imp(_, goal) = weight_scale_claim(&sd, &z, &g) else {
            unreachable!()
        };
        all_intro(nat_env(), 
            "gap",
            &imp_intro(nat_env(), &hypothesis, &false_elim(nat_env(), &absurd, &goal)?)?,
        )?
    };
    let sc = at(DS, &c);
    let next_cap = {
        let hypothesis = depth_le(&sd, &sc, &g);
        let smaller = succ_inj(&crate::peano::chain(&[
            sym(nat_env(), &succ_add_ax(&at(MEASURE, &d), &g)?)?,
            lower(&sc)?,
            convert(&env, &at(MEASURE, &sc), &suc(at(MEASURE, &c)))?,
        ])?)?;
        let use_ih = all_elim(nat_env(), &all_elim(nat_env(), &assume(nat_env(), motive(&d))?, &c)?, &g)?;
        let body = imp_elim(nat_env(), 
            &use_ih,
            &le_intro(nat_env(), &at(MEASURE, &d), &at(MEASURE, &c), &g, &smaller)?,
        )?;
        let expected_left = weight(&at(DS, &sc), &sd);
        let expected_right = two * weight(&sc, &sd);
        let Prop::Eq(left, right) = body.concl() else {
            unreachable!()
        };
        let result = crate::peano::chain(&[
            convert(&env, &expected_left, left)?,
            body.clone(),
            convert(&env, right, &expected_right)?,
        ])?;
        let carry = and_elim_right(nat_env(), &and_intro(nat_env(), &assume(nat_env(), gap_goal(&c))?, &result)?)?;
        all_intro(nat_env(), "gap", &imp_intro(nat_env(), &hypothesis, &carry)?)?
    };
    let step = induction_on(
        &env,
        DEPTH,
        "cap",
        &gap_goal(&k),
        &[(&[], &empty_cap), (&["previous_cap"], &next_cap)],
    )?;
    let proof = induction_on(
        &env,
        DEPTH,
        "depth",
        &motive(&d),
        &[(&[], &base), (&["depth"], &step)],
    )?;
    Ok((env, proof))
}

fn excess_append_claim(k: &Term, xs: &Term, ys: &Term) -> Prop {
    Prop::Eq(
        excess_sum(k, &append_depths(xs, ys)),
        excess_sum(k, xs) + excess_sum(k, ys),
    )
}

/// Concatenation splits the excess sum, at any cap.
pub fn kraft_excess_append() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [k, d, xs, ys] = ["cap", "depth", "rest", "suffix"].map(Term::var);
    let nil = symb(NIL, vec![]);
    let cons = symb(CONS, vec![d.clone(), xs.clone()]);
    let y_sum = excess_sum(&k, &ys);
    let Prop::Eq(a, b) = excess_append_claim(&k, &nil, &ys) else {
        unreachable!()
    };
    let base = crate::peano::chain(&[
        convert(&env, &a, &y_sum)?,
        sym(nat_env(), &zero_add_ax(&y_sum)?)?,
        convert(&env, &(Term::lit(0) + y_sum.clone()), &b)?,
    ])?;
    let Prop::Eq(a, b) = excess_append_claim(&k, &cons, &ys) else {
        unreachable!()
    };
    let Prop::Eq(u, _) = excess_append_claim(&k, &xs, &ys) else {
        unreachable!()
    };
    let x_sum = excess_sum(&k, &xs);
    let head = excess(&k, &d);
    let step = crate::peano::chain(&[
        convert(&env, &a, &(head.clone() + u))?,
        add_congr(nat_env(), &refl(nat_env(), &head)?, &assume(nat_env(), excess_append_claim(&k, &xs, &ys))?)?,
        sym(nat_env(), &crate::peano::add_assoc_at(&head, &x_sum, &y_sum)?)?,
        convert(&env, &((head + x_sum) + y_sum), &b)?,
    ])?;
    let t = induction_on(
        &env,
        DEPTHS,
        "rest",
        &excess_append_claim(&k, &xs, &ys),
        &[(&[], &base), (&["depth", "rest"], &step)],
    )?;
    Ok((env, all_intro(nat_env(), "cap", &all_intro(nat_env(), "suffix", &t)?)?))
}

fn excess_shift_claim(k: &Term, xs: &Term) -> Prop {
    Prop::Eq(excess_sum(&at(DS, k), &at(SHIFT, xs)), excess_sum(k, xs))
}

/// Raising the cap and shifting every depth by one leaves the excess sum alone.
pub fn kraft_excess_shift() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [k, d, xs] = ["cap", "depth", "rest"].map(Term::var);
    let nil = symb(NIL, vec![]);
    let cons = symb(CONS, vec![d.clone(), xs.clone()]);
    let Prop::Eq(a, b) = excess_shift_claim(&k, &nil) else {
        unreachable!()
    };
    let base = convert(&env, &a, &b)?;
    let Prop::Eq(a, b) = excess_shift_claim(&k, &cons) else {
        unreachable!()
    };
    let Prop::Eq(l, r) = excess_shift_claim(&k, &xs) else {
        unreachable!()
    };
    let head = excess(&k, &d);
    let step = crate::peano::chain(&[
        convert(&env, &a, &(head.clone() + l))?,
        add_congr(nat_env(), &refl(nat_env(), &head)?, &assume(nat_env(), excess_shift_claim(&k, &xs))?)?,
        convert(&env, &(head + r), &b)?,
    ])?;
    let t = induction_on(
        &env,
        DEPTHS,
        "rest",
        &excess_shift_claim(&k, &xs),
        &[(&[], &base), (&["depth", "rest"], &step)],
    )?;
    Ok((env, all_intro(nat_env(), "cap", &t)?))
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

/// A list whose every depth is within the cap stays within a larger cap.
pub fn kraft_excess_raise() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [k, j, d, xs] = ["mcap", "mextra", "depth", "rest"].map(Term::var);
    let nil = symb(NIL, vec![]);
    let cons = symb(CONS, vec![d.clone(), xs.clone()]);
    let z = Term::lit(0);
    let motive = all("mcap", all("mextra", raise_claim(&k, &j, &xs)));
    let base = all_intro(nat_env(), 
        "mcap",
        &all_intro(nat_env(), 
            "mextra",
            &imp_intro(nat_env(), 
                &guard(&k, &nil),
                &and_elim_right(nat_env(), &and_intro(nat_env(), 
                    &assume(nat_env(), guard(&k, &nil))?,
                    &sym(nat_env(), &convert(&env, &z, &excess_sum(&uadd(&k, &j), &nil))?)?,
                )?)?,
            )?,
        )?,
    )?;
    let h = assume(nat_env(), guard(&k, &cons))?;
    let Prop::Eq(split, _zero) = h.concl() else {
        unreachable!()
    };
    let head_term = excess(&k, &d);
    let tail_term = excess_sum(&k, &xs);
    let sum_form = head_term.clone() + tail_term.clone();
    trace("split", &h);
    let total = crate::peano::chain(&[convert(&env, &sum_form, split)?, h.clone()])?;
    trace("total", &total);
    let each = imp_elim(nat_env(), &crate::peano::zero_sum_at(&head_term, &tail_term)?, &total)?;
    trace("each", &each);
    let swapped = crate::peano::chain(&[
        sym(nat_env(), &crate::peano::add_comm_at(&head_term, &tail_term)?)?,
        total.clone(),
    ])?;
    trace("swapped", &swapped);
    let rest_guard = imp_elim(nat_env(), 
        &crate::peano::zero_sum_at(&tail_term, &head_term)?,
        &swapped,
    )?;
    trace("rest_guard", &rest_guard);
    let ih = all_elim(nat_env(), &all_elim(nat_env(), &assume(nat_env(), motive.clone())?, &k)?, &j)?;
    let rest = imp_elim(nat_env(), &ih, &rest_guard)?;
    trace("rest", &rest);
    let raised = imp_elim(nat_env(), 
        &all_elim(nat_env(), &all_elim(nat_env(), &all_elim(nat_env(), &extended_weight(&env)?, &j)?, &k)?, &d)?,
        &each,
    )?;
    trace("raised", &raised);
    let head_guard = and_elim_left(nat_env(), &raised)?;
    let Prop::Eq(rl, rr) = guard(&uadd(&k, &j), &cons) else {
        unreachable!()
    };
    let opened = convert(
        &env,
        &rl,
        &(excess(&uadd(&k, &j), &d) + excess_sum(&uadd(&k, &j), &xs)),
    )?;
    trace("opened", &opened);
    let joined = add_congr(nat_env(), &head_guard, &rest)?;
    trace("joined", &joined);
    let zeroed = zero_add_ax(&z)?;
    trace("zeroed", &zeroed);
    let closed = convert(&env, &z, &rr)?;
    trace("closed", &closed);
    let body = crate::peano::chain(&[opened, joined, zeroed, closed])?;
    let step = all_intro(nat_env(), 
        "mcap",
        &all_intro(nat_env(), "mextra", &imp_intro(nat_env(), h.concl(), &body)?)?,
    )?;
    let t = induction_on(
        &env,
        DEPTHS,
        "rest",
        &motive,
        &[(&[], &base), (&["depth", "rest"], &step)],
    )?;
    Ok((env, t))
}

fn scale_claim(k: &Term, j: &Term, xs: &Term) -> Prop {
    implies(
        guard(k, xs),
        Prop::Eq(depth_sum(&uadd(k, j), xs), depth_sum(k, xs) * upow(j)),
    )
}

/// Within the cap, raising it by `j` multiplies the whole weight sum by `2^j`.
pub fn kraft_sum_scale() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [k, j, d, xs] = ["mcap", "mextra", "depth", "rest"].map(Term::var);
    let nil = symb(NIL, vec![]);
    let cons = symb(CONS, vec![d.clone(), xs.clone()]);
    let z = Term::lit(0);
    let two = upow(&j);
    let motive = all("mcap", all("mextra", scale_claim(&k, &j, &xs)));
    let base_body = crate::peano::chain(&[
        convert(&env, &depth_sum(&uadd(&k, &j), &nil), &z)?,
        sym(nat_env(), &crate::peano::mul_zero_at(&two)?)?,
        sym(nat_env(), &crate::peano::mul_comm_at(&z, &two)?)?,
        convert(
            &env,
            &(z.clone() * two.clone()),
            &(depth_sum(&k, &nil) * two.clone()),
        )?,
    ])?;
    trace("scale base", &base_body);
    let base = all_intro(nat_env(), 
        "mcap",
        &all_intro(nat_env(), 
            "mextra",
            &imp_intro(nat_env(), 
                &guard(&k, &nil),
                &and_elim_right(nat_env(), &and_intro(nat_env(), &assume(nat_env(), guard(&k, &nil))?, &base_body)?)?,
            )?,
        )?,
    )?;
    let h = assume(nat_env(), guard(&k, &cons))?;
    let Prop::Eq(split, _zero) = h.concl() else {
        unreachable!()
    };
    let head_term = excess(&k, &d);
    let tail_term = excess_sum(&k, &xs);
    let sum_form = head_term.clone() + tail_term.clone();
    let total = crate::peano::chain(&[convert(&env, &sum_form, split)?, h.clone()])?;
    let each = imp_elim(nat_env(), &crate::peano::zero_sum_at(&head_term, &tail_term)?, &total)?;
    let swapped = crate::peano::chain(&[
        sym(nat_env(), &crate::peano::add_comm_at(&head_term, &tail_term)?)?,
        total.clone(),
    ])?;
    let rest_guard = imp_elim(nat_env(), 
        &crate::peano::zero_sum_at(&tail_term, &head_term)?,
        &swapped,
    )?;
    let ih = all_elim(nat_env(), &all_elim(nat_env(), &assume(nat_env(), motive.clone())?, &k)?, &j)?;
    let rest = imp_elim(nat_env(), &ih, &rest_guard)?;
    trace("scale rest", &rest);
    let raised = imp_elim(nat_env(), 
        &all_elim(nat_env(), &all_elim(nat_env(), &all_elim(nat_env(), &extended_weight(&env)?, &j)?, &k)?, &d)?,
        &each,
    )?;
    let scaled = and_elim_right(nat_env(), &raised)?;
    trace("scale scaled", &scaled);
    let head = weight(&k, &d);
    let tail = depth_sum(&k, &xs);
    let Prop::Imp(_guard, goal) = scale_claim(&k, &j, &cons) else {
        unreachable!()
    };
    let Prop::Eq(rl, rr) = *goal else {
        unreachable!()
    };
    let opened = convert(
        &env,
        &rl,
        &(weight(&uadd(&k, &j), &d) + depth_sum(&uadd(&k, &j), &xs)),
    )?;
    trace("scale opened", &opened);
    let joined = add_congr(nat_env(), &scaled, &rest)?;
    trace("scale joined", &joined);
    let pulled = sym(nat_env(), &crate::peano::chain(&[
        crate::peano::mul_comm_at(&(head.clone() + tail.clone()), &two)?,
        crate::peano::distrib_at(&two, &head, &tail)?,
        add_congr(nat_env(), 
            &crate::peano::mul_comm_at(&two, &head)?,
            &crate::peano::mul_comm_at(&two, &tail)?,
        )?,
    ])?)?;
    trace("scale pulled", &pulled);
    let closed = convert(&env, &((head.clone() + tail.clone()) * two.clone()), &rr)?;
    trace("scale closed", &closed);
    let body = crate::peano::chain(&[opened, joined, pulled, closed])?;
    let step = all_intro(nat_env(), 
        "mcap",
        &all_intro(nat_env(), "mextra", &imp_intro(nat_env(), h.concl(), &body)?)?,
    )?;
    let t = induction_on(
        &env,
        DEPTHS,
        "rest",
        &motive,
        &[(&[], &base), (&["depth", "rest"], &step)],
    )?;
    Ok((env, t))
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

/// The common denominator is two to the power of the unary internal count.
pub fn kraft_denominator_is_two_to_the_cap() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let (t, l, r) = (Term::var("tree"), Term::var("left"), Term::var("right"));
    let two = Term::lit(2);
    let base = |ctor: &str| -> Result<Thm, Error> {
        let tree = symb(ctor, vec![]);
        convert(&env, &den(&tree), &at(TWO_POW, &icap(&tree)))
    };
    let (dl, dr) = (den(&l), den(&r));
    let (cl, cr) = (icap(&l), icap(&r));
    let pair = dl.clone() * dr.clone();
    let forward = split_denominator(&env, &l, &r)?;
    let back = sym(nat_env(), &forward)?;
    trace("cap den", &back);
    let rewritten = convert(
        &env,
        &(dl.clone() * dr.clone() + pair.clone()),
        &(pair.clone() + pair.clone()),
    )?;
    trace("cap rewritten", &rewritten);
    let one_pair = crate::peano::chain(&[
        crate::peano::mul_comm_at(&Term::lit(1), &pair)?,
        crate::divmod::mul_one(&pair)?,
    ])?;
    let doubled = sym(nat_env(), &crate::peano::chain(&[
        succ_mul_ax(&Term::lit(1), &pair)?,
        add_congr(nat_env(), &refl(nat_env(), &pair)?, &one_pair)?,
    ])?)?;
    trace("cap doubled", &doubled);
    let ih_l = sym(nat_env(), &assume(nat_env(), den_pow_claim(&l))?)?;
    let ih_r = sym(nat_env(), &assume(nat_env(), den_pow_claim(&r))?)?;
    let split_cap = at(TWO_POW, &at(DS, &uadd(&cl, &cr)));
    let factors = mul_congr(nat_env(), &refl(nat_env(), &two)?, &mul_congr(nat_env(), &ih_l, &ih_r)?)?;
    trace("cap factors", &factors);
    let inner = at(TWO_POW, &uadd(&cl, &cr));
    let instantiated = all_elim(nat_env(), &all_elim(nat_env(), &pow_sum(&env)?, &cr)?, &cl)?;
    let spread = crate::peano::chain(&[
        convert(&env, &split_cap, &(two.clone() * inner.clone()))?,
        mul_congr(nat_env(), &refl(nat_env(), &two)?, &instantiated)?,
    ])?;
    trace("cap spread", &spread);
    let joined = crate::peano::chain(&[
        back,
        rewritten,
        doubled,
        convert(
            &env,
            &(suc(Term::lit(1)) * pair.clone()),
            &(two.clone() * pair.clone()),
        )?,
        sym(nat_env(), &factors)?,
        sym(nat_env(), &spread)?,
        convert(
            &env,
            &split_cap,
            &at(TWO_POW, &icap(&symb(SPLIT, vec![l.clone(), r.clone()]))),
        )?,
    ])?;
    trace("cap joined", &joined);
    let proof = induction_on(
        &env,
        TREE,
        "tree",
        &den_pow_claim(&t),
        &[
            (&[], &base(EMPTY)?),
            (&[], &base(LEAF)?),
            (&["left", "right"], &joined),
        ],
    )?;
    Ok((env, proof))
}

/// The four congruence rules the kernel trusts, proved from `subst_eq` with the
/// statements they are used at.
///
/// This is the check that `subst_eq` can replace them. The rules themselves stay
/// in place until the Kraft work is finished; the point here is that the trusted
/// base is not needed for them.
pub fn congruence_lemmas() -> Result<Vec<(&'static str, Thm)>, Error> {
    let env = Env::new();
    let [a, b, c, d] = ["la", "lb", "lc", "ld"].map(Term::var);
    let succ = {
        let h = assume(nat_env(), Prop::Eq(a.clone(), b.clone()))?;
        let start = refl(nat_env(), &suc(a.clone()))?;
        let swapped = subst_eq(nat_env(), &env, &h, &start, Side::Left)?;
        let body = sym(nat_env(), &swapped)?;
        imp_intro(nat_env(), &Prop::Eq(a.clone(), b.clone()), &body)?
    };
    let binary = |op: fn(Term, Term) -> Term| -> Result<Thm, Error> {
        let h1 = assume(nat_env(), Prop::Eq(a.clone(), c.clone()))?;
        let h2 = assume(nat_env(), Prop::Eq(b.clone(), d.clone()))?;
        let start = refl(nat_env(), &op(a.clone(), b.clone()))?;
        let left = subst_eq(nat_env(), &env, &h1, &start, Side::Left)?;
        let back = sym(nat_env(), &left)?;
        let right = subst_eq(nat_env(), &env, &h2, &back, Side::Right)?;
        let carried = and_elim_right(nat_env(), &and_intro(nat_env(), &h2, &right)?)?;
        let carried = and_elim_right(nat_env(), &and_intro(nat_env(), &h1, &carried)?)?;
        imp_intro(nat_env(), 
            &Prop::Eq(a.clone(), c.clone()),
            &imp_intro(nat_env(), &Prop::Eq(b.clone(), d.clone()), &carried)?,
        )
    };
    let add = binary(|x, y| x + y)?;
    let mul = binary(|x, y| x * y)?;
    let pow = {
        let [p, q] = ["lp", "lq"].map(Term::var);
        let h = assume(nat_env(), Prop::Eq(a.clone(), b.clone()))?;
        let start = assume(nat_env(), Prop::Pow(a.clone(), p.clone(), q.clone()))?;
        let moved = subst_eq(nat_env(), &env, &h, &start, Side::Both)?;
        let body = imp_intro(nat_env(), &Prop::Pow(a.clone(), p.clone(), q.clone()), &moved)?;
        let body = imp_intro(nat_env(), &Prop::Eq(a.clone(), b.clone()), &body)?;
        all_intro(nat_env(), "lq", &all_intro(nat_env(), "lp", &body)?)?
    };
    Ok(vec![
        ("succ_congr_from_subst", succ),
        ("add_congr_from_subst", add),
        ("mul_congr_from_subst", mul),
        ("pow_congr_from_subst", pow),
    ])
}

/// The rule refuses a substitution between terms of different types.
pub fn subst_eq_refuses_two_types() -> Result<Thm, Error> {
    let env = kraft_environment()?;
    let wrong = Prop::Eq(Term::lit(0), symb(DZ, vec![]));
    let eq = assume(nat_env(), wrong)?;
    let target = refl(nat_env(), &Term::lit(1))?;
    subst_eq(nat_env(), &env, &eq, &target, Side::Left)
}

/// The rule refuses a substitution that a binder would capture.
pub fn subst_eq_refuses_capture() -> Result<Thm, Error> {
    let env = Env::new();
    let x = Term::var("cx");
    let y = Term::var("cy");
    let eq = assume(nat_env(), Prop::Eq(x.clone(), y.clone()))?;
    let inner = refl(nat_env(), &x)?;
    let target = all_intro(nat_env(), "cy", &inner)?;
    subst_eq(nat_env(), &env, &eq, &target, Side::Both)
}

fn cap_succ_congr(a: &Term, eq: &Thm) -> Result<Thm, Error> {
    let env = kraft_environment()?;
    let start = refl(nat_env(), &at(DS, a))?;
    let swapped = subst_eq(nat_env(), &env, eq, &start, Side::Left)?;
    sym(nat_env(), &swapped)
}

fn uadd_right_zero(k: &Term) -> Prop {
    Prop::Eq(uadd(k, &symb(DZ, vec![])), k.clone())
}

/// `cap + 0 = cap` for the unary cap addition.
pub fn kraft_cap_add_zero() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let k = Term::var("ck");
    let z = symb(DZ, vec![]);
    let base = convert(&env, &uadd(&z, &z), &z)?;
    let next = at(DS, &k);
    let step = crate::peano::chain(&[
        convert(&env, &uadd(&next, &z), &at(DS, &uadd(&k, &z)))?,
        cap_succ_congr(&uadd(&k, &z), &assume(nat_env(), uadd_right_zero(&k))?)?,
        convert(&env, &at(DS, &k), &next.clone())?,
    ])?;
    let t = induction_on(
        &env,
        DEPTH,
        "ck",
        &uadd_right_zero(&k),
        &[(&[], &base), (&["ck"], &step)],
    )?;
    Ok((env, t))
}

fn uadd_succ_right(k: &Term, p: &Term) -> Prop {
    Prop::Eq(uadd(k, &at(DS, p)), at(DS, &uadd(k, p)))
}

/// The second argument of the cap addition steps one successor at a time.
pub fn kraft_cap_succ_right() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [k, p] = ["sk", "sp"].map(Term::var);
    let z = symb(DZ, vec![]);
    let next = at(DS, &p);
    let base = convert(&env, &uadd(&z, &next), &at(DS, &uadd(&z, &p)))?;
    let step = crate::peano::chain(&[
        convert(&env, &uadd(&at(DS, &k), &next), &at(DS, &uadd(&k, &next)))?,
        cap_succ_congr(&uadd(&k, &next), &assume(nat_env(), uadd_succ_right(&k, &p))?)?,
        convert(
            &env,
            &at(DS, &at(DS, &uadd(&k, &p))),
            &at(DS, &uadd(&at(DS, &k), &p)),
        )?,
    ])?;
    let t = induction_on(
        &env,
        DEPTH,
        "sk",
        &uadd_succ_right(&k, &p),
        &[(&[], &base), (&["sk"], &step)],
    )?;
    Ok((env, all_intro(nat_env(), "sp", &t)?))
}

fn uadd_comm_claim(k: &Term, j: &Term) -> Prop {
    Prop::Eq(uadd(k, j), uadd(j, k))
}

/// The cap addition commutes, so one cap term can be read from either side.
pub fn kraft_cap_add_commutes() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [k, j] = ["ck", "cj"].map(Term::var);
    let z = symb(DZ, vec![]);
    let right_zero = all_elim(nat_env(), &kraft_cap_add_zero()?.1, &j)?;
    let base = crate::peano::chain(&[convert(&env, &uadd(&z, &j), &j)?, sym(nat_env(), &right_zero)?])?;
    let succ_right = all_elim(nat_env(), &kraft_cap_succ_right()?.1, &k)?;
    let step = crate::peano::chain(&[
        convert(&env, &uadd(&at(DS, &k), &j), &at(DS, &uadd(&k, &j)))?,
        cap_succ_congr(&uadd(&k, &j), &assume(nat_env(), uadd_comm_claim(&k, &j))?)?,
        sym(nat_env(), &all_elim(nat_env(), &succ_right, &j)?)?,
    ])?;
    let t = induction_on(
        &env,
        DEPTH,
        "ck",
        &uadd_comm_claim(&k, &j),
        &[(&[], &base), (&["ck"], &step)],
    )?;
    Ok((env, all_intro(nat_env(), "cj", &t)?))
}

fn bridge(t: &Term) -> Prop {
    Prop::And(
        Box::new(Prop::Eq(num(t), depth_sum(&icap(t), &depths(t)))),
        Box::new(guard(&icap(t), &depths(t))),
    )
}

/// `N(t)` is the weight sum over the leaf depths, and every depth is within the
/// internal count. One induction carries both, because the sum needs the bound
/// to keep the exponent from saturating.
pub fn kraft_tree_bridge() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let (t, l, r) = (Term::var("tree"), Term::var("left"), Term::var("right"));
    let z = Term::lit(0);
    let o = Term::lit(1);
    let empty_tree = symb(EMPTY, vec![]);
    let empty = and_intro(nat_env(), 
        &convert(
            &env,
            &num(&empty_tree),
            &depth_sum(&icap(&empty_tree), &depths(&empty_tree)),
        )?,
        &convert(
            &env,
            &excess_sum(&icap(&empty_tree), &depths(&empty_tree)),
            &z,
        )?,
    )?;
    let leaf_tree = symb(LEAF, vec![]);
    let (leaf_cap, leaf_depths) = (icap(&leaf_tree), depths(&leaf_tree));
    let leaf_first = crate::peano::chain(&[
        convert(&env, &num(&leaf_tree), &o)?,
        sym(nat_env(), &crate::peano::add_zero_at(&o)?)?,
        convert(
            &env,
            &(o.clone() + z.clone()),
            &depth_sum(&leaf_cap, &leaf_depths),
        )?,
    ])?;
    let leaf_second = crate::peano::chain(&[
        convert(
            &env,
            &excess_sum(&leaf_cap, &leaf_depths),
            &(z.clone() + z.clone()),
        )?,
        zero_add_ax(&z)?,
    ])?;
    let leaf = and_intro(nat_env(), &leaf_first, &leaf_second)?;
    let split_tree = symb(SPLIT, vec![l.clone(), r.clone()]);
    let (il, ir) = (icap(&l), icap(&r));
    let cap = at(DS, &uadd(&il, &ir));
    let combined = uadd(&il, &ir);
    let (dl_, dr_) = (depths(&l), depths(&r));
    let (shift_l, shift_r) = (at(SHIFT, &dl_), at(SHIFT, &dr_));
    let joint = append_depths(&shift_l, &shift_r);
    let (nl, nr) = (num(&l), num(&r));
    let (denl, denr) = (den(&l), den(&r));
    let (sum_l, sum_r) = (depth_sum(&il, &dl_), depth_sum(&ir, &dr_));
    let ih_l = assume(nat_env(), bridge(&l))?;
    let ih_r = assume(nat_env(), bridge(&r))?;
    let guard_l = and_elim_right(nat_env(), &ih_l)?;
    let guard_r = and_elim_right(nat_env(), &ih_r)?;
    let scale_l = imp_elim(nat_env(), 
        &all_elim(nat_env(), 
            &all_elim(nat_env(), &all_elim(nat_env(), &kraft_sum_scale()?.1, &dl_)?, &il)?,
            &ir,
        )?,
        &guard_l,
    )?;
    let raw_scale_r = imp_elim(nat_env(), 
        &all_elim(nat_env(), 
            &all_elim(nat_env(), &all_elim(nat_env(), &kraft_sum_scale()?.1, &dr_)?, &ir)?,
            &il,
        )?,
        &guard_r,
    )?;
    let swapped_cap = all_elim(nat_env(), &all_elim(nat_env(), &kraft_cap_add_commutes()?.1, &il)?, &ir)?;
    let scale_r = subst_eq(nat_env(), &env, &swapped_cap, &raw_scale_r, Side::Both)?;
    let den_pow = kraft_denominator_is_two_to_the_cap()?.1;
    let den_l = all_elim(nat_env(), &den_pow, &l)?;
    let den_r = all_elim(nat_env(), &den_pow, &r)?;
    let append_sum = all_elim(nat_env(), &all_elim(nat_env(), &kraft_depth_append()?.1, &cap)?, &shift_r)?;
    let append_sum = all_elim(nat_env(), &append_sum, &shift_l)?;
    let fold_l = all_elim(nat_env(), &all_elim(nat_env(), &kraft_depth_shift()?.1, &combined)?, &dl_)?;
    let fold_r = all_elim(nat_env(), &all_elim(nat_env(), &kraft_depth_shift()?.1, &combined)?, &dr_)?;
    let f1 = convert(
        &env,
        &num(&split_tree),
        &(nl.clone() * denr.clone() + nr.clone() * denl.clone()),
    )?;
    let f2 = add_congr(nat_env(), 
        &mul_congr(nat_env(), &and_elim_left(nat_env(), &ih_l)?, &refl(nat_env(), &denr)?)?,
        &mul_congr(nat_env(), &and_elim_left(nat_env(), &ih_r)?, &refl(nat_env(), &denl)?)?,
    )?;
    let f3 = add_congr(nat_env(), 
        &mul_congr(nat_env(), &refl(nat_env(), &sum_l)?, &den_r)?,
        &mul_congr(nat_env(), &refl(nat_env(), &sum_r)?, &den_l)?,
    )?;
    let f4 = sym(nat_env(), &add_congr(nat_env(), &scale_l, &scale_r)?)?;
    let f5 = add_congr(nat_env(), &sym(nat_env(), &fold_l)?, &sym(nat_env(), &fold_r)?)?;
    let f6 = sym(nat_env(), &append_sum)?;
    let f7 = convert(
        &env,
        &depth_sum(&cap, &joint),
        &depth_sum(&cap, &depths(&split_tree)),
    )?;
    let first = crate::peano::chain(&[f1, f2, f3, f4, f5, f6, f7])?;
    let first = crate::peano::chain(&[
        first,
        convert(
            &env,
            &depth_sum(&cap, &depths(&split_tree)),
            &depth_sum(&icap(&split_tree), &depths(&split_tree)),
        )?,
    ])?;
    let excess_append = all_elim(nat_env(), &all_elim(nat_env(), &kraft_excess_append()?.1, &cap)?, &shift_r)?;
    let excess_append = all_elim(nat_env(), &excess_append, &shift_l)?;
    let excess_fold_l = all_elim(nat_env(), &all_elim(nat_env(), &kraft_excess_shift()?.1, &combined)?, &dl_)?;
    let excess_fold_r = all_elim(nat_env(), &all_elim(nat_env(), &kraft_excess_shift()?.1, &combined)?, &dr_)?;
    let raise_l = imp_elim(nat_env(), 
        &all_elim(nat_env(), 
            &all_elim(nat_env(), &all_elim(nat_env(), &kraft_excess_raise()?.1, &dl_)?, &il)?,
            &ir,
        )?,
        &guard_l,
    )?;
    let raw_raise_r = imp_elim(nat_env(), 
        &all_elim(nat_env(), 
            &all_elim(nat_env(), &all_elim(nat_env(), &kraft_excess_raise()?.1, &dr_)?, &ir)?,
            &il,
        )?,
        &guard_r,
    )?;
    let raise_r = subst_eq(nat_env(), &env, &swapped_cap, &raw_raise_r, Side::Both)?;
    let second = crate::peano::chain(&[
        convert(
            &env,
            &excess_sum(&icap(&split_tree), &depths(&split_tree)),
            &excess_sum(&cap, &depths(&split_tree)),
        )?,
        convert(
            &env,
            &excess_sum(&cap, &depths(&split_tree)),
            &excess_sum(&cap, &joint),
        )?,
        excess_append,
        add_congr(nat_env(), &excess_fold_l, &excess_fold_r)?,
        add_congr(nat_env(), &raise_l, &raise_r)?,
        zero_add_ax(&z)?,
    ])?;
    let split = and_intro(nat_env(), &first, &second)?;
    let proof = induction_on(
        &env,
        TREE,
        "tree",
        &bridge(&t),
        &[(&[], &empty), (&[], &leaf), (&["left", "right"], &split)],
    )?;
    Ok((env, proof))
}

fn uadd_measure_claim(k: &Term, j: &Term) -> Prop {
    Prop::Eq(at(MEASURE, &uadd(k, j)), at(MEASURE, k) + at(MEASURE, j))
}

/// The unary cap addition counts what the natural addition counts.
pub fn kraft_cap_measure_adds() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [k, j] = ["ck", "cj"].map(Term::var);
    let z = symb(DZ, vec![]);
    let base = crate::peano::chain(&[
        convert(&env, &at(MEASURE, &uadd(&z, &j)), &at(MEASURE, &j))?,
        sym(nat_env(), &zero_add_ax(&at(MEASURE, &j))?)?,
        convert(
            &env,
            &(Term::lit(0) + at(MEASURE, &j)),
            &(at(MEASURE, &z) + at(MEASURE, &j)),
        )?,
    ])?;
    let next = at(DS, &k);
    let step = crate::peano::chain(&[
        convert(
            &env,
            &at(MEASURE, &uadd(&next, &j)),
            &suc(at(MEASURE, &uadd(&k, &j))),
        )?,
        succ_congr(nat_env(), &assume(nat_env(), uadd_measure_claim(&k, &j))?)?,
        sym(nat_env(), &succ_add_ax(&at(MEASURE, &k), &at(MEASURE, &j))?)?,
        convert(
            &env,
            &(suc(at(MEASURE, &k)) + at(MEASURE, &j)),
            &(at(MEASURE, &next) + at(MEASURE, &j)),
        )?,
    ])?;
    let t = induction_on(
        &env,
        DEPTH,
        "ck",
        &uadd_measure_claim(&k, &j),
        &[(&[], &base), (&["ck"], &step)],
    )?;
    Ok((env, all_intro(nat_env(), "cj", &t)?))
}

fn cap_measure_claim(t: &Term) -> Prop {
    Prop::Eq(at(MEASURE, &icap(t)), at(INTERNAL, t))
}

/// The unary internal count measures to the natural one.
pub fn kraft_cap_measure() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let (t, l, r) = (Term::var("tree"), Term::var("left"), Term::var("right"));
    let base = |ctor: &str| -> Result<Thm, Error> {
        let tree = symb(ctor, vec![]);
        convert(&env, &at(MEASURE, &icap(&tree)), &at(INTERNAL, &tree))
    };
    let split_tree = symb(SPLIT, vec![l.clone(), r.clone()]);
    let (il, ir) = (icap(&l), icap(&r));
    let measure_adds = all_elim(nat_env(), &all_elim(nat_env(), &kraft_cap_measure_adds()?.1, &ir)?, &il)?;
    let step = crate::peano::chain(&[
        convert(
            &env,
            &at(MEASURE, &icap(&split_tree)),
            &suc(at(MEASURE, &uadd(&il, &ir))),
        )?,
        succ_congr(nat_env(), &measure_adds)?,
        succ_congr(nat_env(), &add_congr(nat_env(), 
            &assume(nat_env(), cap_measure_claim(&l))?,
            &assume(nat_env(), cap_measure_claim(&r))?,
        )?)?,
        convert(
            &env,
            &suc(at(INTERNAL, &l) + at(INTERNAL, &r)),
            &at(INTERNAL, &split_tree),
        )?,
    ])?;
    let proof = induction_on(
        &env,
        TREE,
        "tree",
        &cap_measure_claim(&t),
        &[
            (&[], &base(EMPTY)?),
            (&[], &base(LEAF)?),
            (&["left", "right"], &step),
        ],
    )?;
    Ok((env, proof))
}

fn pow2m1_claim(k: &Term) -> Prop {
    Prop::Eq(at(TWO_POW, k), suc(at(POW2M1, k)))
}

/// `2^k` is the successor of a number the proof carries: the witness a bound
/// `1 <= 2^k` needs, with no subtraction anywhere.
pub fn kraft_two_pow_is_a_successor() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let k = Term::var("pk");
    let z = symb(DZ, vec![]);
    let base = convert(&env, &at(TWO_POW, &z), &suc(at(POW2M1, &z)))?;
    let next = at(DS, &k);
    let m = at(POW2M1, &k);
    let one = Term::lit(1);
    let two = Term::lit(2);
    let step = crate::peano::chain(&[
        convert(&env, &at(TWO_POW, &next), &(two.clone() * at(TWO_POW, &k)))?,
        mul_congr(nat_env(), &refl(nat_env(), &two)?, &assume(nat_env(), pow2m1_claim(&k))?)?,
        convert(
            &env,
            &(two.clone() * suc(m.clone())),
            &(suc(one.clone()) * suc(m.clone())),
        )?,
        succ_mul_ax(&one, &suc(m.clone()))?,
        add_congr(nat_env(), 
            &refl(nat_env(), &suc(m.clone()))?,
            &crate::peano::chain(&[
                crate::peano::mul_comm_at(&one, &suc(m.clone()))?,
                crate::divmod::mul_one(&suc(m.clone()))?,
            ])?,
        )?,
        succ_add_ax(&m, &suc(m.clone()))?,
        succ_congr(nat_env(), &crate::peano::add_succ_at(&m, &m)?)?,
        convert(
            &env,
            &suc(suc(m.clone() + m.clone())),
            &suc(at(POW2M1, &next)),
        )?,
    ])?;
    let t = induction_on(
        &env,
        DEPTH,
        "pk",
        &pow2m1_claim(&k),
        &[(&[], &base), (&["pk"], &step)],
    )?;
    Ok((env, t))
}

fn one_le_weight_claim(cap: &Term, d: &Term) -> Prop {
    Prop::Le(
        Term::lit(1),
        weight(cap, d),
        symb(WITNESS, vec![cap.clone(), d.clone()]),
    )
}

/// `1 <= weight(cap, d)` with the witness the fold carries: the weight is a
/// product of twos, so it is always a successor and the witness says so. The
/// induction is on the depth with the cap quantified inside, because the cap
/// moves down with the depth.
pub fn kraft_weight_at_least_one() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [cap, d] = ["wcap", "wd"].map(Term::var);
    let z = symb(DZ, vec![]);
    let one = Term::lit(1);
    let zero = Term::lit(0);
    let witness = |cap: &Term, d: &Term| symb(WITNESS, vec![cap.clone(), d.clone()]);
    let pow_succ = kraft_two_pow_is_a_successor()?.1;
    let base = {
        let m = at(POW2M1, &cap);
        let w = witness(&cap, &z);
        let start = add_congr(nat_env(), &refl(nat_env(), &one)?, &convert(&env, &w, &m)?)?;
        let sum = crate::peano::chain(&[
            start,
            add_congr(nat_env(), &sym(nat_env(), &succ_lit(nat_env(), 0)?)?, &refl(nat_env(), &m)?)?,
            succ_add_ax(&zero, &m)?,
            succ_congr(nat_env(), &zero_add_ax(&m)?)?,
        ])?;
        let instance = all_elim(nat_env(), &pow_succ, &cap)?;
        let read_back = convert(&env, &at(TWO_POW, &cap), &weight(&cap, &z))?;
        let at_weight = crate::peano::chain(&[sym(nat_env(), &instance)?, read_back])?;
        let proved = le_intro(nat_env(), 
            &one,
            &weight(&cap, &z),
            &w,
            &crate::peano::chain(&[sum, at_weight])?,
        )?;
        all_intro(nat_env(), "wcap", &proved)?
    };
    let next = at(DS, &d);
    let step = {
        let smaller = assume(nat_env(), all("wcap", one_le_weight_claim(&cap, &d)))?;
        let down = all_elim(nat_env(), &smaller, &at(PARENT, &cap))?;
        let eq = le_elim(nat_env(), &down)?;
        let w = witness(&cap, &next);
        let start = convert(
            &env,
            &(one.clone() + w.clone()),
            &(one.clone() + witness(&at(PARENT, &cap), &d)),
        )?;
        let end = convert(&env, &weight(&at(PARENT, &cap), &d), &weight(&cap, &next))?;
        let proved = le_intro(nat_env(), 
            &one,
            &weight(&cap, &next),
            &w,
            &crate::peano::chain(&[start, eq, end])?,
        )?;
        all_intro(nat_env(), "wcap", &proved)?
    };
    let t = induction_on(
        &env,
        DEPTH,
        "wd",
        &all("wcap", one_le_weight_claim(&cap, &d)),
        &[(&[], &base), (&["wd"], &step)],
    )?;
    Ok((env, t))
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

/// `count xs <= sum cap xs`: every leaf weighs at least one, so the mass of
/// the list is at least the number of leaves. The witness is the slack fold,
/// which carries `weight - 1` for each leaf without ever subtracting.
pub fn kraft_count_le_sum() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [cap, xs] = ["ccap", "cxs"].map(Term::var);
    let nil = symb(NIL, vec![]);
    let d = Term::var("cd");
    let rest = Term::var("crest");
    let cons = |d: &Term, xs: &Term| symb(CONS, vec![d.clone(), xs.clone()]);
    let one = Term::lit(1);
    let zero = Term::lit(0);
    let base = {
        let lhs = count(&nil) + weight_slack(&cap, &nil);
        let at_zero = convert(&env, &lhs, &(zero.clone() + zero.clone()))?;
        let added = zero_add_ax(&zero)?;
        let at_sum = convert(&env, &zero, &depth_sum(&cap, &nil))?;
        let step = crate::peano::chain(&[at_zero, added, at_sum])?;
        let proved = le_intro(nat_env(), 
            &count(&nil),
            &depth_sum(&cap, &nil),
            &weight_slack(&cap, &nil),
            &step,
        )?;
        all_intro(nat_env(), "ccap", &proved)?
    };
    let head = cons(&d, &rest);
    let step = {
        let smaller = assume(nat_env(), all("ccap", count_le_sum_claim(&cap, &rest)))?;
        let c = count(&rest);
        let k = weight_slack(&cap, &rest);
        let s = depth_sum(&cap, &rest);
        let kp = k.clone();
        let sp = s.clone();
        let w = symb(WITNESS, vec![cap.clone(), d.clone()]);
        let weight_at = symb(WEIGHT, vec![cap.clone(), d.clone()]);
        let at_cap = all_elim(nat_env(), &smaller, &cap)?;
        let at_parent = at_cap.clone();
        let least = kraft_weight_at_least_one()?.1;
        let least = all_elim(nat_env(), &all_elim(nat_env(), &least, &d)?, &cap)?;
        let _ = (&k, &s, &at_cap);
        let c_one = crate::peano::chain(&[
            add_congr(nat_env(), &refl(nat_env(), &c)?, &sym(nat_env(), &succ_lit(nat_env(), 0)?)?)?,
            crate::peano::add_succ_at(&c, &zero)?,
            succ_congr(nat_env(), &crate::peano::add_zero_at(&c)?)?,
        ])?;
        let inside = crate::peano::chain(&[
            sym(nat_env(), &crate::peano::add_assoc_at(&c, &w, &kp)?)?,
            add_congr(nat_env(), &crate::peano::add_comm_at(&c, &w)?, &refl(nat_env(), &kp)?)?,
            crate::peano::add_assoc_at(&w, &c, &kp)?,
        ])?;
        let sum_cons = depth_sum(&cap, &head);
        let slack_cons = weight_slack(&cap, &head);
        let read_in = convert(
            &env,
            &(count(&head) + slack_cons.clone()),
            &(suc(c.clone()) + (w.clone() + kp.clone())),
        )?;
        let chain = crate::peano::chain(&[
            read_in,
            add_congr(nat_env(), &sym(nat_env(), &c_one)?, &refl(nat_env(), &(w.clone() + kp.clone()))?)?,
            add_congr(nat_env(), 
                &crate::peano::add_comm_at(&c, &one)?,
                &refl(nat_env(), &(w.clone() + kp.clone()))?,
            )?,
            crate::peano::add_assoc_at(&one, &c, &(w.clone() + kp.clone()))?,
            add_congr(nat_env(), &refl(nat_env(), &one)?, &inside)?,
            sym(nat_env(), &crate::peano::add_assoc_at(
                &one,
                &w,
                &(c.clone() + kp.clone()),
            )?)?,
            add_congr(nat_env(), &le_elim(nat_env(), &least)?, &le_elim(nat_env(), &at_parent)?)?,
            convert(&env, &(weight_at + sp), &sum_cons)?,
        ])?;
        let proved = le_intro(nat_env(), &count(&head), &sum_cons, &slack_cons, &chain)?;
        all_intro(nat_env(), "ccap", &proved)?
    };
    let t = induction_on(
        &env,
        DEPTHS,
        "cxs",
        &all("ccap", count_le_sum_claim(&cap, &xs)),
        &[(&[], &base), (&["cd", "crest"], &step)],
    )?;
    Ok((env, t))
}

/// `count (depths t) <= 2^cap t`: a finite full tree has at most `2^I` leaves,
/// with `I` the number of its internal nodes. This is the intermediate form;
/// the sharp one is at the tree's maximum length.
pub fn kraft_leaves_le_two_to_the_cap() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let t = Term::var("tree");
    let cap = icap(&t);
    let ds = depths(&t);
    let finite = all_elim(nat_env(), &kraft_finite_tree()?.1, &t)?;
    let den = all_elim(nat_env(), &kraft_denominator_is_two_to_the_cap()?.1, &t)?;
    let bounded = crate::order::le_congr_right(&finite, &den)?;
    let bridge = all_elim(nat_env(), &kraft_tree_bridge()?.1, &t)?;
    let num_eq = and_elim_left(nat_env(), &bridge)?;
    let counted = all_elim(nat_env(), &all_elim(nat_env(), &kraft_count_le_sum()?.1, &ds)?, &cap)?;
    let at_num = crate::order::le_congr_right(&counted, &sym(nat_env(), &num_eq)?)?;
    let chained = crate::order::le_trans(&at_num, &bounded)?;
    Ok((env, all_intro(nat_env(), "tree", &chained)?))
}

fn two_pow_add_claim(k: &Term, j: &Term) -> Prop {
    Prop::Eq(at(TWO_POW, &uadd(k, j)), at(TWO_POW, k) * at(TWO_POW, j))
}

/// `2^(k + j) = 2^k * 2^j` for the unary cap: raising the cap splits the power.
/// The induction is on the first summand, because that is the argument the
/// fold recurses on.
pub fn kraft_two_pow_adds() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [k, j] = ["pk", "pj"].map(Term::var);
    let z = symb(DZ, vec![]);
    let two = Term::lit(2);
    let one = Term::lit(1);
    let base = {
        let one_at = sym(nat_env(), &crate::peano::chain(&[
            crate::peano::mul_comm_at(&one, &at(TWO_POW, &j))?,
            crate::divmod::mul_one(&at(TWO_POW, &j))?,
        ])?)?;
        let step = crate::peano::chain(&[
            convert(&env, &at(TWO_POW, &uadd(&z, &j)), &at(TWO_POW, &j))?,
            one_at,
            convert(
                &env,
                &(one.clone() * at(TWO_POW, &j)),
                &(at(TWO_POW, &z) * at(TWO_POW, &j)),
            )?,
        ])?;
        all_intro(nat_env(), "pj", &step)?
    };
    let next = at(DS, &k);
    let step = {
        let smaller = assume(nat_env(), all("pj", two_pow_add_claim(&k, &j)))?;
        let ih = all_elim(nat_env(), &smaller, &j)?;
        let body = crate::peano::chain(&[
            convert(
                &env,
                &at(TWO_POW, &uadd(&next, &j)),
                &(two.clone() * at(TWO_POW, &uadd(&k, &j))),
            )?,
            mul_congr(nat_env(), &refl(nat_env(), &two)?, &ih)?,
            sym(nat_env(), &crate::peano::mul_assoc_at(
                &two,
                &at(TWO_POW, &k),
                &at(TWO_POW, &j),
            )?)?,
            mul_congr(nat_env(), 
                &convert(&env, &(two.clone() * at(TWO_POW, &k)), &at(TWO_POW, &next))?,
                &refl(nat_env(), &at(TWO_POW, &j))?,
            )?,
        ])?;
        all_intro(nat_env(), "pj", &body)?
    };
    let t = induction_on(
        &env,
        DEPTH,
        "pk",
        &all("pj", two_pow_add_claim(&k, &j)),
        &[(&[], &base), (&["pk"], &step)],
    )?;
    Ok((env, t))
}

fn two_pow_is_a_pow_claim(k: &Term) -> Prop {
    Prop::Pow(Term::lit(2), at(MEASURE, k), at(TWO_POW, k))
}

/// `2^k = 2^(measure k)`: the unary power fold and the natural-number power
/// are the same function. This is the bridge between the two worlds: the depth
/// side counts in `KraftDepth`, and every inequality about exponents is
/// arithmetic on `Nat`.
pub fn kraft_two_pow_is_a_pow_of_the_measure() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let k = Term::var("pk");
    let two = Term::lit(2);
    let z = symb(DZ, vec![]);
    let one = Term::lit(1);
    let base = {
        let start = crate::pow::pow_at(2, 0)?;
        let with_exponent =
            pow_congr(nat_env(), &convert(&env, &Term::lit(0), &at(MEASURE, &z))?, &start)?;
        pow_congr(nat_env(), &convert(&env, &one, &at(TWO_POW, &z))?, &with_exponent)?
    };
    let next = at(DS, &k);
    let step = {
        let smaller = assume(nat_env(), two_pow_is_a_pow_claim(&k))?;
        let (_, measure_k, two_pow_k) = match smaller.concl() {
            Prop::Pow(a, b, c) => (a.clone(), b.clone(), c.clone()),
            _ => unreachable!(),
        };
        let product = crate::peano::mul_comm_at(&two_pow_k, &two)?;
        let lifted = pow_succ(&smaller, &product)?;
        let exponent = pow_congr(nat_env(), 
            &convert(
                &env,
                &Term::Succ(Box::new(measure_k.clone())),
                &at(MEASURE, &next),
            )?,
            &lifted,
        )?;
        pow_congr(nat_env(), 
            &convert(&env, &(two.clone() * two_pow_k), &at(TWO_POW, &next))?,
            &exponent,
        )?
    };
    let t = induction_on(
        &env,
        DEPTH,
        "pk",
        &two_pow_is_a_pow_claim(&k),
        &[(&[], &base), (&["pk"], &step)],
    )?;
    Ok((env, t))
}

fn count_shift_claim(xs: &Term) -> Prop {
    Prop::Eq(count(&at(SHIFT, xs)), count(xs))
}

/// `count (shift xs) = count xs`: deepening every codeword by one adds no
/// leaves.
pub fn kraft_count_shift() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let xs = Term::var("sxs");
    let nil = symb(NIL, vec![]);
    let d = Term::var("sd");
    let rest = Term::var("srest");
    let head = symb(CONS, vec![d.clone(), rest.clone()]);
    let base = {
        let a = count(&at(SHIFT, &nil));
        let b = count(&nil);
        convert(&env, &a, &b)?
    };
    let step = {
        let smaller = assume(nat_env(), count_shift_claim(&rest))?;
        let a = count(&at(SHIFT, &head));
        let b = suc(count(&at(SHIFT, &rest)));
        let opening = convert(&env, &a, &b)?;
        let mid = succ_congr(nat_env(), &smaller)?;
        let c = suc(count(&rest));
        let dd = count(&head);
        let closing = convert(&env, &c, &dd)?;
        crate::peano::chain(&[opening, mid, closing])?
    };
    let t = induction_on(
        &env,
        DEPTHS,
        "sxs",
        &count_shift_claim(&xs),
        &[(&[], &base), (&["sd", "srest"], &step)],
    )?;
    Ok((env, t))
}

fn count_append_claim(xs: &Term, ys: &Term) -> Prop {
    Prop::Eq(count(&append_depths(xs, ys)), count(xs) + count(ys))
}

/// `count (append xs ys) = count xs + count ys`: a tree's leaf count is the
/// sum of the two sides' counts, which is what the induction on a split needs.
pub fn kraft_count_append() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let [xs, ys] = ["axs", "ays"].map(Term::var);
    let nil = symb(NIL, vec![]);
    let d = Term::var("ad");
    let rest = Term::var("arest");
    let head = symb(CONS, vec![d.clone(), rest.clone()]);
    let zero = Term::lit(0);
    let base = {
        let opening = convert(&env, &count(&append_depths(&nil, &ys)), &count(&ys))?;
        let middle = sym(nat_env(), &zero_add_ax(&count(&ys))?)?;
        let closing = convert(
            &env,
            &(zero.clone() + count(&ys)),
            &(count(&nil) + count(&ys)),
        )?;
        crate::peano::chain(&[opening, middle, closing])?
    };
    let step = {
        let smaller = assume(nat_env(), count_append_claim(&rest, &ys))?;
        let opening = convert(
            &env,
            &count(&append_depths(&head, &ys)),
            &suc(count(&append_depths(&rest, &ys))),
        )?;
        let middle = succ_congr(nat_env(), &smaller)?;
        let rewrite = succ_add_ax(&count(&rest), &count(&ys))?;
        let closing = convert(
            &env,
            &(suc(count(&rest)) + count(&ys)),
            &(count(&head) + count(&ys)),
        )?;
        crate::peano::chain(&[opening, middle, sym(nat_env(), &rewrite)?, closing])?
    };
    let t = induction_on(
        &env,
        DEPTHS,
        "axs",
        &count_append_claim(&xs, &ys),
        &[(&[], &base), (&["ad", "arest"], &step)],
    )?;
    Ok((env, all_intro(nat_env(), "ays", &t)?))
}

fn invariant(t: &Term) -> Prop {
    Prop::Eq(num(t) + slack(t), den(t))
}

fn case_eq(env: &Env, t: &Term, left: Term, right: Term, middle: &Thm) -> Result<Thm, Error> {
    trans(nat_env(), 
        &trans(nat_env(), &convert(env, &(num(t) + slack(t)), &left)?, middle)?,
        &convert(env, &right, &den(t))?,
    )
}

fn ring_at(values: [&Term; 6]) -> Result<Thm, Error> {
    let [a, b, c, d, e, f] = ["qa", "qb", "qc", "qd", "qe", "qf"].map(Term::var);
    let lhs = (a.clone() * f.clone() + c.clone() * e.clone())
        + (b.clone() * f.clone() + d.clone() * e.clone());
    let rhs = (a + b) * f + (c + d) * e;
    let bind = ["qa", "qb", "qc", "qd", "qe", "qf"];
    let goal = bind.iter().rev().fold(Prop::Eq(lhs, rhs), |p, n| {
        Prop::All((*n).into(), Box::new(p))
    });
    let mut proof = prove::prove(&goal, prove::Limits::default())?
        .ok_or(Error::Mismatch("Kraft: rearrangement was not proved"))?
        .theorem;
    for e in values {
        proof = all_elim(nat_env(), &proof, e)?;
    }
    Ok(proof)
}

fn split_denominator(env: &Env, l: &Term, r: &Term) -> Result<Thm, Error> {
    let (p, q) = (pred(l), pred(r));
    let d = suc(q.clone());
    let factor = den(l) * den(r);
    let tail = p.clone() * d.clone();
    let previous = q.clone() + tail.clone();
    let positive = trans(nat_env(), &succ_mul_ax(&p, &d)?, &succ_add_ax(&q, &tail)?)?;
    let expanded = trans(nat_env(), 
        &add_congr(nat_env(), &positive, &refl(nat_env(), &factor)?)?,
        &succ_add_ax(&previous, &factor)?,
    )?;
    trans(nat_env(), 
        &expanded,
        &convert(
            env,
            &suc(previous + factor),
            &den(&symb(SPLIT, vec![l.clone(), r.clone()])),
        )?,
    )
}

fn denominator_pow(t: &Term) -> Prop {
    Prop::Pow(Term::lit(2), at(INTERNAL, t), den(t))
}

/// On finite prefix trees, the denominator is two to the number of splits.
pub fn kraft_denominator_power() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let (t, l, r) = (Term::var("tree"), Term::var("left"), Term::var("right"));
    let two = Term::lit(2);
    let base = |ctor| -> Result<Thm, Error> {
        let tree = symb(ctor, vec![]);
        // Rewriting literal 0 or 1 is safe here: neither occurs in the base 2.
        let proof = pow_congr(nat_env(), 
            &convert(&env, &Term::lit(0), &at(INTERNAL, &tree))?,
            &pow_zero(&two)?,
        )?;
        pow_congr(nat_env(), &convert(&env, &Term::lit(1), &den(&tree))?, &proof)
    };
    let (il, ir) = (at(INTERNAL, &l), at(INTERNAL, &r));
    let dl = den(&l);
    let dr = den(&r);
    let factor = dl.clone() * dr.clone();
    let h1 = assume(nat_env(), denominator_pow(&l))?;
    let h2 = assume(nat_env(), denominator_pow(&r))?;
    let together = imp_elim(nat_env(), 
        &imp_elim(nat_env(), &crate::pow::pow_add_at(&two, &il, &dl, &ir, &dr)?, &h1)?,
        &h2,
    )?;
    let pair = symb(SPLIT, vec![l.clone(), r.clone()]);
    let doubled = crate::peano::chain(&[
        crate::peano::mul_comm_at(&factor, &two)?,
        mul_congr(nat_env(), &sym(nat_env(), &succ_lit(nat_env(), 1)?)?, &refl(nat_env(), &factor)?)?,
        succ_mul_ax(&Term::lit(1), &factor)?,
        add_congr(nat_env(), 
            &refl(nat_env(), &factor)?,
            &trans(nat_env(), 
                &crate::peano::mul_comm_at(&Term::lit(1), &factor)?,
                &crate::divmod::mul_one(&factor)?,
            )?,
        )?,
        split_denominator(&env, &l, &r)?,
    ])?;
    let step = pow_congr(nat_env(), 
        &convert(&env, &suc(il + ir), &at(INTERNAL, &pair))?,
        &pow_succ(&together, &doubled)?,
    )?;
    let proof = induction_on(
        &env,
        TREE,
        "tree",
        &denominator_pow(&t),
        &[
            (&[], &base(EMPTY)?),
            (&[], &base(LEAF)?),
            (&["left", "right"], &step),
        ],
    )?;
    Ok((env, proof))
}

/// `forall t : PrefixTree. Le(numerator(t), denominator(t), slack(t))`.
/// The witness is the independent slack fold, never a subtraction.
/// `All` itself is untyped; `induction_on` supplies the finite tree scope.
/// At a split both fractions are added and divided by two. No input list,
/// membership algorithm, real number, logarithm or new kernel rule is used.
pub fn kraft_finite_tree() -> Result<(Env, Thm), Error> {
    let env = kraft_environment()?;
    let (z, o) = (Term::lit(0), Term::lit(1));
    let t = Term::var("tree");
    let (l, r) = (Term::var("left"), Term::var("right"));
    let empty = case_eq(
        &env,
        &symb(EMPTY, vec![]),
        z.clone() + o.clone(),
        o.clone(),
        &zero_add_ax(&o)?,
    )?;
    let leaf = case_eq(
        &env,
        &symb(LEAF, vec![]),
        o.clone() + z,
        o.clone(),
        &crate::peano::add_zero_at(&o)?,
    )?;
    let (dl, dr) = (den(&l), den(&r));
    let (nl, nr, sl, sr) = (num(&l), num(&r), slack(&l), slack(&r));
    let arranged = ring_at([&nl, &sl, &nr, &sr, &dl, &dr])?;
    let doubled = add_congr(nat_env(), 
        &mul_congr(nat_env(), &assume(nat_env(), invariant(&l))?, &refl(nat_env(), &dr)?)?,
        &mul_congr(nat_env(), &assume(nat_env(), invariant(&r))?, &refl(nat_env(), &dl)?)?,
    )?;
    let swapped = add_congr(nat_env(), 
        &refl(nat_env(), &(dl.clone() * dr.clone()))?,
        &crate::peano::mul_comm_at(&dr, &dl)?,
    )?;
    let denominator = split_denominator(&env, &l, &r)?;
    let middle = crate::peano::chain(&[arranged, doubled, swapped, denominator])?;
    let split = case_eq(
        &env,
        &symb(SPLIT, vec![l.clone(), r.clone()]),
        mass(NUM, &l, &r) + mass(SLACK, &l, &r),
        den(&symb(SPLIT, vec![l.clone(), r.clone()])),
        &middle,
    )?;
    let proof = induction_on(
        &env,
        TREE,
        "tree",
        &invariant(&t),
        &[(&[], &empty), (&[], &leaf), (&["left", "right"], &split)],
    )?;
    let mass_balance = all_elim(nat_env(), &proof, &t)?;
    let bound = le_intro(nat_env(), &num(&t), &den(&t), &slack(&t), &mass_balance)?;
    Ok((env, all_intro(nat_env(), "tree", &bound)?))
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

/// `eq : a = b`  |-  `t = t[a := b]`, for a term `t` that contains `a`.
///
/// The two terms are the equation's own sides, so the equation is the only thing
/// besides `t` this needs named.
fn at_eq(env: &Env, t: &Term, eq: &Thm) -> Result<Thm, Error> {
    let start = refl(nat_env(), t)?;
    sym(nat_env(), &subst_eq(nat_env(), env, eq, &start, Side::Left)?)
}

/// An equation between two sums, closed by the prover's normal form and read at
/// the terms a proof has in hand.
fn proved_at(goal: Prop, values: &[&Term]) -> Result<Thm, Error> {
    let mut proof = prove::prove(&goal, prove::Limits::default())?
        .ok_or(Error::Mismatch("Kraft: the rearrangement was not proved"))?
        .theorem;
    for e in values {
        proof = all_elim(nat_env(), &proof, e)?;
    }
    Ok(proof)
}

/// `(x + x) + (y + y) = (x + y) + (x + y)`.
fn regroup_doubles(x: &Term, y: &Term) -> Result<Thm, Error> {
    let [a, b] = ["ra", "rb"].map(Term::var);
    let lhs = (a.clone() + a.clone()) + (b.clone() + b.clone());
    let rhs = (a.clone() + b.clone()) + (a + b);
    let goal = Prop::All(
        "ra".into(),
        Box::new(Prop::All("rb".into(), Box::new(Prop::Eq(lhs, rhs)))),
    );
    proved_at(goal, &[x, y])
}

/// `(a + b) + ((c + d) + (e + f)) = (a + (c + d)) + (b + (e + f))`.
fn regroup_split(
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    e: &Term,
    f: &Term,
) -> Result<Thm, Error> {
    let [p, q, r, s, t, u] = ["sa", "sb", "sc", "sd", "se", "sf"].map(Term::var);
    let lhs = (p.clone() + q.clone()) + ((r.clone() + s.clone()) + (t.clone() + u.clone()));
    let rhs = (p.clone() + (r.clone() + s.clone())) + (q + (t + u));
    let goal = ["sa", "sb", "sc", "sd", "se", "sf"]
        .into_iter()
        .rev()
        .fold(Prop::Eq(lhs, rhs), |acc, name| {
            Prop::All(name.into(), Box::new(acc))
        });
    proved_at(goal, &[a, b, c, d, e, f])
}

/// `2 * k = k + k`: the numeral's own product, unfolded once.
fn two_as_sum(k: &Term) -> Result<Thm, Error> {
    let one = Term::lit(1);
    crate::peano::chain(&[
        mul_congr(nat_env(), &sym(nat_env(), &succ_lit(nat_env(), 1)?)?, &refl(nat_env(), k)?)?,
        succ_mul_ax(&one, k)?,
        add_congr(nat_env(), &refl(nat_env(), k)?, &crate::peano::mul_comm_at(&one, k)?)?,
        add_congr(nat_env(), &refl(nat_env(), k)?, &crate::divmod::mul_one(k)?)?,
    ])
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

/// `depth_diff(depth_zero, d) = depth_zero`: the difference saturates, so
/// subtracting from zero leaves zero whatever the depth.
pub fn kraft_depth_diff_of_zero() -> Result<(Env, Thm), Error> {
    let env = kraft_bound_environment()?;
    let b = Term::var("zb");
    let z = symb(DZ, vec![]);
    let claim = |b: &Term| Prop::Eq(dsub(&z, b), z.clone());
    let base = convert(&env, &dsub(&z, &z), &z)?;
    let step = {
        let p = Term::var("zp");
        crate::peano::chain(&[
            convert(&env, &dsub(&z, &at(DS, &p)), &dsub(&z, &p))?,
            assume(nat_env(), claim(&p))?,
        ])?
    };
    let t = induction_on(
        &env,
        DEPTH,
        "zb",
        &claim(&b),
        &[(&[], &base), (&["zp"], &step)],
    )?;
    Ok((env, t))
}

fn grow_claim(d: &Term, j: &Term) -> Prop {
    Prop::Eq(pow_of(d) + grow(d, j), pow_of(&uadd(d, j)))
}

/// `2^d + grow(d, j) = 2^(d + j)`: the gap fold is what a power has to gain to
/// reach the one `j` steps up. The induction is on `d`, which is the argument
/// `depth_add` recurses on, and the step reads `2 * x` as `x + x` once.
pub fn kraft_two_pow_grows() -> Result<(Env, Thm), Error> {
    let env = kraft_bound_environment()?;
    let (d, j) = (Term::var("gd"), Term::var("gj"));
    let z = symb(DZ, vec![]);
    let one = Term::lit(1);
    let motive = all("gj", grow_claim(&d, &j));
    let base = {
        let m = at(POW2M1, &j);
        let lhs = pow_of(&z) + grow(&z, &j);
        let step = crate::peano::chain(&[
            convert(&env, &lhs, &(one.clone() + m.clone()))?,
            add_congr(nat_env(), &sym(nat_env(), &succ_lit(nat_env(), 0)?)?, &refl(nat_env(), &m)?)?,
            succ_add_ax(&Term::lit(0), &m)?,
            succ_congr(nat_env(), &zero_add_ax(&m)?)?,
            sym(nat_env(), &all_elim(nat_env(), &kraft_two_pow_is_a_successor()?.1, &j)?)?,
            convert(&env, &pow_of(&j), &pow_of(&uadd(&z, &j)))?,
        ])?;
        all_intro(nat_env(), "gj", &step)?
    };
    let next = at(DS, &d);
    let step = {
        let ih = all_elim(nat_env(), &assume(nat_env(), motive.clone())?, &j)?;
        let x = pow_of(&d);
        let g = grow(&d, &j);
        let y = pow_of(&uadd(&d, &j));
        let both = g.clone() + g.clone();
        let body = crate::peano::chain(&[
            convert(
                &env,
                &(pow_of(&next) + grow(&next, &j)),
                &((Term::lit(2) * x.clone()) + both.clone()),
            )?,
            add_congr(nat_env(), &two_as_sum(&x)?, &refl(nat_env(), &both)?)?,
            regroup_doubles(&x, &g)?,
            add_congr(nat_env(), &ih, &ih)?,
            sym(nat_env(), &two_as_sum(&y)?)?,
            convert(&env, &(Term::lit(2) * y), &pow_of(&uadd(&next, &j)))?,
        ])?;
        all_intro(nat_env(), "gj", &body)?
    };
    let t = induction_on(
        &env,
        DEPTH,
        "gd",
        &motive,
        &[(&[], &base), (&["gd"], &step)],
    )?;
    Ok((env, t))
}

fn max_adds_claim(a: &Term, b: &Term) -> Prop {
    Prop::Eq(
        measured(b) + measured(&dsub(a, b)),
        measured(&uadd(a, &dsub(b, a))),
    )
}

/// `measure b + measure (a - b) = measure (a + (b - a))`, which is the larger of
/// two depths written as arithmetic. The induction is on `a`; the step splits the
/// depth in the second position into zero and successor, because `depth_diff`
/// recurses on it and `measure(depth_zero)` is not the successor of anything.
pub fn kraft_max_depth_adds() -> Result<(Env, Thm), Error> {
    let env = kraft_bound_environment()?;
    let (a, b) = (Term::var("ma"), Term::var("mb"));
    let z = symb(DZ, vec![]);
    let diff_zero = kraft_depth_diff_of_zero()?.1;
    let cap_add_zero = kraft_cap_add_zero()?.1;
    let base = {
        let lifted = at_eq(&env, &measured(&dsub(&z, &b)), &all_elim(nat_env(), &diff_zero, &b)?)?;
        let step = crate::peano::chain(&[
            add_congr(nat_env(), &refl(nat_env(), &measured(&b))?, &lifted)?,
            convert(
                &env,
                &(measured(&b) + measured(&z)),
                &(measured(&b) + Term::lit(0)),
            )?,
            crate::peano::add_zero_at(&measured(&b))?,
            convert(&env, &measured(&b), &measured(&uadd(&z, &dsub(&b, &z))))?,
        ])?;
        all_intro(nat_env(), "mb", &step)?
    };
    let next = at(DS, &a);
    let step = {
        let motive = max_adds_claim(&next, &b);
        let zero_case = {
            let sm = suc(measured(&a));
            let left = measured(&z) + measured(&dsub(&next, &z));
            let opened = at_eq(
                &env,
                &uadd(&next, &z),
                &sym(nat_env(), &all_elim(nat_env(), &diff_zero, &next)?)?,
            )?;
            let lifted = at_eq(&env, &measured(&uadd(&next, &z)), &opened)?;
            let cap_zero = cap_succ_congr(&uadd(&a, &z), &all_elim(nat_env(), &cap_add_zero, &a)?)?;
            let closed = crate::peano::chain(&[
                convert(
                    &env,
                    &measured(&uadd(&next, &z)),
                    &measured(&at(DS, &uadd(&a, &z))),
                )?,
                at_eq(&env, &measured(&at(DS, &uadd(&a, &z))), &cap_zero)?,
                convert(&env, &measured(&next), &sm.clone())?,
            ])?;
            crate::peano::chain(&[
                convert(&env, &left, &(Term::lit(0) + sm.clone()))?,
                zero_add_ax(&sm)?,
                sym(nat_env(), &closed)?,
                lifted,
            ])?
        };
        let succ_case = {
            let r = Term::var("zr");
            let ih = all_elim(nat_env(), &assume(nat_env(), all("mb", max_adds_claim(&a, &b)))?, &r)?;
            let mr = measured(&r);
            let tail = measured(&dsub(&a, &r));
            let target = measured(&uadd(&a, &dsub(&r, &a)));
            let body = crate::peano::chain(&[
                convert(
                    &env,
                    &(measured(&at(DS, &r)) + measured(&dsub(&next, &at(DS, &r)))),
                    &(suc(mr.clone()) + tail.clone()),
                )?,
                succ_add_ax(&mr, &tail)?,
                succ_congr(nat_env(), &ih)?,
                convert(
                    &env,
                    &suc(target),
                    &measured(&uadd(&next, &dsub(&at(DS, &r), &next))),
                )?,
            ])?;
            let carried = assume(nat_env(), max_adds_claim(&next, &r))?;
            and_elim_right(nat_env(), &and_intro(nat_env(), &carried, &body)?)?
        };
        induction_on(
            &env,
            DEPTH,
            "mb",
            &motive,
            &[(&[], &zero_case), (&["zr"], &succ_case)],
        )?
    };
    let t = induction_on(
        &env,
        DEPTH,
        "ma",
        &all("mb", max_adds_claim(&a, &b)),
        &[(&[], &base), (&["ma"], &step)],
    )?;
    Ok((env, t))
}

/// `depth_two_pow` is a function of the measure alone: two depths with the same
/// measure have the same power. It follows from `2^(measure k) = depth_two_pow k`
/// and the uniqueness of a power in its value.
pub fn kraft_two_pow_respects_the_measure() -> Result<(Env, Thm), Error> {
    let env = kraft_bound_environment()?;
    let (a, b) = (Term::var("pa"), Term::var("pb"));
    let same = Prop::Eq(measured(&a), measured(&b));
    let h = assume(nat_env(), same.clone())?;
    let bridge = kraft_two_pow_is_a_pow_of_the_measure()?.1;
    let at_a = all_elim(nat_env(), &bridge, &a)?;
    let at_b = all_elim(nat_env(), &bridge, &b)?;
    let moved = pow_congr(nat_env(), &h, &at_a)?;
    let unique = crate::pow::pow_unique(&Term::lit(2))?;
    let read = all_elim(nat_env(), 
        &all_elim(nat_env(), &all_elim(nat_env(), &unique, &measured(&b))?, &pow_of(&a))?,
        &pow_of(&b),
    )?;
    let body = imp_elim(nat_env(), &imp_elim(nat_env(), &read, &moved)?, &at_b)?;
    Ok((
        env,
        all_intro(nat_env(), "pa", &all_intro(nat_env(), "pb", &imp_intro(nat_env(), &same, &body)?)?)?,
    ))
}

fn sharp_claim(t: &Term) -> Prop {
    Prop::Eq(count(&depths(t)) + gap(t), pow_of(&deepest(t)))
}

/// `count (leaf_depths t) <= 2^L` where `L` is the depth of the deepest leaf: a
/// tree whose deepest codeword has length `L` has at most `2^L` codewords.
///
/// The witness is `kraft_leaf_gap`, the fold that carries `2^L - n` down the
/// tree: a leaf adds one codeword and no power, an empty branch adds one unit of
/// power and no codeword, and a split doubles the power while each side's gap
/// carries what its own depth leaves over. No subtraction, no logarithm, no real
/// number, and no new kernel rule.
pub fn kraft_sharp_leaf_bound() -> Result<(Env, Thm), Error> {
    let env = kraft_bound_environment()?;
    let t = Term::var("tree");
    let (l, r) = (Term::var("left"), Term::var("right"));
    let (zero, one) = (Term::lit(0), Term::lit(1));
    let empty = {
        let tree = symb(EMPTY, vec![]);
        crate::peano::chain(&[
            convert(
                &env,
                &(count(&depths(&tree)) + gap(&tree)),
                &(zero.clone() + one.clone()),
            )?,
            zero_add_ax(&one)?,
            convert(&env, &one, &pow_of(&deepest(&tree)))?,
        ])?
    };
    let leaf = {
        let tree = symb(LEAF, vec![]);
        let opened = suc(zero.clone());
        crate::peano::chain(&[
            convert(
                &env,
                &(count(&depths(&tree)) + gap(&tree)),
                &(opened.clone() + zero.clone()),
            )?,
            crate::peano::add_zero_at(&opened)?,
            succ_lit(nat_env(), 0)?,
            convert(&env, &one, &pow_of(&deepest(&tree)))?,
        ])?
    };
    let split_tree = symb(SPLIT, vec![l.clone(), r.clone()]);
    let (dl, dr) = (depths(&l), depths(&r));
    let (nl, nr) = (count(&dl), count(&dr));
    let (gl, gr) = (gap(&l), gap(&r));
    let (left_depth, right_depth) = (deepest(&l), deepest(&r));
    let to_left = dsub(&right_depth, &left_depth);
    let to_right = dsub(&left_depth, &right_depth);
    let cap = uadd(&left_depth, &to_left);
    let (pl, pr) = (
        grow(&left_depth, &to_left),
        grow(&right_depth, &to_right),
    );
    let ih_l = assume(nat_env(), sharp_claim(&l))?;
    let ih_r = assume(nat_env(), sharp_claim(&r))?;
    let counted = {
        let shifted = add_congr(nat_env(), 
            &all_elim(nat_env(), &kraft_count_shift()?.1, &dl)?,
            &all_elim(nat_env(), &kraft_count_shift()?.1, &dr)?,
        )?;
        crate::peano::chain(&[
            convert(
                &env,
                &count(&depths(&split_tree)),
                &count(&append_depths(&at(SHIFT, &dl), &at(SHIFT, &dr))),
            )?,
            all_elim(nat_env(), 
                &all_elim(nat_env(), &kraft_count_append()?.1, &at(SHIFT, &dr))?,
                &at(SHIFT, &dl),
            )?,
            shifted,
        ])?
    };
    let half_l = crate::peano::chain(&[
        sym(nat_env(), &crate::peano::add_assoc_at(&nl, &gl, &pl)?)?,
        add_congr(nat_env(), &ih_l, &refl(nat_env(), &pl)?)?,
        all_elim(nat_env(), 
            &all_elim(nat_env(), &kraft_two_pow_grows()?.1, &left_depth)?,
            &to_left,
        )?,
    ])?;
    let half_r = {
        let same = crate::peano::chain(&[
            all_elim(nat_env(), 
                &all_elim(nat_env(), &kraft_cap_measure_adds()?.1, &to_right)?,
                &right_depth,
            )?,
            all_elim(nat_env(), 
                &all_elim(nat_env(), &kraft_max_depth_adds()?.1, &left_depth)?,
                &right_depth,
            )?,
        ])?;
        let respected = all_elim(nat_env(), 
            &all_elim(nat_env(), 
                &kraft_two_pow_respects_the_measure()?.1,
                &uadd(&right_depth, &to_right),
            )?,
            &cap,
        )?;
        crate::peano::chain(&[
            sym(nat_env(), &crate::peano::add_assoc_at(&nr, &gr, &pr)?)?,
            add_congr(nat_env(), &ih_r, &refl(nat_env(), &pr)?)?,
            all_elim(nat_env(), 
                &all_elim(nat_env(), &kraft_two_pow_grows()?.1, &right_depth)?,
                &to_right,
            )?,
            imp_elim(nat_env(), &respected, &same)?,
        ])?
    };
    let doubled = crate::peano::chain(&[
        sym(nat_env(), &two_as_sum(&pow_of(&cap))?)?,
        convert(
            &env,
            &(Term::lit(2) * pow_of(&cap)),
            &pow_of(&deepest(&split_tree)),
        )?,
    ])?;
    let unfolded = (nl.clone() + nr.clone()) + ((gl.clone() + pl.clone()) + (gr.clone() + pr.clone()));
    let split = crate::peano::chain(&[
        add_congr(nat_env(), &counted, &refl(nat_env(), &gap(&split_tree))?)?,
        convert(&env, &((nl.clone() + nr.clone()) + gap(&split_tree)), &unfolded)?,
        regroup_split(&nl, &nr, &gl, &pl, &gr, &pr)?,
        add_congr(nat_env(), &half_l, &half_r)?,
        doubled,
    ])?;
    let proof = induction_on(
        &env,
        TREE,
        "tree",
        &sharp_claim(&t),
        &[(&[], &empty), (&[], &leaf), (&["left", "right"], &split)],
    )?;
    let at_tree = all_elim(nat_env(), &proof, &t)?;
    let bound = le_intro(nat_env(), 
        &count(&depths(&t)),
        &pow_of(&deepest(&t)),
        &gap(&t),
        &at_tree,
    )?;
    Ok((env, all_intro(nat_env(), "tree", &bound)?))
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

/// The theorems this module proves, in the order they are built.
///
/// the Kraft inequality, from the depth bookkeeping to the finite tree. This list did not exist until 15 December 2026: the
/// module proved its theorems and no index saw them, so every count the tree
/// quoted was short of it.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("kraft_finite_tree", kraft_finite_tree()?.1),
        ("kraft_leaves_le_two_to_the_cap", kraft_leaves_le_two_to_the_cap()?.1),
        ("kraft_two_pow_respects_the_measure", kraft_two_pow_respects_the_measure()?.1),
    ])
}
