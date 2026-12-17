//! Division with remainder, from `divmod_intro`: the quotient, the remainder
//! and the room the remainder leaves under the divisor are all written down and
//! checked. Nothing here computes a division; every theorem takes the division
//! as a hypothesis and says what follows from it.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::*;
use crate::order::*;
use crate::peano::*;
use crate::total::zero_or_succ_all;

/// `DivMod(a, k, q, r, w)`: `a = q*k + r` together with `S(r) + w = k`.
///
/// A definition and not a rule of the kernel: division with remainder is the
/// conjunction of its two equations, and `divmod_intro`, `divmod_eq` and
/// `divmod_lt` below are `and_intro` and the two eliminations. The five
/// arguments stay in the same order, so a statement written against the old
/// relation reads the same way - `show` printed it as the conjunction already.
pub fn divmod(a: &Term, k: &Term, q: &Term, r: &Term, w: &Term) -> Prop {
    Prop::And(
        Box::new(Prop::Eq(a.clone(), (q.clone() * k.clone()) + r.clone())),
        Box::new(Prop::Eq(Term::Succ(Box::new(r.clone())) + w.clone(), k.clone())),
    )
}

/// The five arguments of a division, if the proposition is that conjunction.
///
/// The relation is a definition now, so a reader that used to match the kernel's
/// variant has to recognise its shape instead. This is the one place that does,
/// and the two printers use it so a statement about a division still reads as a
/// division and not as a conjunction of two equations.
pub fn unpack(p: &Prop) -> Option<(Term, Term, Term, Term, Term)> {
    let Prop::And(eq, lt) = p else {
        return None;
    };
    let Prop::Eq(a, rhs) = &**eq else {
        return None;
    };
    let Term::add(qk, r) = rhs else {
        return None;
    };
    let Term::mul(q, k) = &**qk else {
        return None;
    };
    let Prop::Eq(lt_lhs, lt_rhs) = &**lt else {
        return None;
    };
    let Term::add(sr, w) = lt_lhs else {
        return None;
    };
    if *lt_rhs != **k {
        return None;
    }
    let Term::Succ(inner) = &**sr else {
        return None;
    };
    if inner != r {
        return None;
    }
    Some((
        a.clone(),
        (**k).clone(),
        (**q).clone(),
        (**r).clone(),
        (**w).clone(),
    ))
}




fn parts(t: &Thm) -> Result<(Term, Term, Term, Term, Term), Error> {
    unpack(t.concl()).ok_or(Error::Shape("expected a division with remainder"))
}





/// `exists x. body` read as `(x, body[x := witness])`: the binder's name and the
/// body at the name the caller opens it at.
fn open_one(p: &Prop, witness: &Term) -> Result<(String, Prop), Error> {
    match p {
        Prop::Exists(name, body) => Ok((name.clone(), subst(body, name, witness)?)),
        _ => Err(Error::Shape("open_one: not an existential")),
    }
}














/// `pictures * (w*h + 2*(qw + rw)*(qh + rh)) <= budget`  |-
/// `pictures * (w*h) <= budget`, where `DivMod(w, 2, qw, rw, _)` and
/// `DivMod(h, 2, qh, rh, _)` are the two divisions the caller holds.
///
/// This is the shape of a decoder's guard. `qw + rw` is `ceil(w/2)` exactly,
/// with no case split: `w = 2*qw + rw` and `rw` is zero or one, so
/// `(w + rw) / 2 = qw + rw`. The guard measures a whole yuv420p picture as
/// `w*h + 2*ceil(w/2)*ceil(h/2)`, so a budget that holds every picture holds
/// every picture's luma plane too, which is the part an allocation is sized
/// from.
/// The picture the lemma is stated over: its width and height, the quotients and
/// remainders the two macroblock counts leave, and how many pictures the budget
/// covers. The guard is not in here: it is the theorem those numbers are
/// measured against, and it is proved rather than stated.
#[derive(Clone, Copy)]
pub struct Picture<'a> {
    pub w: &'a Term,
    pub h: &'a Term,
    pub qw: &'a Term,
    pub rw: &'a Term,
    pub qh: &'a Term,
    pub rh: &'a Term,
    pub pictures: &'a Term,
}


/// `x * 1 = x`.
pub const MUL_ONE_SCRIPT: &str =
    "script 1\ngoal: forall x. (x * 1) = x\nsteps:\n  intros\n  identity\n";





/// `exists q r w. DivMod(a, k, q, r, w)`, the statement a total division makes.
fn total_at(a: &Term, k: &Term) -> Prop {
    let dm = crate::divmod::divmod(&a.clone(), &k.clone(), &Term::var("q"), &Term::var("r"), &Term::var("w"));
    Prop::Exists(
        "w".to_string(),
        Box::new(Prop::Exists(
            "r".to_string(),
            Box::new(Prop::Exists("q".to_string(), Box::new(dm))),
        )),
    )
}




/// The body of [`nearest_division`], as a proposition: the quotient is `q`, the
/// distance is `d`, and `2d + v` is the divisor.
fn nearest_body(a: &Term, k: &Term, q: &Term, d: &Term, v: &Term, two: &Term) -> Prop {
    Prop::And(
        Box::new(Prop::Or(
            Box::new(Prop::Eq(
                a.clone() + d.clone(),
                Term::Succ(Box::new(q.clone())) * k.clone(),
            )),
            Box::new(Prop::Eq(q.clone() * k.clone() + d.clone(), a.clone())),
        )),
        Box::new(Prop::Eq(two.clone() * d.clone() + v.clone(), k.clone())),
    )
}


/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about division";


// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, test, theorem};
use crate::recorder::nat_env;

// ---------------------------------------------------------------------------
// The cells of the `divmod` row: this is the module that defines division with remainder.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `divmod` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "divmod",
    column: "commutative",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "`DivMod(a, k, q, r, w)` is a 5-ary relation whose two naturals have different roles, dividend and divisor; swapping them is a different division, not the same law",
}

cell! {
    row: "divmod",
    column: "associative",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "there is no nested division to associate: the relation fixes one divisor",
}

cell! {
    row: "divmod",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "divmod",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "divmod",
    column: "identity",
    state: "proved",
    evidence: [theorem("divmod_identity", "divmod.rs", 784, "8a961b7832fdd3d8"), test("crates/burhan/tests/proofs.rs::dividing_by_one_keeps_the_number"), test("crates/burhan/tests/bounds.rs::dpb_the_long_term_index_is_carried_whole_by_the_i32_it_is_stored_in")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "divmod",
    column: "cancellation",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "cancellation presupposes a function from (a, k) to a quotient; `DivMod` is a relation, so there is no `a/k` to cancel on",
}

cell! {
    row: "divmod",
    column: "monotone",
    state: "proved",
    evidence: [theorem("remainder_le_divisor", "divmod.rs", 289, "8745c7f47e798a34"), theorem("quotient_le_dividend", "divmod.rs", 304, "88f08217cb1916b3"), theorem("divmod_bounds", "bounds.rs", 204, "a6c200d2cf4aa733"), test("crates/burhan/tests/bounds.rs::division_bounds_both_outputs_from_the_division_alone")],
    risk: "-",
    shape: "-",
    note: "the remainder stays below the divisor; the quotient and its product with the divisor stay at most the dividend",
}

cell! {
    row: "divmod",
    column: "total",
    state: "proved",
    evidence: [theorem("divmod_total", "divmod.rs", 1014, "08da5a558cacef16"), test("crates/burhan/tests/proofs.rs::division_is_total")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "divmod",
    column: "distinct",
    state: "proved",
    evidence: [theorem("remainder_under_two", "divmod.rs", 366, "7b58de2c31131a7a")],
    risk: "-",
    shape: "-",
    note: "the divisor is the literal 2; there is no lemma for a general divisor",
}

cell! {
    row: "divmod",
    column: "injective",
    state: "proved",
    evidence: [theorem("divmod_unique", "divmod.rs", 636, "f3e6b42001645803"), theorem("euclidean_division", "divmod.rs", 666, "d89fa866aafcb4dd")],
    risk: "-",
    shape: "-",
    note: "the relation is functional without being a function: two pairs that carry the same dividend at the same divisor have the same quotient and the same remainder",
}

cell! {
    row: "divmod",
    column: "transport",
    state: "proved",
    evidence: [theorem("divmod_congr_left", "divmod.rs", 323, "f8e667ea199ea080"), theorem("divmod_congr_divisor", "divmod.rs", 342, "65a37006459a9548"), test("crates/burhan/tests/proofs.rs::a_dividend_that_changed_by_an_equation_keeps_its_division")],
    risk: "-",
    shape: "-",
    note: "the dividend's transport and the divisor's, both derived from `divmod_intro` and the two equations a division carries; `Ceil` still has none, and it cannot have one from a `Ceil` theorem alone because the theorem does not carry the `S(e) = k` premise `ceil_intro` checks",
}

/// Every theorem this module states as a script, run through the kernel.
///
/// The script is the proof now: the statement is in the script's goal and the
/// proof is its steps, so a theorem here is the result of walking one. A script
/// that does not run stops the caller with the runner's own message instead of
/// leaving its row out of the catalogue - a name with no theorem behind it is
/// the shape the index exists to refuse.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let env = crate::kernel::Env::nat();
    let mut out = Vec::new();
    for (name, script) in [
        ("mul_one", MUL_ONE_SCRIPT),
    ] {
        let theorem = crate::kernel::run_script(&env, script).map_err(Error::Refused)?;
        out.push((name, theorem));
    }
    Ok(out)
}


#[cfg(test)]
mod nearest_tests {
    use super::*;

    #[test]
    fn the_quotient_can_be_rounded_to_the_nearer_integer() {
        let t = nearest_division().expect("the nearest division builds");
        assert!(t.hyps().is_empty(), "the nearest division carries no hypothesis");
        let (m, a, q, d, v) = (
            Term::var("m"), Term::var("a"), Term::var("q"), Term::var("d"), Term::var("v"),
        );
        let k = Term::Succ(Box::new(m.clone()));
        let mut expected = nearest_body(&a, &k, &q, &d, &v, &Term::lit(2));
        for name in ["v", "d", "q"] {
            expected = Prop::Exists(name.into(), Box::new(expected));
        }
        for name in ["a", "m"] {
            expected = Prop::All(name.into(), Box::new(expected));
        }
        assert_eq!(t.concl(), &expected);
        println!("nearest_division steps={} hyps={}", t.steps(), t.hyps().len());
        println!("nearest_division {}", crate::peano::show(t.concl()));
    }
}
