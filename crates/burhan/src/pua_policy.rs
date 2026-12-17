//! A two-code minimum under the PDF policy, over natural numbers. This is not
//! a theorem about a Rust implementation or an endorsement of the policy.

use crate::recorder::nat_env;
use crate::{
    kernel::{Error, Term, Prop, Thm},
    recorder::*,
};

const PUA: [(u128, u128); 3] = [(0xE000, 0xF8FF), (0xF0000, 0xFFFFD), (0x100000, 0x10FFFD)];

fn and(a: Prop, b: Prop) -> Prop {
    Prop::And(Box::new(a), Box::new(b))
}
fn or(a: Prop, b: Prop) -> Prop {
    Prop::Or(Box::new(a), Box::new(b))
}
fn imp(a: Prop, b: Prop) -> Prop {
    Prop::Imp(Box::new(a), Box::new(b))
}
fn not(a: Prop) -> Prop {
    imp(a, Prop::False)
}
fn eq(a: &Term, b: &Term) -> Prop {
    Prop::Eq(a.clone(), b.clone())
}
fn le_body(a: &Term, b: &Term) -> Prop {
    eq(&(a.clone() + Term::var("k")), b)
}
fn le(a: &Term, b: &Term) -> Prop {
    Prop::Exists("k".into(), Box::new(le_body(a, b)))
}
fn interval(x: &Term, (lo, hi): (u128, u128)) -> Prop {
    and(le(&Term::lit(lo), x), le(x, &Term::lit(hi)))
}
fn is_pua(x: &Term) -> Prop {
    or(
        interval(x, PUA[0]),
        or(interval(x, PUA[1]), interval(x, PUA[2])),
    )
}

// Non-strict lexicographic order: the flag must be <= the other flag. If
// the flags also compare in reverse (so they agree), compare the code values.
fn key_le(a: &Term, b: &Term) -> Prop {
    and(
        imp(is_pua(a), is_pua(b)),
        imp(imp(is_pua(b), is_pua(a)), le(a, b)),
    )
}

fn minimum(a: &Term, b: &Term, z: &Term) -> Prop {
    and(or(eq(z, a), eq(z, b)), and(key_le(z, a), key_le(z, b)))
}

fn branch(p: &Prop, f: impl FnOnce(&Thm) -> Result<Thm, Error>) -> Result<Thm, Error> {
    let h = assume(nat_env(), p.clone())?;
    let t = f(&h)?;
    let carried = if t.hyps().contains(p) {
        t
    } else {
        and_elim_right(nat_env(), &and_intro(nat_env(), &h, &t)?)?
    };
    imp_intro(nat_env(), p, &carried)
}

fn split(
    t: &Thm,
    l: impl FnOnce(&Thm) -> Result<Thm, Error>,
    r: impl FnOnce(&Thm) -> Result<Thm, Error>,
) -> Result<Thm, Error> {
    let Prop::Or(p, q) = t.concl() else {
        return Err(Error::Shape("policy split needs a disjunction"));
    };
    or_elim(nat_env(), t, &branch(p, l)?, &branch(q, r)?)
}

fn open(t: &Thm, fresh: &str, f: impl FnOnce(&Thm) -> Result<Thm, Error>) -> Result<Thm, Error> {
    let Prop::Exists(n, p) = t.concl() else {
        return Err(Error::Shape("policy open needs a witness"));
    };
    let p = subst(p, n, &Term::var(fresh))?;
    let hyp = assume(nat_env(), p.clone())?;
    let body = f(&hyp)?;
    let carried = if body.hyps().contains(&p) {
        body
    } else {
        and_elim_right(nat_env(), &and_intro(nat_env(), &hyp, &body)?)?
    };
    exists_elim(nat_env(), t, fresh, &carried)
}

fn total(a: &Term, b: &Term) -> Result<Thm, Error> {
    all_elim(nat_env(), &all_elim(nat_env(), &crate::total::le_total()?, a)?, b)
}

fn le_refl(a: &Term) -> Result<Thm, Error> {
    exists_intro(nat_env(), 
        &le_body(a, a),
        "k",
        &Term::lit(0),
        &crate::peano::add_zero_at(a)?,
    )
}

fn le_decidable(a: &Term, b: &Term) -> Result<Thm, Error> {
    let p = le(a, b);
    let n = not(p.clone());
    split(
        &total(a, b)?,
        |ab| or_intro_left(nat_env(), ab, &n),
        |ba| {
            open(ba, "__gap", |back| {
                let gap = Term::var("__gap");
                let cases = all_elim(nat_env(), &crate::total::zero_or_succ_all()?, &gap)?;
                split(
                    &cases,
                    |zero| {
                        let b_is_a = trans(nat_env(), 
                            &sym(nat_env(), &crate::peano::add_zero_at(b)?)?,
                            &trans(nat_env(), &add_congr(nat_env(), &refl(nat_env(), b)?, &sym(nat_env(), zero)?)?, back)?,
                        )?;
                        let ab = trans(nat_env(), &crate::peano::add_zero_at(a)?, &sym(nat_env(), &b_is_a)?)?;
                        or_intro_left(nat_env(), &exists_intro(nat_env(), &le_body(a, b), "k", &Term::lit(0), &ab)?, &n)
                    },
                    |succ| {
                        open(succ, "__pred", |is_succ| {
                            let pred = Term::var("__pred");
                            let s = Term::Succ(Box::new(pred.clone()));
                            let positive_back =
                                trans(nat_env(), &add_congr(nat_env(), &refl(nat_env(), b)?, &sym(nat_env(), is_succ)?)?, back)?;
                            let cannot = branch(&p, |ab| {
                                open(ab, "__forward", |forward| {
                                    let f = Term::var("__forward");
                                    let composed =
                                        trans(nat_env(), &add_congr(nat_env(), forward, &refl(nat_env(), &s)?)?, &positive_back)?;
                                    let assoc = sym(nat_env(), &crate::peano::add_assoc_at(a, &f, &s)?)?;
                                    let gap_succ = sym(nat_env(), &crate::peano::add_succ_at(&f, &pred)?)?;
                                    let eq = trans(nat_env(), 
                                        &add_congr(nat_env(), &refl(nat_env(), a)?, &gap_succ)?,
                                        &trans(nat_env(), &assoc, &composed)?,
                                    )?;
                                    let no_self = all_elim(nat_env(), 
                                        &all_elim(nat_env(), &crate::peano::no_self_successor()?, a)?,
                                        &(f + pred),
                                    )?;
                                    imp_elim(nat_env(), &no_self, &eq)
                                })
                            })?;
                            or_intro_right(nat_env(), &p, &cannot)
                        })
                    },
                )
            })
        },
    )
}

fn decide_and(a: &Thm, b: &Thm, p: &Prop, q: &Prop) -> Result<Thm, Error> {
    let both = and(p.clone(), q.clone());
    split(
        a,
        |hp| {
            split(
                b,
                |hq| or_intro_left(nat_env(), &and_intro(nat_env(), hp, hq)?, &not(both.clone())),
                |nq| {
                    let n = branch(&both, |h| imp_elim(nat_env(), nq, &and_elim_right(nat_env(), h)?))?;
                    or_intro_right(nat_env(), &both, &n)
                },
            )
        },
        |np| {
            let n = branch(&both, |h| imp_elim(nat_env(), np, &and_elim_left(nat_env(), h)?))?;
            or_intro_right(nat_env(), &both, &n)
        },
    )
}

fn decide_or(a: &Thm, b: &Thm, p: &Prop, q: &Prop) -> Result<Thm, Error> {
    let either = or(p.clone(), q.clone());
    split(
        a,
        |hp| or_intro_left(nat_env(), &or_intro_left(nat_env(), hp, q)?, &not(either.clone())),
        |np| {
            split(
                b,
                |hq| or_intro_left(nat_env(), &or_intro_right(nat_env(), p, hq)?, &not(either.clone())),
                |nq| {
                    let n = branch(&either, |h| {
                        split(h, |hp| imp_elim(nat_env(), np, hp), |hq| imp_elim(nat_env(), nq, hq))
                    })?;
                    or_intro_right(nat_env(), &either, &n)
                },
            )
        },
    )
}

fn pua_decidable(x: &Term) -> Result<Thm, Error> {
    let mut cases = Vec::new();
    for (l, h) in PUA {
        let (l, h) = (Term::lit(l), Term::lit(h));
        cases.push(decide_and(
            &le_decidable(&l, x)?,
            &le_decidable(x, &h)?,
            &le(&l, x),
            &le(x, &h),
        )?);
    }
    let (a, b, c) = (
        interval(x, PUA[0]),
        interval(x, PUA[1]),
        interval(x, PUA[2]),
    );
    decide_or(
        &cases[0],
        &decide_or(&cases[1], &cases[2], &b, &c)?,
        &a,
        &or(b, c),
    )
}

fn and_elim_both(t: &Thm) -> Result<(Thm, Thm), Error> {
    Ok((and_elim_left(nat_env(), t)?, and_elim_right(nat_env(), t)?))
}

fn same_or_better(
    a: &Term,
    b: &Term,
    pa: &Thm,
    pb: &Thm,
    a_private: bool,
    b_private: bool,
    numeric: Option<&Thm>,
) -> Result<Thm, Error> {
    let p = is_pua(a);
    let q = is_pua(b);
    let forward = branch(&p, |h| {
        if b_private {
            Ok(pb.clone())
        } else {
            false_elim(nat_env(), &imp_elim(nat_env(), pa, h)?, &q)
        }
    })?;
    let reverse = imp(q.clone(), p.clone());
    let tie = branch(&reverse, |r| {
        if a_private == b_private {
            numeric
                .cloned()
                .ok_or(Error::Shape("policy tie needs a numeric comparison"))
        } else {
            // In the mixed case p is false and q is true. The reverse flag
            // comparison contradicts those facts, so no numeric premise is needed.
            false_elim(nat_env(), &imp_elim(nat_env(), pa, &imp_elim(nat_env(), r, pb)?)?, &le(a, b))
        }
    })?;
    and_intro(nat_env(), &forward, &tie)
}

/// The two codes and what is known about each of them, so the one function that
/// picks between them takes a shape rather than eight arguments in an order
/// nobody can read at the call site.
struct Candidates<'a> {
    a: &'a Term,
    b: &'a Term,
    pa: &'a Thm,
    pb: &'a Thm,
    a_private: bool,
    b_private: bool,
    cmp: Option<&'a Thm>,
}

fn choose(c: Candidates<'_>, pick_a: bool) -> Result<Thm, Error> {
    let Candidates { a, b, pa, pb, a_private: ap, b_private: bp, cmp } = c;
    let z = Term::var("winner");
    let body = minimum(a, b, &z);
    let (x, y, px, py, xp, yp) = if pick_a {
        (a, b, pa, pb, ap, bp)
    } else {
        (b, a, pb, pa, bp, ap)
    };
    let member = if pick_a {
        or_intro_left(nat_env(), &refl(nat_env(), x)?, &eq(x, y))?
    } else {
        or_intro_right(nat_env(), &eq(x, y), &refl(nat_env(), x)?)?
    };
    let self_key = same_or_better(x, x, px, px, xp, xp, Some(&le_refl(x)?))?;
    let other_key = same_or_better(x, y, px, py, xp, yp, cmp)?;
    let pair = if pick_a {
        and_intro(nat_env(), &self_key, &other_key)?
    } else {
        and_intro(nat_env(), &other_key, &self_key)?
    };
    exists_intro(nat_env(), &body, "winner", x, &and_intro(nat_env(), &member, &pair)?)
}

fn prove_existence(a: &Term, b: &Term) -> Result<Thm, Error> {
    let da = pua_decidable(a)?;
    let db = pua_decidable(b)?;
    let same = |pa: &Thm, pb: &Thm, private| {
        split(
            &total(a, b)?,
            |ab| choose(Candidates { a, b, pa, pb, a_private: private, b_private: private, cmp: Some(ab) }, true),
            |ba| choose(Candidates { a, b, pa, pb, a_private: private, b_private: private, cmp: Some(ba) }, false),
        )
    };
    split(
        &da,
        |pa| {
            split(
                &db,
                |pb| same(pa, pb, true),
                |nb| choose(Candidates { a, b, pa, pb: nb, a_private: true, b_private: false, cmp: None }, false),
            )
        },
        |na| {
            split(
                &db,
                |pb| choose(Candidates { a, b, pa: na, pb, a_private: false, b_private: true, cmp: None }, true),
                |nb| same(na, nb, false),
            )
        },
    )
}

fn reciprocal_keys_equal(a: &Term, ab: &Thm, ba: &Thm) -> Result<Thm, Error> {
    let (ab_flag, ab_tie) = and_elim_both(ab)?;
    let (ba_flag, ba_tie) = and_elim_both(ba)?;
    let ab_num = imp_elim(nat_env(), &ab_tie, &ba_flag)?;
    let ba_num = imp_elim(nat_env(), &ba_tie, &ab_flag)?;
    open(&ab_num, "__f", |af| {
        open(&ba_num, "__g", |bg| {
            let f = Term::var("__f");
            let g = Term::var("__g");
            let sum = f.clone() + g.clone();
            let back = trans(nat_env(), &add_congr(nat_env(), af, &refl(nat_env(), &g)?)?, bg)?;
            let a_sum = trans(nat_env(), &sym(nat_env(), &crate::peano::add_assoc_at(a, &f, &g)?)?, &back)?;
            let same = trans(nat_env(), 
                &trans(nat_env(), &crate::peano::add_comm_at(&sum, a)?, &a_sum)?,
                &sym(nat_env(), &zero_add_ax(a)?)?,
            )?;
            let zero = Term::lit(0);
            let sum_zero = imp_elim(nat_env(), &crate::peano::add_cancel_at(&sum, &zero, a)?, &same)?;
            let f_zero = imp_elim(nat_env(), &crate::peano::zero_sum_at(&f, &g)?, &sum_zero)?;
            trans(nat_env(), 
                &trans(nat_env(), 
                    &sym(nat_env(), &crate::peano::add_zero_at(a)?)?,
                    &add_congr(nat_env(), &refl(nat_env(), a)?, &sym(nat_env(), &f_zero)?)?,
                )?,
                af,
            )
        })
    })
}

fn prove_swap(a: &Term, b: &Term, x: &Term, y: &Term) -> Result<Thm, Error> {
    let ax = minimum(a, b, x);
    let by = minimum(b, a, y);
    branch(&ax, |hx| {
        branch(&by, |hy| {
            let (mx, kx) = and_elim_both(hx)?;
            let (my, ky) = and_elim_both(hy)?;
            // For either member picked by the other order, specialize the matching
            // bound to that member. Equivalently, transport along its membership.
            let transport = |t: &Thm, equality: &Thm, from: &Term, to: &Term| {
                // The core has no general substitution of equals in propositions.
                // See transport_key below for the arithmetic expansion of this step.
                transport_key(t, equality, from, to)
            };
            let xy = split(
                &my,
                |yb| transport(&and_elim_right(nat_env(), &kx)?, yb, x, y),
                |ya| transport(&and_elim_left(nat_env(), &kx)?, ya, x, y),
            )?;
            let yx = split(
                &mx,
                |xa| transport(&and_elim_right(nat_env(), &ky)?, xa, y, x),
                |xb| transport(&and_elim_left(nat_env(), &ky)?, xb, y, x),
            )?;
            reciprocal_keys_equal(x, &xy, &yx)
        })
    })
}

// Rewrite the right-hand value of a key bound along `to = old`.
fn transport_key(t: &Thm, equal: &Thm, from: &Term, to: &Term) -> Result<Thm, Error> {
    let Prop::Eq(left, old) = equal.concl() else {
        return Err(Error::Shape("policy transport needs equality"));
    };
    if left != to || t.concl() != &key_le(from, old) {
        return Err(Error::Mismatch("policy transport endpoints"));
    }
    let (flag, tie) = and_elim_both(t)?;
    let pf = is_pua(from);
    let pt = is_pua(to);
    let flag_to = branch(&pf, |hf| transport_pua(&imp_elim(nat_env(), &flag, hf)?, equal))?;
    let tie_to = branch(&imp(pt.clone(), pf.clone()), |reverse| {
        let reverse_old = branch(&is_pua(old), |ho| {
            imp_elim(nat_env(), reverse, &transport_pua(ho, equal)?)
        })?;
        move_le_right(&imp_elim(nat_env(), &tie, &reverse_old)?, from, to, equal)
    })?;
    and_intro(nat_env(), &flag_to, &tie_to)
}

fn move_le_right(t: &Thm, a: &Term, to: &Term, equal: &Thm) -> Result<Thm, Error> {
    open(t, "__move_r", |h| {
        exists_intro(nat_env(), 
            &le_body(a, to),
            "k",
            &Term::var("__move_r"),
            &trans(nat_env(), h, &sym(nat_env(), equal)?)?,
        )
    })
}

fn transport_pua(t: &Thm, equal: &Thm) -> Result<Thm, Error> {
    let Prop::Eq(new, old) = equal.concl() else {
        return Err(Error::Shape("policy membership transport needs equality"));
    };
    let one = |h: &Thm, (l, r)| {
        let (l, r) = (Term::lit(l), Term::lit(r));
        let lower = move_le_right(&and_elim_left(nat_env(), h)?, &l, new, equal)?;
        let upper = open(&and_elim_right(nat_env(), h)?, "__move_l", |h| {
            let k = Term::var("__move_l");
            let eq = trans(nat_env(), &add_congr(nat_env(), equal, &refl(nat_env(), &k)?)?, h)?;
            exists_intro(nat_env(), &le_body(new, &r), "k", &k, &eq)
        })?;
        and_intro(nat_env(), &lower, &upper)
    };
    if t.concl() != &is_pua(old) {
        return Err(Error::Mismatch("policy membership transport endpoints"));
    }
    let (a, b, c) = (
        interval(new, PUA[0]),
        interval(new, PUA[1]),
        interval(new, PUA[2]),
    );
    split(
        t,
        |h| or_intro_left(nat_env(), &one(h, PUA[0])?, &or(b.clone(), c.clone())),
        |tail| {
            let tail = split(
                tail,
                |h| or_intro_left(nat_env(), &one(h, PUA[1])?, &c),
                |h| or_intro_right(nat_env(), &b, &one(h, PUA[2])?),
            )?;
            or_intro_right(nat_env(), &a, &tail)
        },
    )
}

/// For every pair of natural codes a minimum exists, and any two minima of
/// the pair in opposite orders are equal. A minimum is independently defined
/// by membership in the pair and a non-strict key bound against both inputs.
pub fn pua_policy_minimum() -> Result<Thm, Error> {
    let (a, b, x, y) = (
        Term::var("candidate"),
        Term::var("current"),
        Term::var("x"),
        Term::var("y"),
    );
    let exists = prove_existence(&a, &b)?;
    let unique = all_intro(nat_env(), "x", &all_intro(nat_env(), "y", &prove_swap(&a, &b, &x, &y)?)?)?;
    all_intro(nat_env(), 
        "candidate",
        &all_intro(nat_env(), "current", &and_intro(nat_env(), &exists, &unique)?)?,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_policy_has_a_minimum_independent_of_input_order() {
        let t = pua_policy_minimum().unwrap();
        let (a, b, x, y, z) = ("candidate", "current", "x", "y", "winner");
        let (av, bv, xv, yv, zv) = (
            Term::var(a),
            Term::var(b),
            Term::var(x),
            Term::var(y),
            Term::var(z),
        );
        let all = |name: &str, p| Prop::All(name.into(), Box::new(p));
        let expected = all(
            a,
            all(
                b,
                and(
                    Prop::Exists(z.into(), Box::new(minimum(&av, &bv, &zv))),
                    all(
                        x,
                        all(
                            y,
                            imp(
                                minimum(&av, &bv, &xv),
                                imp(minimum(&bv, &av, &yv), eq(&xv, &yv)),
                            ),
                        ),
                    ),
                ),
            ),
        );
        assert_eq!(t.concl(), &expected);
        assert!(t.hyps().is_empty());
        let text = emit(&t).unwrap();
        let report =
            crate::artifact::check(&text).unwrap_or_else(|e| panic!("{:?}", &e[..e.len().min(3)]));
        assert_eq!(report.conclusion, *t.concl());
        assert_eq!(report.remaining_hypotheses, t.hyps());
        // The replay applies a premise once per use, so it makes as many kernel
        // calls as the tree has applications - not as many as it has records.
        assert_eq!(report.kernel_steps, t.occurrences());
        assert_eq!(report.steps, t.steps());
        let names: std::collections::BTreeSet<_> = text
            .lines()
            .filter(|s| s.starts_with("step\t"))
            .map(|s| s.split('\t').nth(2).unwrap())
            .collect();
        println!(
            "steps={} records={} rule_kinds={} {names:?}",
            t.steps(),
            report.steps,
            names.len()
        );
    }
}
