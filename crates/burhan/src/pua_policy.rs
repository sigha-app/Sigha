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





// Rewrite the right-hand value of a key bound along `to = old`.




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
