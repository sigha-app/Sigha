//! The fundamental-triangle route to `3*N(r) <= N(beta)`, measured.
//!
//! The claim under test is the sharp one: for `alpha, beta` in `Z[omega]` with
//! `beta != 0` there is a `q` with `3*N(alpha - q*beta) <= N(beta)`. The route
//! this file measures is the geometric one, in three cases instead of six:
//!
//! 1. `4*N(x, y) = (2x - y)^2 + 3*y^2` - `four_norm` at `v = y`, `k = x - y`,
//!    which is where the argument stays in the integers. No root, no real.
//! 2. Reduce `alpha - q*beta` into the fundamental triangle with vertices
//!    `0`, `beta`, `beta*omega`, then take the nearest of the three vertices.
//! 3. One case per vertex.
//!
//! What this file adds is the three cases and the split between them, each as a
//! kernel value with its own step count. What it does not add is the assembly
//! around them - the bridge from `3*n <= N*N` to `3*N(r) <= N(beta)` and the
//! division that produces `q` - which both routes pay and which is already
//! measured in `docs/sharp-third-assembly.md`.
//!
//! The coordinates are the ones the region functions use: the point is `a + b*w`
//! with `a`, `b` naturals, `N` the bound, and `n` the numerator of its norm over
//! `N*N`. The triangle is `a + b <= N`.
//!
//! The three vertex cases, in the triangle:
//!
//! * nearest `0`: `2a <= b + N` and `2b <= a + N`. The norm is the same-sign
//!   form `kd*kd + a*b`, and which of `a`, `b` is larger is the disjunction the
//!   norm already carries. This is `region_same`, unchanged.
//! * nearest `beta`: `b + N <= 2a`. With `d = N - a` the difference is
//!   `(d, -b)`, whose norm is the mixed form `d*d + d*b + b*b`, and the corner
//!   gives `2d + b <= N` and `d + 2b <= N`. This is `region_mixed` at `(d, b)`.
//! * nearest `beta*omega`: `a + N <= 2b`, the mirror. `region_mixed` at `(e, a)`
//!   with `e = N - b`.
//!
//! The three cases are exhaustive: given `a + b <= N`, either both inequalities
//! hold, or `2a >= b+N`, or `2b >= a+N`.

//! Six functions here are helpers and not theorems: each takes arguments and
//! builds one step for a caller, and none states a claim of its own. They are in
//! `gates/matrix/helpers.tsv` with the fingerprint of their bodies.
//!
//! * `chain_of` - joins a list of equations into one by `trans`, and prints the
//!   two terms that did not meet when they do not.
//! * `by_total` - the two branches of a total order, each read as an inequality
//!   at the witness the existential names.
//! * `le_exists_at` - an inequality as the existential a split carries.
//! * `cancel_first` - cancels the addend the triangle's sum and the residue's sum
//!   share, which is how `b <= d` and `a <= e` come out.
//! * `far_bound` - `2d + b <= N` from the corner `b + N <= 2a`, by adding `2d` to
//!   both sides and cancelling the two `N`s.
//! * `mixed_slack` - `d + 2b <= N` from that and `b <= d`.
//!
//! The six `*_stated` functions are theorems and not helpers: they take no
//! arguments, their numbers are in `docs/triangle-route-measured.md`, and
//! `gates/matrix/unclaimed.tsv` carries them as `pending` because no cell names
//! them yet.

use crate::eisenstein::{};
use crate::kernel::{Error, Term, Prop, Thm};
use crate::order;
use crate::peano;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};
use crate::recorder::{
    add_congr, all_elim, all_intro, and_intro, assume, exists_elim, exists_intro, imp_elim, imp_intro, le_elim,
    le_intro, mul_congr, or_elim, or_intro_left, or_intro_right, refl, subst, sym, trans,
};

fn two() -> Term {
    Term::lit(2)
}

















/// The translation adds one lattice corner, never a larger displacement.
pub(crate) fn corner_bits(cx: &Term, cy: &Term) -> Prop {
    let bit = |c: &Term| Prop::Or(
        Box::new(Prop::Eq(c.clone(), Term::lit(0))),
        Box::new(Prop::Eq(c.clone(), Term::lit(1))),
    );
    Prop::And(Box::new(bit(cx)), Box::new(bit(cy)))
}

/// The common corner result. The two signed pairs are the actual numerator
/// after subtracting the corner, and the bound uses its norm, not a free `n`.
fn corner_body(a: &Term, b: &Term, nn: &Term) -> Prop {
    let v = Term::var;
    let (cx, cy, u, v1, w, z, n) = (
        v("corner_x"), v("corner_y"), v("xr_pos"), v("xr_neg"),
        v("yi_pos"), v("yi_neg"), v("chosen_norm"),
    );
    let x_eq = Prop::Eq(a.clone().clone() + v1.clone().clone(), u.clone().clone() + nn.clone() * cx.clone().clone());
    let y_eq = Prop::Eq(b.clone().clone() + z.clone().clone(), w.clone().clone() + nn.clone() * cy.clone().clone());
    let norm = crate::eisenstein::norm_z(&u, &v1, &w, &z, &n);
    let limit = Prop::Exists("kz".to_string(), Box::new(Prop::Eq(
        Term::lit(3) * n + v("kz"), nn.clone() * nn.clone(),
    )));
    [corner_bits(&cx, &cy), x_eq, y_eq, norm].into_iter().rev().fold(limit, |rest, p| {
        Prop::And(Box::new(p), Box::new(rest))
    })
}




#[derive(Clone, Copy)]
enum TriangleCorner {
    Zero,
    Beta,
    Omega,
}

impl TriangleCorner {
    fn original_shift(self, reflected: bool) -> (bool, bool) {
        use TriangleCorner::{Beta, Omega, Zero};
        match (reflected, self) {
            (false, Zero) => (false, false),
            (false, Beta) => (true, false),
            (false, Omega) => (false, true),
            (true, Zero) => (true, true),
            (true, Beta) => (false, true),
            (true, Omega) => (true, false),
        }
    }
}

struct Square<'a> {
    a: &'a Term,
    b: &'a Term,
    x: &'a Term,
    y: &'a Term,
    nn: &'a Term,
    ax: &'a Thm,
    by: &'a Thm,
}

impl Square<'_> {

}


/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the fundamental triangle";


#[cfg(test)]
mod tests {
    use super::*;

    fn line(name: &str, t: &Thm) {
        println!(
            "{name}\tdistinct={} occurrences={}",
            t.steps(),
            t.occurrences()
        );
    }

    #[test]
    fn upper_fold_keeps_the_two_mixed_corners() -> Result<(), Error> {
        use TriangleCorner::{Beta, Omega, Zero};
        let (a, b, x, y, nn, kt) = (2, 9, 8, 1, 10, 1);
        assert!(a + b > nn && b > 2 * a);
        let [a, b, x, y, nn, kt] = [a, b, x, y, nn, kt].map(Term::lit);
        let prove_sum = |a: &Term, b: &Term| {
            let (Term::Lit(i), Term::Lit(j)) = (a, b) else { unreachable!() };
            crate::recorder::eval_lit(crate::numeral::Op::Add, *i, *j)
        };
        let folded = crate::at!(fold_triangle_stated()?, &a, &b, &x, &y, &nn, &kt)?;
        let folded = imp_elim(nat_env(), &folded, &prove_sum(&a, &x)?)?;
        let folded = imp_elim(nat_env(), &folded, &prove_sum(&b, &y)?)?;
        let above = chain_of(&[prove_sum(&nn, &kt)?, sym(nat_env(), &prove_sum(&a, &b)?)?])?;
        let folded = imp_elim(nat_env(), &folded, &above)?;
        assert_eq!(*folded.concl(), Prop::Eq((x + y) + kt, nn));
        assert!(1 + 10 < 2 * 8);
        assert_eq!(Beta.original_shift(true), (false, true));
        assert_eq!(Omega.original_shift(true), (true, false));
        assert_eq!(Zero.original_shift(true), (true, true));
        Ok(())
    }

    #[test]
    fn the_identity_and_the_three_cases() {
        line("four_norm_two_x_minus_y", &four_norm_two_x_minus_y().unwrap());
        line("case_zero", &case_zero_stated().unwrap());
        line("case_beta", &case_beta_stated().unwrap());
        line("case_omega", &case_omega_stated().unwrap());
        line("fold", &fold_stated().unwrap());
        let fold_triangle = fold_triangle_stated().unwrap();
        assert!(fold_triangle.hyps().is_empty());
        assert_eq!(fold_triangle.derivation_state().to_string(), "emittable");
        line("fold_triangle", &fold_triangle);
        let corner = square_corner_stated().expect("every point in the square has a bounded corner");
        line("square_corner", &corner);
        assert_eq!(corner.derivation_state().to_string(), "emittable");
        let s = triangle_split_stated().unwrap();
        println!("triangle_split {}", crate::peano::show(s.concl()));
        line("triangle_split", &s);
    }
}
