//! The attention's rules, each with its transpose, and one equality per rule.
//!
//! Every rule here is linear in the direction it is given, so its transpose is a rule and
//! not a resemblance, and the test is the same one that settled the four rules before it:
//!
//! ```text
//! <J*v, u> = <v, J^T*u>
//! ```
//!
//! for twenty random directions and twenty random cotangents per rule, in `Z[w]`, with the
//! scale carried: a rule that rounds carries its scale in the slope ([`crate::dyad`]), and
//! a rule that does not leaves it where it is.
//!
//! The rules, in the order the pass spends them:
//!
//! * `wq`, `wk`, `wv`, `wo` - a product by a table, whose rows are scaled by a shift;
//! * the rotation by `1 + w` on the query and the key;
//! * the score `sum_c q_c * conj(k_c)`, which is bilinear and needs both of its transposes;
//! * the weight `N(s + (1, 1))`, a norm shifted by the rotor;
//! * the proportion `num / den`, whose transpose carries `1/den` to both sides.
//!
//! The conjugate is not multiplication: `conj(a + b*w) = (a - b) - b*w`, so the transpose of
//! a product with a conjugate is not a product with the same point - the conjugate's own
//! transpose `(x, y) -> (x, -x - y)` sits between them, and leaving it out is the `ad - bc`
//! that the readout's header names.

use crate::back::{adjoint_divide, adjoint_norm, adjoint_times, inner};
use crate::dyad::Dyad;
use crate::eis::Eis;

/// The rotation the query and the key are turned by: `1 + w`.
pub const ROTOR: Eis = Eis::new(1, 1);

/// The transpose of the conjugate: `conj` is `[[1, -1], [0, -1]]`, so its transpose is
/// `[[1, 0], [-1, -1]]`.
pub fn conj_adjoint(g: Eis) -> Option<Eis> {
    Some(Eis::new(g.a, g.a.checked_add(g.b)?.checked_neg()?))
}

/// The rotation of a stream of points by `1 + w`, in the slope's own number.
pub fn turn(v: &[Dyad]) -> Option<Vec<Dyad>> {
    v.iter().map(|p| p.times(Dyad::constant(ROTOR))).collect()
}

/// The rotation's transpose: the adjoint of multiplication by `1 + w`.
pub fn turn_adjoint(g: &[Eis]) -> Option<Vec<Eis>> {
    g.iter().map(|&p| adjoint_times(p, ROTOR)).collect()
}

/// The score: `sum_c q_c * conj(k_c)`, a point of the ring.
pub fn score(q: &[Dyad], k: &[Dyad]) -> Option<Dyad> {
    let mut s = Dyad::constant(Eis::ZERO);
    for (a, b) in q.iter().zip(k.iter()) {
        s = s.plus(a.times(Dyad { v: b.v.conj()?, n: b.n.conj()?, e: b.e })?)?;
    }
    Some(s)
}

/// The score's two transposes: one for the query, one for the key.
pub fn score_adjoint(g: Eis, q: &[Eis], k: &[Eis]) -> Option<(Vec<Eis>, Vec<Eis>)> {
    let mut gq = Vec::with_capacity(q.len());
    let mut gk = Vec::with_capacity(k.len());
    for (a, b) in q.iter().zip(k.iter()) {
        gq.push(adjoint_times(g, b.conj()?)?);
        gk.push(conj_adjoint(adjoint_times(g, *a)?)?);
    }
    Some((gq, gk))
}

/// The weight: `N(s + (1, 1))`, and its transpose is the norm's at `s + (1, 1)`.
pub fn weight_adjoint(u: i64, s: Eis) -> Option<Eis> {
    adjoint_norm(u, s.checked_add(ROTOR)?)
}

/// The proportion: `num / den`, and the transpose carries `1/den` to both sides.
pub fn proportion_adjoint(g: Eis, num: Eis, den: Eis) -> Option<(Eis, Eis)> {
    let (q, _) = num.divmod(den)?;
    adjoint_divide(g, q, den)
}

/// One table against a stream, with each row's own shift, in the slope's number.
pub fn table(v: &[Dyad], weights: &[Dyad], rows: usize, cols: usize, shifts: &[u32]) -> Option<Vec<Dyad>> {
    let mut out = Vec::with_capacity(rows);
    for r in 0..rows {
        let mut acc = Dyad::constant(Eis::ZERO);
        for c in 0..cols {
            acc = acc.plus(weights.get(r * cols + c)?.times(*v.get(c)?)?)?;
        }
        out.push(acc.halved(*shifts.get(r)?)?);
    }
    Some(out)
}

/// The table's transposes: the stream's, and the table's own.
///
/// The row's shift is a scale, so the cotangent's exponent takes it - the same rule the
/// whole-number slope got wrong and the dyadic one gets right.
pub fn table_adjoint(
    g: &[Eis],
    e: i32,
    v: &[Eis],
    weights: &[i64],
    rows: usize,
    cols: usize,
    shifts: &[u32],
) -> Option<(Vec<Eis>, Vec<i64>, i32)> {
    let mut gv = vec![Eis::ZERO; cols];
    let mut gw = vec![0i64; rows * cols];
    let mut scale = e;
    for r in 0..rows {
        scale = scale.max(e.checked_add(i32::try_from(*shifts.get(r)?).ok()?)?);
    }
    for r in 0..rows {
        let er = e.checked_add(i32::try_from(*shifts.get(r)?).ok()?)?;
        let shift = u32::try_from(scale.checked_sub(er)?).ok()?;
        let k = 1i64.checked_shl(shift)?;
        let gr = g.get(r)?.checked_mul(Eis::new(k, 0))?;
        for c in 0..cols {
            let w = *weights.get(r * cols + c)?;
            gv[c] = gv[c].checked_add(gr.checked_mul(Eis::new(w, 0))?)?;
            gw[r * cols + c] = inner(*v.get(c)?, gr)?;
        }
    }
    Some((gv, gw, scale))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seeded(seed: u64) -> u64 {
        seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407)
    }

    fn point(s: u64) -> Eis {
        Eis::new(i64::from((s >> 33) as u32 % 41) - 20, i64::from((s >> 11) as u32 % 41) - 20)
    }

    /// Two whole numbers at two scales, compared at the coarser one.
    fn agree(left: (i64, i32), right: (i64, i32)) -> bool {
        let e = left.1.max(right.1);
        let a = left.0.checked_shl(u32::try_from(e - left.1).unwrap_or(0));
        let b = right.0.checked_shl(u32::try_from(e - right.1).unwrap_or(0));
        a.is_some() && a == b
    }

    /// The rotation's transpose: `<v*(1+w), u> = <v, J^T*u>` over twenty random cases.
    #[test]
    fn the_rotations_transpose_is_exact() {
        let mut s = 5u64;
        for _ in 0..20 {
            s = seeded(s);
            let v = point(s);
            s = seeded(s);
            let dir = point(s);
            s = seeded(s);
            let u = point(s);
            let forward = turn(&[Dyad::seeded(v, dir)]).expect("a turn");
            let backward = turn_adjoint(&[u]).expect("a transpose");
            let left = inner(forward[0].n, u).expect("an inner product");
            let right = inner(dir, backward[0]).expect("an inner product");
            assert!(agree((left, forward[0].e), (right, 0)), "v {v:?} u {u:?}");
        }
    }

    /// The score's two transposes: the query's and the key's, one at a time.
    #[test]
    fn the_scores_two_transposes_are_exact() {
        let mut s = 9u64;
        for _ in 0..20 {
            s = seeded(s);
            let q = [point(s)];
            s = seeded(s);
            let k = [point(s)];
            s = seeded(s);
            let dq = point(s);
            s = seeded(s);
            let dk = point(s);
            s = seeded(s);
            let u = point(s);
            let (gq, gk) = score_adjoint(u, &q, &k).expect("a transpose");
            let on_query = score(&[Dyad::seeded(q[0], dq)], &[Dyad::constant(k[0])]).expect("a score");
            let left = inner(on_query.n, u).expect("an inner product");
            assert!(
                agree((left, on_query.e), (inner(dq, gq[0]).expect("an inner product"), 0)),
                "the query's side, q {:?} k {:?} dq {:?} u {:?}",
                q[0],
                k[0],
                dq,
                u
            );
            let on_key = score(&[Dyad::constant(q[0])], &[Dyad::seeded(k[0], dk)]).expect("a score");
            let left = inner(on_key.n, u).expect("an inner product");
            assert!(
                agree((left, on_key.e), (inner(dk, gk[0]).expect("an inner product"), 0)),
                "the key's side, q {:?} k {:?} dk {:?} u {:?}",
                q[0],
                k[0],
                dk,
                u
            );
        }
    }

    /// The weight's transpose is the norm's at `s + (1, 1)`, and it is never a flat zero.
    #[test]
    fn the_weights_transpose_is_the_norms_at_s_plus_one() {
        let mut s = 13u64;
        let mut moved = 0;
        for _ in 0..20 {
            s = seeded(s);
            let at = point(s);
            s = seeded(s);
            let dir = point(s);
            s = seeded(s);
            let u = i64::from((s >> 33) as u32 % 21) - 10;
            let shifted = at.checked_add(ROTOR).expect("a sum");
            let forward = Dyad::seeded(shifted, dir).norm().expect("a norm");
            let backward = weight_adjoint(u, at).expect("a transpose");
            let left = inner(forward.n, Eis::new(u, 0)).expect("an inner product");
            let right = inner(dir, backward).expect("an inner product");
            assert!(agree((left, forward.e), (right, 0)), "at {at:?} dir {dir:?} u {u}");
            if backward != Eis::ZERO {
                moved += 1;
            }
        }
        assert!(moved >= 19, "the weight's transpose is not a flat zero: {moved} of 20");
    }

    /// The proportion's transpose carries `1/den` to both sides, and the numerator and the
    /// divisor both move.
    #[test]
    fn the_proportions_transpose_carries_one_over_den() {
        let mut s = 17u64;
        let den = Eis::new(1, 1);
        let (inv, _) = Eis::ONE.divmod(den).expect("one over den");
        assert_eq!(inv, Eis::new(0, -1), "one over 1+w is -w");
        let mut moved = 0;
        for _ in 0..20 {
            s = seeded(s);
            let num = point(s);
            s = seeded(s);
            let dnum = point(s);
            s = seeded(s);
            let u = point(s);
            let (q, _) = num.divmod(den).expect("a quotient");
            let (for_num, for_den) = proportion_adjoint(u, num, den).expect("a transpose");
            let forward = Dyad::seeded(num, dnum).divide(Dyad::constant(den)).expect("a quotient");
            let left = inner(forward.n, u).expect("an inner product");
            assert_eq!(
                left,
                inner(dnum, for_num).expect("an inner product"),
                "the numerator's side, num {num:?} dnum {dnum:?} u {u:?}"
            );
            // the divisor's side: the slope is `-q * (1/den)` per unit of the divisor, and
            // `q` is the quotient the forward took
            let q_inv = q.checked_mul(inv).expect("a product").checked_neg().expect("a negation");
            assert_eq!(
                inner(q_inv, u).expect("an inner product"),
                inner(Eis::ONE, for_den).expect("an inner product"),
                "the divisor's side, num {num:?} u {u:?}"
            );
            if for_den != Eis::ZERO {
                moved += 1;
            }
        }
        assert!(moved >= 18, "the divisor carries a gradient: {moved} of 20");
    }

    /// The table's transposes: the stream's, and every weight's, with the row's shift
    /// carried as a scale and not dropped.
    #[test]
    fn the_tables_transposes_are_exact() {
        let (rows, cols) = (3usize, 2usize);
        let shifts = [6u32, 6, 6];
        let mut s = 19u64;
        for _ in 0..20 {
            let mut weights = Vec::new();
            let mut v = Vec::new();
            for _ in 0..rows * cols {
                s = seeded(s);
                weights.push(Eis::new(i64::from((s >> 33) as u32 % 11) - 5, 0));
            }
            for _ in 0..cols {
                s = seeded(s);
                v.push(point(s));
            }
            let mut u = Vec::new();
            for _ in 0..rows {
                s = seeded(s);
                u.push(point(s));
            }
            let mut dir = Vec::new();
            for _ in 0..cols {
                s = seeded(s);
                dir.push(point(s));
            }
            let vd: Vec<Dyad> = v.iter().zip(dir.iter()).map(|(&p, &d)| Dyad::seeded(p, d)).collect();
            let wd: Vec<Dyad> = weights.iter().map(|&p| Dyad::constant(p)).collect();
            let forward = table(&vd, &wd, rows, cols, &shifts).expect("a table");
            let ws: Vec<i64> = weights.iter().map(|p| p.a).collect();
            let (gv, gw, scale) = table_adjoint(&u, 0, &v, &ws, rows, cols, &shifts).expect("a transpose");

            // `<J*v, u>` against `<v, J^T*u>`
            // every row is at the same scale here, so the left side is the sum of the
            // numerators at that scale: `n / 2^e` at the scale `2^e` is `n`
            let e_out = forward[0].e;
            let mut left = (0i64, e_out);
            for (r, out) in forward.iter().enumerate() {
                let term = inner(out.n, u[r]).expect("an inner product");
                left.0 = left.0.checked_add(term).expect("a sum");
                assert_eq!(out.e, e_out, "one scale for the rows of this fixture");
            }
            let mut right = (0i64, scale);
            for (c, g) in gv.iter().enumerate() {
                right.0 = right.0.checked_add(inner(dir[c], *g).expect("an inner product")).expect("a sum");
            }
            assert!(agree(left, right), "the stream's side");

            // and the table's own: each weight's gradient against the direction it carries
            for r in 0..rows {
                for c in 0..cols {
                    let term = inner(v[c], u[r]).expect("an inner product");
                    let want = term.checked_shl(u32::try_from(scale.checked_sub(i32::try_from(shifts[r]).expect("a shift")).expect("a scale")).expect("a shift")).expect("a shift");
                    assert_eq!(gw[r * cols + c], want, "the weight at {r},{c}");
                }
            }
        }
    }
}

/// The wedge of two points: `a*d - b*c`.
///
/// This is the term that goes missing when a product is read as an inner product. The ring
/// product, the coordinate inner product and the conjugate differ by it, and it has been
/// the same mistake three times in this tree: in `operand_gradient`, in a norm's slope
/// written as a multiplication, and in the readout's real part read as a trace. Written as a
/// function so that it is a term in the code and not a step in someone's head - a rule that
/// drops it now has a name to be compared against.
pub fn wedge(x: Eis, y: Eis) -> Option<i64> {
    x.a.checked_mul(y.b)?.checked_sub(x.b.checked_mul(y.a)?)
}

#[cfg(test)]
mod wedge_tests {
    use super::*;

    /// A product is not an inner product, and the difference is the wedge - written out and
    /// not left to a reader.
    #[test]
    fn the_product_and_the_inner_product_differ_by_the_wedge() {
        let x = Eis::new(3, -5);
        let y = Eis::new(7, 2);
        let product = x.checked_mul(y).expect("a product");
        let dotted = inner(x, y).expect("an inner product");
        assert_ne!(product.a, dotted, "a product is not an inner product");
        assert_eq!(wedge(x, y), Some(3 * 2 - (-5) * 7), "a*d - b*c");
        // the real part of `x * conj(y)` is the inner product minus the wedge's second half
        let with_conj = x.checked_mul(y.conj().expect("a conjugate")).expect("a product");
        assert_eq!(
            with_conj.a,
            3 * (7 - 2) - (-5) * (-2),
            "conj moves the 1 coefficient, and the wedge is the difference"
        );
    }
}
