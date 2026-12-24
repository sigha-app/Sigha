//! Exact rationals and a two-phase simplex, for a certificate that says
//! `target = sum c_i * generator_i` with every `c_i` nonnegative.
//!
//! A certificate of this shape is what a bound needs when the polynomial itself
//! has negative coefficients. `covering_bambah_octahedral_bound` is the case this
//! was written for: `4N = sum (q_i - q_j)^2 * q_k * q_l` over 48 terms, and every
//! term is a square times a monomial in the six coordinates, so the sum is
//! nonnegative wherever the coordinates are. Finding the coefficients is a linear
//! feasibility problem, and this module answers it exactly: no float, no crate,
//! and an answer of `Infeasible` when the generators cannot reach the target at
//! all, which is a result and not a failure.
//!
//! THE SIMPLEX IS BLAND'S: the entering column is the first with a negative
//! reduced cost, and the leaving row is the first in the ratio tie. That is the
//! rule that terminates on a degenerate problem. Without it this problem cycles -
//! measured, in a float implementation of the same search, which is why the rule
//! is here and why the arithmetic is exact.
//!
//! WHAT THIS DOES NOT DO: it does not decide whether a nonnegative certificate
//! EXISTS. It decides whether one exists among the generators it is given, so a
//! generator set that is too small gets `Infeasible` and the answer is about the
//! set and not about the polynomial.

use crate::kernel::Term;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;

/// An exact rational in lowest terms with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q {
    num: i128,
    den: i128,
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Q {
    pub const ZERO: Q = Q { num: 0, den: 1 };
    pub const ONE: Q = Q { num: 1, den: 1 };

    pub fn new(num: i128, den: i128) -> Q {
        assert!(den != 0, "a rational with a zero denominator");
        let sign = if den < 0 { -1 } else { 1 };
        let g = gcd(num, den);
        let g = if g == 0 { 1 } else { g };
        Q { num: sign * num / g, den: sign * den / g }
    }

    pub fn from_int(n: i128) -> Q {
        Q { num: n, den: 1 }
    }

    pub fn num(&self) -> i128 {
        self.num
    }

    pub fn den(&self) -> i128 {
        self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num == 0
    }

    pub fn is_negative(&self) -> bool {
        self.num < 0
    }

    pub fn is_positive(&self) -> bool {
        self.num > 0
    }
}

impl fmt::Display for Q {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl std::ops::Add for Q {
    type Output = Q;
    fn add(self, o: Q) -> Q {
        Q::new(self.num * o.den + o.num * self.den, self.den * o.den)
    }
}

impl std::ops::Neg for Q {
    type Output = Q;
    fn neg(self) -> Q {
        Q { num: -self.num, den: self.den }
    }
}

impl std::ops::Sub for Q {
    type Output = Q;
    fn sub(self, o: Q) -> Q {
        self + (-o)
    }
}

impl std::ops::Mul for Q {
    type Output = Q;
    fn mul(self, o: Q) -> Q {
        Q::new(self.num * o.num, self.den * o.den)
    }
}

impl std::ops::Div for Q {
    type Output = Q;
    fn div(self, o: Q) -> Q {
        assert!(!o.is_zero(), "division by a zero rational");
        Q::new(self.num * o.den, self.den * o.num)
    }
}

impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        (self.num * o.den).cmp(&(o.num * self.den))
    }
}

impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// A polynomial: a monomial, written as its variable names sorted, to a coefficient.
pub type Poly = BTreeMap<Vec<String>, Q>;

fn one_var(name: &str) -> Poly {
    let mut p = Poly::new();
    p.insert(vec![name.to_string()], Q::ONE);
    p
}

fn add_poly(mut out: Poly, b: &Poly) -> Poly {
    for (m, c) in b {
        let e = out.entry(m.clone()).or_insert(Q::ZERO);
        *e = *e + *c;
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn mul_poly(a: &Poly, b: &Poly) -> Poly {
    let mut out = Poly::new();
    for (ma, ca) in a {
        for (mb, cb) in b {
            let mut m = ma.clone();
            m.extend(mb.iter().cloned());
            m.sort();
            let e = out.entry(m).or_insert(Q::ZERO);
            *e = *e + (*ca * *cb);
        }
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn pow_poly(a: &Poly, n: u128) -> Option<Poly> {
    let mut out: Poly = BTreeMap::new();
    out.insert(Vec::new(), Q::ONE);
    for _ in 0..n {
        out = mul_poly(&out, a);
    }
    Some(out)
}

/// The polynomial a term denotes, or `None` when the term is not one: a binder,
/// a `Sub`, a call the expansion does not know.
pub fn poly_of(term: &Term) -> Option<Poly> {
    match term {
        Term::Var(name) => Some(one_var(name.as_str())),
        Term::Lit(n) => {
            let mut p = Poly::new();
            p.insert(Vec::new(), Q::from_int(i128::try_from(*n).ok()?));
            Some(p)
        }
        Term::Name(name) if name == "zero" => {
            let mut p = Poly::new();
            p.insert(Vec::new(), Q::ZERO);
            Some(p)
        }
        Term::Neg(t) => {
            let p = poly_of(t)?;
            let mut out = Poly::new();
            for (m, c) in p {
                out.insert(m, -c);
            }
            Some(out)
        }
        Term::App(head, args) => {
            let name = match &**head {
                Term::Name(n) => n.as_str(),
                _ => return None,
            };
            match (name, args.len()) {
                ("add", 2) => Some(add_poly(poly_of(&args[0])?, &poly_of(&args[1])?)),
                ("mul", 2) => Some(mul_poly(&poly_of(&args[0])?, &poly_of(&args[1])?)),
                ("pow", 2) => match &args[1] {
                    Term::Lit(n) => pow_poly(&poly_of(&args[0])?, *n),
                    _ => {
                        sigha_base::law!(catchall);
                        None
                    }
                },
                // This match is on a tuple of a name and a length, not on a term:
                // the arm answers for a call shape it does not know, and the
                // `catchall` declaration belongs to the `Term` matches below.
                _ => None,
            }
        }
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// What the search concluded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// A nonnegative combination of the generators is the target: these are the
    /// coefficients, one per generator, and they are exact.
    Optimal(Vec<Q>),
    /// No nonnegative combination of the given generators is the target.
    Infeasible,
    /// A column can grow without limit. It cannot happen for a certificate whose
    /// target has a monomial no generator carries, but it is reported and not
    /// hidden.
    Unbounded,
    /// The iteration cap was reached, which Bland's rule rules out. The cap is
    /// here so that a defect in this module is reported and does not hang.
    Stalled(usize),
}

const CAP: usize = 100_000;

/// Solve `sum_j a[i][j] * x[j] = b[i]`, `x >= 0`, by the two-phase simplex with
/// Bland's rule. `a` is one row per equation and one entry per column.
pub fn solve(mut a: Vec<Vec<Q>>, mut b: Vec<Q>) -> Outcome {
    let m = a.len();
    if m == 0 {
        return Outcome::Optimal(Vec::new());
    }
    let n = a[0].len();
    assert_eq!(b.len(), m, "one right-hand side per row");
    for row in &a {
        assert_eq!(row.len(), n, "every row has one entry per column");
    }
    for i in 0..m {
        if b[i].is_negative() {
            b[i] = -b[i];
            for x in &mut a[i][..n] {
                *x = -*x;
            }
        }
    }
    let ncol = n + m;
    // tableau: n + m columns of variables, then the right-hand side
    let mut t: Vec<Vec<Q>> = Vec::with_capacity(m);
    for i in 0..m {
        let mut row = Vec::with_capacity(ncol + 1);
        row.extend(a[i].iter().cloned());
        for j in 0..m {
            row.push(if j == i { Q::ONE } else { Q::ZERO });
        }
        row.push(b[i]);
        t.push(row);
    }
    let mut basis: Vec<usize> = (0..m).map(|i| n + i).collect();
    let mut iterations = 0usize;
    loop {
        // reduced costs of the phase-1 objective (minimise the artificials' sum)
        // The reduced cost of a column is the sum of the artificial rows in it, and the
        // first column whose cost is negative enters the basis. It is computed for one
        // column at a time, so the scan stops where the old one did.
        let reduced = |j: usize| {
            let mut s = Q::ZERO;
            for (row, b) in t.iter().zip(&basis) {
                if *b >= n {
                    s = s + row[j];
                }
            }
            s
        };
        let mut enter = None;
        for (j, s) in (0..ncol).map(reduced).enumerate() {
            let cj = if j < n { Q::ZERO } else { Q::ONE };
            if (cj - s).is_negative() {
                enter = Some(j);
                break;
            }
        }
        let enter = match enter {
            None => break,
            Some(j) => j,
        };
        let mut best: Option<(Q, usize)> = None;
        for i in 0..m {
            if t[i][enter].is_positive() {
                let ratio = t[i][ncol] / t[i][enter];
                best = match best {
                    None => Some((ratio, i)),
                    Some((r, k)) => {
                        if ratio < r || (ratio == r && basis[i] < basis[k]) {
                            Some((ratio, i))
                        } else {
                            Some((r, k))
                        }
                    }
                };
            }
        }
        let piv = match best {
            None => return Outcome::Unbounded,
            Some((_, i)) => i,
        };
        let pv = t[piv][enter];
        for x in &mut t[piv][..=ncol] {
            *x = *x / pv;
        }
        for i in 0..m {
            if i != piv && !t[i][enter].is_zero() {
                let f = t[i][enter];
                for j in 0..=ncol {
                    let v = t[i][j] - f * t[piv][j];
                    t[i][j] = v;
                }
            }
        }
        basis[piv] = enter;
        iterations += 1;
        if iterations > CAP {
            return Outcome::Stalled(iterations);
        }
    }
    let mut obj = Q::ZERO;
    for i in 0..m {
        if basis[i] >= n {
            obj = obj + t[i][ncol];
        }
    }
    if !obj.is_zero() {
        return Outcome::Infeasible;
    }
    let mut x = vec![Q::ZERO; n];
    for i in 0..m {
        if basis[i] < n {
            x[basis[i]] = t[i][ncol];
        }
    }
    Outcome::Optimal(x)
}

/// The certificate `target = sum c_i * generator_i` with every `c_i` nonnegative,
/// or `None` when one of the terms is not a polynomial.
pub fn certificate(target: &Term, generators: &[Term]) -> Option<Outcome> {
    let t = poly_of(target)?;
    let mut gens = Vec::with_capacity(generators.len());
    for g in generators {
        gens.push(poly_of(g)?);
    }
    let mut rows: Vec<Vec<Q>> = Vec::new();
    let mut rhs: Vec<Q> = Vec::new();
    let mut monomials: Vec<&Vec<String>> = t.keys().collect();
    for g in &gens {
        for m in g.keys() {
            if !monomials.contains(&m) {
                monomials.push(m);
            }
        }
    }
    monomials.sort();
    for m in &monomials {
        let mut row = Vec::with_capacity(gens.len());
        for g in &gens {
            row.push(g.get(*m).copied().unwrap_or(Q::ZERO));
        }
        rows.push(row);
        rhs.push(t.get(*m).copied().unwrap_or(Q::ZERO));
    }
    Some(solve(rows, rhs))
}

/// The value of `sum c_i * generator_i` at a monomial map, for a caller that
/// wants to check the answer without trusting the solver.
pub fn recheck(target: &Poly, generators: &[Poly], coefficients: &[Q]) -> bool {
    let mut acc: Poly = BTreeMap::new();
    for (g, c) in generators.iter().zip(coefficients) {
        let mut scaled = Poly::new();
        for (m, v) in g {
            scaled.insert(m.clone(), *v * *c);
        }
        acc = add_poly(acc, &scaled);
    }
    acc.retain(|_, c| !c.is_zero());
    // The two are equal when the same monomials carry the same coefficients, and
    // `target` is only read: a copy of it would be a second map to drop.
    acc.iter().eq(target.iter().filter(|(_, c)| !c.is_zero()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::parse_term_text;

    fn term(text: &str) -> Term {
        let surface = parse_term_text(text).expect("a term");
        crate::elaborate::expr_in(&surface, &crate::data::Env::new()).expect("a lowered term")
    }

    #[test]
    fn a_rational_is_kept_in_lowest_terms() {
        assert_eq!(Q::new(6, -4), Q::new(-3, 2));
        assert_eq!(Q::new(0, 5), Q::ZERO);
        assert_eq!(Q::new(4, 2), Q::from_int(2));
        assert_eq!(Q::new(1, 3) + Q::new(1, 6), Q::new(1, 2));
        assert_eq!(Q::new(2, 3) * Q::new(3, 4), Q::new(1, 2));
        assert_eq!(Q::new(1, 2) / Q::new(1, 4), Q::from_int(2));
        assert!(Q::new(1, 3) < Q::new(1, 2));
    }

    #[test]
    fn a_polynomial_expands_the_way_the_surface_writes_it() {
        let p = poly_of(&term("(a-b)^2*c*d")).expect("a polynomial");
        // (a-b)^2*c*d = a^2 c d - 2 a b c d + b^2 c d
        assert_eq!(p.len(), 3);
        let mut want: Poly = BTreeMap::new();
        want.insert(vec!["a".into(), "a".into(), "c".into(), "d".into()], Q::ONE);
        want.insert(
            vec!["a".into(), "b".into(), "c".into(), "d".into()],
            Q::from_int(-2),
        );
        want.insert(vec!["b".into(), "b".into(), "c".into(), "d".into()], Q::ONE);
        assert_eq!(p, want);
    }

    #[test]
    fn two_generators_that_are_the_target_get_coefficient_one() {
        let out = certificate(&term("a*a + b*b"), &[term("a*a"), term("b*b")]);
        assert_eq!(
            out,
            Some(Outcome::Optimal(vec![Q::ONE, Q::ONE]))
        );
    }

    #[test]
    fn a_target_the_generators_cannot_reach_is_infeasible() {
        // a*a is not a nonnegative multiple of a, and the constant term makes the
        // system inconsistent rather than merely unhelpful.
        let out = certificate(&term("a*a + 1"), &[term("a*a")]);
        assert_eq!(out, Some(Outcome::Infeasible));
    }

    #[test]
    fn a_certificate_is_rechecked_against_its_own_target() {
        let target = term("a*a + 2*a*b + b*b");
        let gens = vec![term("(a+b)^2")];
        match certificate(&target, &gens) {
            Some(Outcome::Optimal(c)) => {
                assert_eq!(c, vec![Q::ONE]);
                let t = poly_of(&target).unwrap();
                let g: Vec<Poly> = gens.iter().map(|x| poly_of(x).unwrap()).collect();
                assert!(recheck(&t, &g, &c));
            }
            other => panic!("expected a certificate, got {:?}", other),
        }
    }

    /// THE CERTIFICATE `covering_bambah_octahedral_bound` NEEDS: 4N is a sum of 48
    /// terms, each a square of a difference times a product of two coordinates,
    /// and every coefficient is one. The generators are all 315 squares of
    /// differences times degree-2 monomials, so the answer also says the search
    /// did not simply hand back the generators it was given.
    #[test]
    fn the_bambah_certificate_is_forty_eight_ones() {
        let vars = ["a", "b", "c", "d", "e", "f"];
        let mut generators = Vec::new();
        for i in 0..6 {
            for j in i + 1..6 {
                for k in 0..6 {
                    for l in k..6 {
                        generators.push(term(&format!(
                            "({}-{})^2*{}*{}",
                            vars[i], vars[j], vars[k], vars[l]
                        )));
                    }
                }
            }
        }
        assert_eq!(generators.len(), 315);
        let target = term(TARGET);
        let out = certificate(&target, &generators);
        match out {
            Some(Outcome::Optimal(c)) => {
                assert_eq!(c.len(), 315);
                let nonzero = c.iter().filter(|q| !q.is_zero()).count();
                assert_eq!(nonzero, 48, "the certificate has 48 terms");
                assert!(
                    c.iter().all(|q| q.is_zero() || *q == Q::ONE),
                    "every coefficient is one"
                );
                let t = poly_of(&target).unwrap();
                let g: Vec<Poly> = generators.iter().map(|x| poly_of(x).unwrap()).collect();
                assert!(recheck(&t, &g, &c), "the coefficients rebuild the target");
            }
            other => panic!("expected the 48-term certificate, got {:?}", other),
        }
    }

    /// 4N in the six superbase coordinates, as `covering_bambah_octahedral_bound`
    /// states it, scaled by 4 so every coefficient is an integer.
    const TARGET: &str = "2*a*a*b*c + 2*a*a*b*e + 2*a*a*b*f + 2*a*a*c*d + 2*a*a*c*f + 2*a*a*d*e + 2*a*a*d*f + 2*a*a*e*f + 2*a*b*b*c + 2*a*b*b*e + 2*a*b*b*f + 2*a*b*c*c + - 6*a*b*c*d + - 6*a*b*c*e + - 6*a*b*c*f + - 6*a*b*d*e + - 6*a*b*d*f + 2*a*b*e*e + - 8*a*b*e*f + 2*a*b*f*f + 2*a*c*c*d + 2*a*c*c*f + 2*a*c*d*d + - 6*a*c*d*e + - 8*a*c*d*f + - 6*a*c*e*f + 2*a*c*f*f + 2*a*d*d*e + 2*a*d*d*f + 2*a*d*e*e + - 6*a*d*e*f + 2*a*d*f*f + 2*a*e*e*f + 2*a*e*f*f + 2*b*b*c*d + 2*b*b*c*e + 2*b*b*d*e + 2*b*b*d*f + 2*b*b*e*f + 2*b*c*c*d + 2*b*c*c*e + 2*b*c*d*d + - 8*b*c*d*e + - 6*b*c*d*f + 2*b*c*e*e + - 6*b*c*e*f + 2*b*d*d*e + 2*b*d*d*f + 2*b*d*e*e + - 6*b*d*e*f + 2*b*d*f*f + 2*b*e*e*f + 2*b*e*f*f + 2*c*c*d*e + 2*c*c*d*f + 2*c*c*e*f + 2*c*d*d*e + 2*c*d*d*f + 2*c*d*e*e + - 6*c*d*e*f + 2*c*d*f*f + 2*c*e*e*f + 2*c*e*f*f";
}
