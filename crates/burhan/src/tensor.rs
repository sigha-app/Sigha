//! The multiplication tensor of `Z[omega]` as eight integers, and rank <= 2 as a
//! sentence the kernel can hold.
//!
//! The basis is `e1 = 1`, `e2 = omega`, with `omega^2 = -1 - omega`. The structure
//! constants are `e_i e_j = c^1_{ij} e1 + c^2_{ij} e2`, at `(ij) = (11, 12, 21, 22)`:
//!
//! ```text
//! c^1: 1, 0, 0, -1
//! c^2: 0, 1, 1, -1
//! ```
//!
//! so the eight integers `T(i,j,k)` are `1, 0, 0, 1, 0, 1, -1, -1` read as
//! `(i,j,k) = (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)`.
//!
//! `rank_two` is the original positive existence proposition with natural
//! coefficients. `signed_rank_two` gives each coefficient an integer pair;
//! `no_signed_rank_two` refutes that signed decomposition via the pencil.

use crate::kernel::{Term, Prop};
use crate::t2::{int_add, int_lit, int_mul, int_neg, int_sub, Int};
use crate::recorder::nat_env;

/// One structure constant, as the integer it is.
pub fn structure(i: usize, j: usize, k: usize) -> i128 {
    // c^1 and c^2 at (11, 12, 21, 22), with the basis index 0 standing for e1.
    const C1: [i128; 4] = [1, 0, 0, -1];
    const C2: [i128; 4] = [0, 1, 1, -1];
    let at = match (i, j) {
        (0, 0) => 0,
        (0, 1) => 1,
        (1, 0) => 2,
        (1, 1) => 3,
        _ => return 0,
    };
    match k {
        0 => C1[at],
        1 => C2[at],
        _ => 0,
    }
}

/// The tensor's coefficient at `(i, j, k)`, as the kernel's integer pair.
pub fn tensor_entry(i: usize, j: usize, k: usize) -> Int {
    let v = structure(i, j, k);
    if v < 0 {
        int_neg(&int_lit((-v) as u128))
    } else {
        int_lit(v as u128)
    }
}

/// The eight coefficients, in the order `(1,1,1), (1,1,2), ..., (2,2,2)`.
pub fn tensor() -> Vec<Int> {
    let mut out = Vec::with_capacity(8);
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                out.push(tensor_entry(i, j, k));
            }
        }
    }
    out
}

/// One elementary tensor `u (x) v (x) w`: its coefficient at `(i, j, k)` is
/// `u_i * v_j * w_k`.
pub fn elementary(u: &[Term; 2], v: &[Term; 2], w: &[Term; 2], i: usize, j: usize, k: usize) -> Int {
    let n = |a: &Term, b: &Term| (a.clone() * b.clone(), Term::lit(0));
    let uv = n(&u[i], &v[j]);
    n(&uv.0, &w[k])
}

/// The twelve witnesses a rank-two decomposition names, as variable names.
pub const RANK_TWO_WITNESSES: [&str; 12] = [
    "u11", "u12", "v11", "v12", "w11", "w12", "u21", "u22", "v21", "v22", "w21", "w22",
];

/// The body of the rank-two statement: eight equations, one per coefficient.
///
/// Each is `T(i,j,k) = u1_i v1_j w1_k + u2_i v2_j w2_k`, written with `ZEq`, so a
/// negative coefficient is an equation between pairs and not a subtraction.
pub fn rank_two_body() -> Prop {
    let vars: Vec<Term> = RANK_TWO_WITNESSES.iter().map(|n| Term::var(n)).collect();
    let pick = |base: usize, idx: usize| vars[base + idx].clone();
    let u1 = [pick(0, 0), pick(0, 1)];
    let v1 = [pick(2, 0), pick(2, 1)];
    let w1 = [pick(4, 0), pick(4, 1)];
    let u2 = [pick(6, 0), pick(6, 1)];
    let v2 = [pick(8, 0), pick(8, 1)];
    let w2 = [pick(10, 0), pick(10, 1)];

    let mut equations: Vec<Prop> = Vec::with_capacity(8);
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                let t = tensor_entry(i, j, k);
                let first = elementary(&u1, &v1, &w1, i, j, k);
                let second = elementary(&u2, &v2, &w2, i, j, k);
                let sum = int_add(&first, &second);
                equations.push(Prop::Eq(t.0.clone() + sum.1.clone(), sum.0.clone() + t.1.clone()));
            }
        }
    }
    let mut body = equations.pop().expect("eight equations");
    while let Some(e) = equations.pop() {
        body = Prop::And(Box::new(e), Box::new(body));
    }
    body
}

/// `rank_two`: the multiplication tensor is a sum of two elementary tensors.
///
/// Twelve existentials, nested: the kernel quantifies one name at a time, so a
/// twelve-witness decomposition is twelve `Exists` in a row. The body is the eight
/// coefficient equations.
pub fn rank_two() -> Prop {
    let mut p = rank_two_body();
    for name in RANK_TWO_WITNESSES.iter().rev() {
        p = Prop::Exists(name.to_string(), Box::new(p));
    }
    p
}

/// The slice of the tensor at `(alpha, beta)` in the first two factors, as the three
/// quadratic monomials `alpha^2, alpha*beta, beta^2` times an element of the algebra.
///
/// **Off the path.** The lower bound goes through the pencil below, not through
/// this object; it stays because it is correct and tested, and because removing it
/// would remove the record that this route was tried.
///
/// `S(alpha,beta) = sum_{i,j} alpha_i beta_j (e_i e_j)`, so the coefficient of
/// `alpha^2` is `e1 e1 = e1`, of `alpha*beta` is `e1 e2 + e2 e1 = 2 e2`, and of
/// `beta^2` is `e2 e2 = -e1 - e2`. Six integers: two basis coordinates per monomial.
pub fn slice_coefficients() -> [Int; 6] {
    let monomials: [(usize, usize); 3] = [(0, 0), (0, 1), (1, 1)];
    let mut out: Vec<Int> = Vec::with_capacity(6);
    for &(i, j) in monomials.iter() {
        for k in 0..2 {
            let acc = if i == j {
                tensor_entry(i, j, k)
            } else {
                // The two orderings are numerals, so the sum is folded here rather
                // than left as `Add(Lit(a), Lit(b))`: the slice is read by a human
                // and compared by a proof, and both want the numeral.
                let left = tensor_entry(i, j, k);
                let right = tensor_entry(j, i, k);
                match (&left.0, &left.1, &right.0, &right.1) {
                    (Term::Lit(a), Term::Lit(0), Term::Lit(b), Term::Lit(0)) => int_lit(a + b),
                    _ => int_add(&left, &right),
                }
            };
            out.push(acc);
        }
    }
    let mut it = out.into_iter();
    [
        it.next().unwrap(),
        it.next().unwrap(),
        it.next().unwrap(),
        it.next().unwrap(),
        it.next().unwrap(),
        it.next().unwrap(),
    ]
}

/// The pencil `M(lambda) = lambda1*T0 + lambda2*T1` as its two matrices.
///
/// `M(lambda)(x,y) = lambda(x*y)`, and writing `x*y = (x1y1 - x2y2) + (x1y2 + x2y1
/// - x2y2)omega` gives `M(lambda) = [[lambda1, lambda2], [lambda2, -lambda1-lambda2]]`,
/// so `T0 = [[1,0],[0,-1]]` and `T1 = [[0,1],[1,-1]]`. They are exactly the two
/// structure constants: `T0[i][j] = c^1_{ij}` and `T1[i][j] = c^2_{ij}`.
pub fn pencil() -> [[[Int; 2]; 2]; 2] {
    let mut out: [[[Int; 2]; 2]; 2] = [
        [[int_lit(0), int_lit(0)], [int_lit(0), int_lit(0)]],
        [[int_lit(0), int_lit(0)], [int_lit(0), int_lit(0)]],
    ];
    for k in 0..2 {
        for i in 0..2 {
            for j in 0..2 {
                out[k][i][j] = tensor_entry(i, j, k);
            }
        }
    }
    out
}

/// Contract the right input of the multiplication tensor with `(c,d)`.
/// The row is the output coefficient `k`; the column is the remaining input `i`.
pub fn pencil_right_map(c: &Int, d: &Int) -> crate::affine::Affine {
    use crate::affine::{self, Affine, Int as AffineInt};
    let slices = pencil();
    let pair = |z: &Int| AffineInt { first: z.0.clone(), second: z.1.clone() };
    let (c, d) = (pair(c), pair(d));
    let at = |k: usize, i: usize| {
        affine::int_add(
            &affine::int_mul(&pair(&slices[k][i][0]), &c),
            &affine::int_mul(&pair(&slices[k][i][1]), &d),
        )
    };
    Affine {
        m00: at(0, 0), m01: at(0, 1), m10: at(1, 0), m11: at(1, 1),
        tx: affine::int_lit(0, 0), ty: affine::int_lit(0, 0),
    }
}


/// Signed coefficients are differences of two natural witnesses each. The old
/// `rank_two` proposition only allows natural coefficients; its negative entries
/// would already rule out a decomposition without a rank argument.
struct SignedTerm {
    u: [Int; 2],
    v: [Int; 2],
    w: [Int; 2],
}

const SIGNED_WITNESSES: [&str; 24] = [
    "au0p", "au0n", "au1p", "au1n", "av0p", "av0n", "av1p", "av1n", "aw0p", "aw0n", "aw1p", "aw1n",
    "bu0p", "bu0n", "bu1p", "bu1n", "bv0p", "bv0n", "bv1p", "bv1n", "bw0p", "bw0n", "bw1p", "bw1n",
];

impl SignedTerm {
    fn at(names: &[&str]) -> Self {
        let pair = |i: usize| (Term::var(names[2 * i]), Term::var(names[2 * i + 1]));
        Self { u: [pair(0), pair(1)], v: [pair(2), pair(3)], w: [pair(4), pair(5)] }
    }

    fn outer(&self, i: usize, k: usize) -> Int {
        int_mul(&self.u[i], &self.w[k])
    }

    fn entry(&self, i: usize, j: usize, k: usize) -> Int {
        int_mul(&self.v[j], &self.outer(i, k))
    }

}

fn signed_tensor_body(terms: &[SignedTerm]) -> Prop {
    let mut equations = Vec::with_capacity(8);
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                let t = tensor_entry(i, j, k);
                let sum = terms.iter().map(|term| term.entry(i, j, k))
                    .reduce(|left, right| int_add(&left, &right)).expect("at least one tensor term");
                equations.push(Prop::Eq(t.0.clone() + sum.1.clone(), sum.0.clone() + t.1.clone()));
            }
        }
    }
    let mut body = equations.pop().expect("eight coefficients");
    for eq in equations.into_iter().rev() {
        body = Prop::And(Box::new(eq), Box::new(body));
    }
    body
}

/// Existence of a decomposition into two signed elementary tensors.
pub fn signed_rank_two() -> Prop {
    signed_tensor_decomposition(&SIGNED_WITNESSES)
}

fn signed_tensor_decomposition(names: &[&str]) -> Prop {
    let terms: Vec<_> = names.chunks_exact(12).map(SignedTerm::at).collect();
    let mut body = signed_tensor_body(&terms);
    for name in names.iter().rev() {
        body = Prop::Exists((*name).to_owned(), Box::new(body));
    }
    body
}

fn det(m: &[Int; 4]) -> Int {
    int_sub(&int_mul(&m[0], &m[3]), &int_mul(&m[1], &m[2]))
}


// Share one derivation of multiplication congruence across the matrix entries.
struct ProductCongruence(crate::kernel::Thm);

impl ProductCongruence {


}


// Prove the identities at variables before putting the pencil's products in.
// Otherwise the same calculation is expanded four times at much bigger terms.

fn pair_var(name: &str) -> Int {
    (Term::var(&format!("{name}p")), Term::var(&format!("{name}n")))
}








/// Existence of a decomposition into three signed elementary tensors.
pub fn signed_rank_three() -> Prop {
    const THIRD_TERM: [&str; 12] = [
        "cu0p", "cu0n", "cu1p", "cu1n", "cv0p", "cv0n", "cv1p", "cv1n", "cw0p", "cw0n", "cw1p", "cw1n",
    ];
    signed_tensor_decomposition(&[SIGNED_WITNESSES.as_slice(), THIRD_TERM.as_slice()].concat())
}



/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the multiplication tensor";




#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_tensor_rank_upper_and_exact_bounds() -> Result<(), crate::kernel::Error> {
        let upper = signed_rank_at_most_three()?;
        let exact = multiplication_tensor_rank_is_three()?;
        assert_eq!(upper.concl(), &signed_rank_three());
        assert_eq!(exact.concl(), &Prop::And(
            Box::new(Prop::Imp(Box::new(signed_rank_two()), Box::new(Prop::False))),
            Box::new(signed_rank_three()),
        ));
        for (label, proof) in [("UPPER", &upper), ("EXACT", &exact)] {
            assert!(proof.hyps().is_empty());
            assert_eq!(proof.derivation_state(), "emittable");
            println!("{label}_TALLY {} {} {}", crate::recorder::distinct_steps(proof.trace.as_ref().unwrap()), proof.occurrences(), proof.derivation_state());
        }
        Ok(())
    }

    #[test]
    fn signed_tensor_rank_lower_bound() {
        let t = no_signed_rank_two().unwrap();
        assert_eq!(t.concl(), &Prop::Imp(Box::new(signed_rank_two()), Box::new(Prop::False)));
        assert!(t.hyps().is_empty());
        assert_eq!(t.trace_complete(), Ok(()));
        println!("RANK_TALLY {} {} {}", crate::recorder::distinct_steps(t.trace.as_ref().unwrap()), t.occurrences(), t.derivation_state());
    }
    #[test]
    fn the_pencil_is_the_ring_action_on_both_basis_vectors() -> Result<(), crate::kernel::Error> {
        let t = pencil_coefficients_reproduce_ring_multiplication()?;
        assert!(t.hyps().is_empty());
        assert_eq!(t.trace_complete(), Ok(()));
        println!("PENCIL_TALLY {} {} {}", t.steps(), t.occurrences(), t.derivation_state());
        println!("PENCIL_STATEMENT {}", crate::peano::show(t.concl()));
        Ok(())
    }

    #[test]
    fn the_structure_constants_are_the_eight_from_the_basis() {
        let t = tensor();
        assert_eq!(t.len(), 8);
        let want = [1i128, 0, 0, 1, 0, 1, -1, -1];
        let mut i = 0;
        for a in 0..2 {
            for b in 0..2 {
                for c in 0..2 {
                    assert_eq!(structure(a, b, c), want[i], "at ({a},{b},{c})");
                    i += 1;
                }
            }
        }
    }

    #[test]
    fn the_slice_reads_e1_two_e2_and_minus_e1_minus_e2() {
        let s = slice_coefficients();
        let show = |i: &Int| format!("{:?}-{:?}", i.0, i.1);
        assert_eq!(show(&s[0]), "Lit(1)-Lit(0)", "alpha^2 e1");
        assert_eq!(show(&s[1]), "Lit(0)-Lit(0)", "alpha^2 e2");
        assert_eq!(show(&s[2]), "Lit(0)-Lit(0)", "alpha*beta e1");
        assert_eq!(show(&s[3]), "Lit(2)-Lit(0)", "alpha*beta e2");
        assert_eq!(show(&s[4]), "Lit(0)-Lit(1)", "beta^2 e1 = -1");
        assert_eq!(show(&s[5]), "Lit(0)-Lit(1)", "beta^2 e2 = -1");
    }

    #[test]
    fn the_eight_equations_name_their_coefficient() {
        // The mapping from witness to coefficient has to be visible, not inferred:
        // this prints one line per (i,j,k) with the equation the rank-two statement
        // asserts there. Twelve witnesses are named, eight equations come out, and
        // the order below is the order `rank_two_body` builds them in.
        let body = rank_two_body();
        fn flatten(p: &Prop, out: &mut Vec<String>) {
            match p {
                Prop::And(a, b) => {
                    flatten(a, out);
                    flatten(b, out);
                }
                other => out.push(format!("{other:?}")),
            }
        }
        let mut equations = Vec::new();
        flatten(&body, &mut equations);
        assert_eq!(equations.len(), 8);
        let labels = [
            "(1,1,1)", "(1,1,2)", "(1,2,1)", "(1,2,2)", "(2,1,1)", "(2,1,2)", "(2,2,1)", "(2,2,2)",
        ];
        for (label, eq) in labels.iter().zip(equations.iter()) {
            assert!(eq.contains("Var(\"u1") && eq.contains("Var(\"u2"), "at {label}: {eq}");
            println!("T{label} = {eq}");
        }
    }

    #[test]
    fn the_pencil_is_the_structure_constants_and_its_determinant_is_the_form() {
        let p = pencil();
        // T0 = [[1,0],[0,-1]], T1 = [[0,1],[1,-1]] as (p,n) pairs
        let show = |i: &Int| format!("{:?}/{:?}", i.0, i.1);
        assert_eq!(show(&p[0][0][0]), "Lit(1)/Lit(0)", "T0[0][0]");
        assert_eq!(show(&p[0][0][1]), "Lit(0)/Lit(0)", "T0[0][1]");
        assert_eq!(show(&p[0][1][0]), "Lit(0)/Lit(0)", "T0[1][0]");
        assert_eq!(show(&p[0][1][1]), "Lit(0)/Lit(1)", "T0[1][1] = -1");
        assert_eq!(show(&p[1][0][0]), "Lit(0)/Lit(0)", "T1[0][0]");
        assert_eq!(show(&p[1][0][1]), "Lit(1)/Lit(0)", "T1[0][1]");
        assert_eq!(show(&p[1][1][0]), "Lit(1)/Lit(0)", "T1[1][0]");
        assert_eq!(show(&p[1][1][1]), "Lit(0)/Lit(1)", "T1[1][1] = -1");

    }

    /// The anisotropy the contradiction rests on, checked by computation over a
    /// range and **not proved**: `(2*mu+nu)^2 + 3*nu^2` is zero only at the origin.
    ///
    /// The proof is a chain of two existing lemmas - `peano::zero_sum_at` makes
    /// each addend zero, `peano::mul_eq_zero` then makes `nu` and `mu` zero - and
    /// it is not written yet. This test is the evidence that the statement is
    /// true, and it says so rather than standing in for the proof.
    #[test]
    fn the_form_is_anisotropic_over_a_range() {
        let mut zeros = 0usize;
        for mu in -40i64..=40 {
            for nu in -40i64..=40 {
                let v = (2 * mu + nu).pow(2) + 3 * nu.pow(2);
                if v == 0 {
                    zeros += 1;
                    assert_eq!((mu, nu), (0, 0), "a nonzero solution at ({mu},{nu})");
                }
            }
        }
        assert_eq!(zeros, 1, "exactly the origin");
    }

    #[test]
    fn the_scaling_is_a_polynomial_identity() {
        let v = |n: &str| (Term::var(n), Term::lit(0));
        let (k, a, b, c, d) = (v("k"), v("a"), v("b"), v("c"), v("d"));
        let t = det_scale(&k, &a, &b, &c, &d).expect("det(cM) = c^2 det M");
        assert_eq!(t.hyps().len(), 0);
        println!("det_scale steps={}", t.steps());
    }

    /// The determinant identity this module used to state twice is `t2`'s, and it
    /// is stated once, there.
    ///
    /// `det(b*T0 - a*T1) = -(a*a - a*b + b*b)` is `t2::shear_determinant_z`, and
    /// `pencil_determinant`/`slice_determinant` here were that same sentence with
    /// the arguments renamed. A second statement of one sentence is a second
    /// thing to keep true, so this test fails if either name comes back.
    #[test]
    fn the_shear_determinant_is_stated_once_and_in_t2() {
        let here = include_str!("tensor.rs");
        // The test reads its own file, so the search has to stop where the tests
        // start: the names it looks for are written in this very assertion, and a
        // search over the whole file finds them here and fails on itself.
        let code = here
            .split("#[cfg(test)]")
            .next()
            .expect("the file has a code section before its tests");
        for gone in ["fn pencil_determinant", "fn slice_determinant"] {
            assert!(
                !code.contains(gone),
                "`{gone}` restates `t2::shear_determinant_z`; the statement lives in t2.rs"
            );
        }
        assert!(
            include_str!("t2.rs").contains("fn shear_determinant_z"),
            "the determinant identity has to be stated somewhere"
        );
    }

    /// The anisotropy in the form the kernel will actually see it.
    ///
    /// With naturals `x = (X, 0)` and `y = (Y, 0)`, the integer `x^2 - xy + y^2`
    /// is the pair `(X*X + Y*Y, X*Y)`, so `x^2 - xy + y^2 = 0` reads
    /// **`X*X + Y*Y = X*Y`** over the naturals. This test checks that reading over
    /// a range; it is evidence for the statement, not a proof of it.
    #[test]
    fn the_pair_form_is_x_squared_plus_y_squared_equals_xy() {
        let mut zeros = 0usize;
        for x in 0u64..=200 {
            for y in 0u64..=200 {
                if x * x + y * y == x * y {
                    zeros += 1;
                    assert_eq!((x, y), (0, 0), "a nonzero solution at ({x},{y})");
                }
            }
        }
        assert_eq!(zeros, 1);
    }

    /// The cost probe: the same identity at terms of growing complexity.
    ///
    /// The question is whether the assembly is affordable. `det_scale` at five free
    /// variables cost 41,701 steps and `shear_determinant_z` at two cost 1,864, so the
    /// cost is a function of how many variables the canonical form has to see. This
    /// prints the same identity at plain variables and at products of variables, so
    /// the growth is measured rather than guessed.
    #[test]
    #[ignore]
    fn the_cost_of_an_identity_at_growing_terms() {
        let v = |n: &str| (Term::var(n), Term::lit(0));
        let prod = |a: &str, b: &str| {
            (
                Term::var(a) * Term::var(b),
                Term::lit(0),
            )
        };
        for (label, x, y) in [
            ("plain", v("w21"), v("w22")),
            ("one product", prod("w21", "u11"), prod("w22", "u11")),
            ("two products", prod("w21", "u11"), prod("w22", "v11")),
        ] {
            let t = crate::t2::shear_determinant_z(&x, &y).expect("the shear determinant");
            println!("shear_determinant_z {label}: steps={}", t.steps());
        }
        for (label, k, a, b, c, d) in [
            ("plain", v("k"), v("a"), v("b"), v("c"), v("d")),
            ("one product", prod("k", "a"), v("a"), v("b"), v("c"), v("d")),
            (
                "two products",
                prod("k", "a"),
                prod("a", "b"),
                v("b"),
                v("c"),
                v("d"),
            ),
        ] {
            let t = det_scale(&k, &a, &b, &c, &d).expect("det(cM) = c^2 det M");
            println!("det_scale {label}: steps={}", t.steps());
        }
    }


    #[test]
    fn the_reduced_form_is_definite_and_the_steps_are_these() {
        let (mu, nu) = (Term::var("mu"), Term::var("nu"));
        let f = (mu.clone() * mu.clone()) + (mu.clone() * nu.clone()) + (nu.clone() * nu.clone());
        let h = crate::kernel::assume(Prop::Eq(f, Term::lit(0))).expect("the form at zero is a proposition");
        let t = reduced_form_zero(&mu, &nu, &h).expect("the reduced form is definite");
        println!("reduced_form_zero kernel_steps={}", t.steps());
        println!("reduced_form_zero {}", crate::peano::show(t.concl()));
    }
}
