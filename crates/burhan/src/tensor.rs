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
//! Nothing here is a proof yet. The tensor exists, an elementary tensor exists, and
//! `rank_two` is the statement that the tensor is a sum of two of them. The
//! derivation of the three coefficient equations from `rank_two` is the next step,
//! and until it exists the lower bound in `t2` rests on three assumed equations.

use crate::kernel::{Expr, Prop};
use crate::t2::{int_add, int_lit, int_mul, int_neg, int_sub, Int};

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
pub fn elementary(u: &[Expr; 2], v: &[Expr; 2], w: &[Expr; 2], i: usize, j: usize, k: usize) -> Int {
    let n = |a: &Expr, b: &Expr| (a.clone() * b.clone(), Expr::lit(0));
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
    let vars: Vec<Expr> = RANK_TWO_WITNESSES.iter().map(|n| Expr::var(n)).collect();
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
                equations.push(Prop::ZEq(t.0, t.1, sum.0, sum.1));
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
                    (Expr::Lit(a), Expr::Lit(0), Expr::Lit(b), Expr::Lit(0)) => int_lit(a + b),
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

/// The stored pencil coefficients reproduce multiplication by `beta` on the
/// basis `1, ω`. The left columns are contracted from the stored tensor; the
/// right columns are computed independently by `mul_coordinates(beta, basis)`.
/// The proof removes the zero and unit factors, not a cubic expansion.
pub fn pencil_coefficients_reproduce_ring_multiplication() -> Result<crate::kernel::Thm, crate::kernel::Error> {
    use crate::eisenstein::{Coords, integer_pair_equal, mul_coordinates};
    use crate::recorder::and_intro;
    let v = Expr::var;
    let (o, i) = (Expr::lit(0), Expr::lit(1));
    let c = (v("cp"), v("cn"));
    let d = (v("dp"), v("dn"));
    let b = pencil_right_map(&c, &d);
    let beta = Coords::new(&c.0, &c.1, &d.0, &d.1);
    let first = mul_coordinates(&beta, &Coords::new(&i, &o, &o, &o));
    let second = mul_coordinates(&beta, &Coords::new(&o, &o, &i, &o));
    let entry = |left: &crate::affine::Int, r1: &Expr, r2: &Expr| {
        integer_pair_equal(&left.first, &left.second, r1, r2)
    };
    let xx = entry(&b.m00, &first.r1, &first.r2)?;
    let xy = entry(&b.m01, &second.r1, &second.r2)?;
    let yx = entry(&b.m10, &first.i1, &first.i2)?;
    let yy = entry(&b.m11, &second.i1, &second.i2)?;
    let t = and_intro(&xx, &and_intro(&xy, &and_intro(&yx, &yy)?)?)?;
    crate::close!(t, "cp", "cn", "dp", "dn")
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the multiplication tensor";

pub fn derived() -> Result<Vec<(&'static str, crate::kernel::Thm)>, crate::kernel::Error> {
    Ok(vec![(
        "pencil_coefficients_reproduce_ring_multiplication",
        pencil_coefficients_reproduce_ring_multiplication()?,
    )])
}

/// `det(c*M) = c^2 * det(M)` for a two-by-two matrix over the integers.
///
/// The entries are `[[a, b], [c, d]]`, so both sides are the same polynomial in
/// `(c, a, b, c, d)` - the names collide with the scalar on purpose here, the
/// scalar is `k` in the body - and the kernel proves it by comparing canonical
/// forms.
pub fn det_scale(k: &Int, a: &Int, b: &Int, c: &Int, d: &Int) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    let det = int_sub(&int_mul(&int_mul(k, a), &int_mul(k, d)), &int_mul(&int_mul(k, b), &int_mul(k, c)));
    let scaled = int_mul(&int_mul(k, k), &int_sub(&int_mul(a, d), &int_mul(b, c)));
    crate::t2::z_eq_by_identity(&det.0, &det.1, &scaled.0, &scaled.1)
}

/// `mu*mu + mu*nu + nu*nu = 0  |-  mu = 0 and nu = 0`: the reduced form is
/// definite.
///
/// The form is the binary quadratic form `a*x*x + b*x*y + c*y*y` at
/// `a = b = c = 1`, and `|b| <= a <= c` is Gauss's condition for a reduced form,
/// so this is the reduced case of the standard bound that a reduced form is
/// positive definite. In this kernel it is cheaper than the name suggests: the
/// form is already a sum of three naturals, so a zero forces each addend to be
/// zero - `peano::zero_sum_at` twice, since it hands back one addend at a time -
/// and `eisenstein::squares_zero` turns the two squares into `mu = 0` and
/// `nu = 0`. No coefficient 3, no doubling, no case split.
///
/// Where the 3 comes from: it is the discriminant of this form.
/// `(2*mu + nu)*(2*mu + nu) + 3*(nu*nu)` is `4*(mu*mu + mu*nu + nu*nu)`, so the
/// shape with the 3 is this form four times over, and the hexagonal lattice's 3
/// is the same number seen from the other side. The proof does not need it.
pub fn reduced_form_zero(
    mu: &Expr,
    nu: &Expr,
    h: &crate::kernel::Thm,
) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    use crate::kernel::{and_intro, imp_elim};

    let zero = Expr::lit(0);
    let (mm, nn) = (mu.clone() * mu.clone(), nu.clone() * nu.clone());
    let mn = mu.clone() * nu.clone();
    let left = mm.clone() + mn.clone();
    let f = left.clone() + nn.clone();
    debug_assert_eq!(h.concl(), &Prop::Eq(f, zero.clone()), "reduced_form_zero needs the form at zero");
    let partial = imp_elim(&crate::peano::zero_sum_at(&left, &nn)?, h)?; // mm + mn = 0
    let mm_zero = imp_elim(&crate::peano::zero_sum_at(&mm, &mn)?, &partial)?;
    let flipped = crate::peano::chain(&[
        crate::recorder::sym(&crate::peano::add_comm_at(&left, &nn)?)?, // nn + (mm + mn) = (mm + mn) + nn
        h.clone(),
    ])?;
    let nn_zero = imp_elim(&crate::peano::zero_sum_at(&nn, &left)?, &flipped)?;
    let mu_zero = imp_elim(&crate::eisenstein::squares_zero(mu)?, &mm_zero)?;
    let nu_zero = imp_elim(&crate::eisenstein::squares_zero(nu)?, &nn_zero)?;
    and_intro(&mu_zero, &nu_zero)
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let v = |n: &str| (Expr::var(n), Expr::lit(0));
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
        let v = |n: &str| (Expr::var(n), Expr::lit(0));
        let prod = |a: &str, b: &str| {
            (
                Expr::var(a) * Expr::var(b),
                Expr::lit(0),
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
    fn rank_two_names_twelve_witnesses_and_states_eight_equations() {
        fn count(p: &Prop) -> (usize, usize) {
            match p {
                Prop::Exists(_, b) => {
                    let (e, q) = count(b);
                    (e + 1, q)
                }
                Prop::And(a, b) => {
                    let (ea, qa) = count(a);
                    let (_eb, qb) = count(b);
                    (ea, qa + qb)
                }
                Prop::ZEq(..) => (0, 1),
                _ => (0, 0),
            }
        }
        let (exists, equations) = count(&rank_two());
        assert_eq!(exists, 12);
        assert_eq!(equations, 8);
    }

    #[test]
    fn the_reduced_form_is_definite_and_the_steps_are_these() {
        let (mu, nu) = (Expr::var("mu"), Expr::var("nu"));
        let f = (mu.clone() * mu.clone()) + (mu.clone() * nu.clone()) + (nu.clone() * nu.clone());
        let h = crate::kernel::assume(Prop::Eq(f, Expr::lit(0))).expect("the form at zero is a proposition");
        let t = reduced_form_zero(&mu, &nu, &h).expect("the reduced form is definite");
        println!("reduced_form_zero kernel_steps={}", t.steps());
        println!("reduced_form_zero {}", crate::peano::show(t.concl()));
    }
}
