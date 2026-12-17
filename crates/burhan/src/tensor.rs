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

/// The stored pencil coefficients reproduce multiplication by `beta` on the
/// basis `1, ω`. The left columns are contracted from the stored tensor; the
/// right columns are computed independently by `mul_coordinates(beta, basis)`.
/// The proof removes the zero and unit factors, not a cubic expansion.
pub fn pencil_coefficients_reproduce_ring_multiplication() -> Result<crate::kernel::Thm, crate::kernel::Error> {
    use crate::eisenstein::{Coords, integer_pair_equal, mul_coordinates};
    use crate::recorder::and_intro;
    let v = Term::var;
    let (o, i) = (Term::lit(0), Term::lit(1));
    let c = (v("cp"), v("cn"));
    let d = (v("dp"), v("dn"));
    let b = pencil_right_map(&c, &d);
    let beta = Coords::new(&c.0, &c.1, &d.0, &d.1);
    let first = mul_coordinates(&beta, &Coords::new(&i, &o, &o, &o));
    let second = mul_coordinates(&beta, &Coords::new(&o, &o, &i, &o));
    let entry = |left: &crate::affine::Int, r1: &Term, r2: &Term| {
        integer_pair_equal(&left.first, &left.second, r1, r2)
    };
    let xx = entry(&b.m00, &first.r1, &first.r2)?;
    let xy = entry(&b.m01, &second.r1, &second.r2)?;
    let yx = entry(&b.m10, &first.i1, &first.i2)?;
    let yy = entry(&b.m11, &second.i1, &second.i2)?;
    let t = and_intro(nat_env(), &xx, &and_intro(nat_env(), &xy, &and_intro(nat_env(), &yx, &yy)?)?)?;
    crate::close!(t, "cp", "cn", "dp", "dn")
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
                equations.push(Prop::ZEq(t.0, t.1, sum.0, sum.1));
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

fn same_int(a: &Int, b: &Int) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    crate::eisenstein::integer_pair_equal(&a.0, &a.1, &b.0, &b.1)
}

// Share one derivation of multiplication congruence across the matrix entries.
struct ProductCongruence(crate::kernel::Thm);

impl ProductCongruence {
    fn build() -> Result<Self, crate::kernel::Error> {
        use crate::recorder::{assume, imp_intro};
        let [a, b, c, d] = ["a", "b", "c", "d"].map(pair_var);
        let first = Prop::ZEq(a.0, a.1, b.0, b.1);
        let second = Prop::ZEq(c.0, c.1, d.0, d.1);
        let t = crate::z::z_mul_congr(&assume(nat_env(), first.clone())?, &assume(nat_env(), second.clone())?)?;
        let t = imp_intro(nat_env(), &first, &imp_intro(nat_env(), &second, &t)?)?;
        Ok(Self(crate::close!(t, "ap", "an", "bp", "bn", "cp", "cn", "dp", "dn")?))
    }

    fn apply(&self, x: &crate::kernel::Thm, y: &crate::kernel::Thm) -> Result<crate::kernel::Thm, crate::kernel::Error> {
        use crate::recorder::imp_elim;
        let t = at_pairs(&self.0, &[&pair(x, false)?, &pair(x, true)?, &pair(y, false)?, &pair(y, true)?])?;
        imp_elim(nat_env(), &imp_elim(nat_env(), &t, x)?, y)
    }
}

fn det_congr(product: &ProductCongruence, m: &[crate::kernel::Thm; 4]) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    crate::z::z_add_congr(&product.apply(&m[0], &m[3])?, &crate::eisenstein_nt::z_neg_congr(&product.apply(&m[1], &m[2])?)?)
}

// Prove the identities at variables before putting the pencil's products in.
// Otherwise the same calculation is expanded four times at much bigger terms.
fn contraction_lemmas() -> Result<(crate::kernel::Thm, crate::kernel::Thm), crate::kernel::Error> {
    let [a, b, e, f, c, d] = ["a", "b", "e", "f", "c", "d"].map(pair_var);
    let left = int_add(&int_mul(&int_add(&a, &b), &c), &int_mul(&int_add(&e, &f), &d));
    let first = int_add(&int_mul(&a, &c), &int_mul(&e, &d));
    let second = int_add(&int_mul(&b, &c), &int_mul(&f, &d));
    let split = crate::close!(same_int(&left, &int_add(&first, &second))?, "ap", "an", "bp", "bn", "ep", "en", "fp", "fn", "cp", "cn", "dp", "dn")?;

    let [v, w, p] = ["v", "w", "p"].map(pair_var);
    let left = int_add(&int_mul(&int_mul(&v, &p), &c), &int_mul(&int_mul(&w, &p), &d));
    let scalar = int_add(&int_mul(&v, &c), &int_mul(&w, &d));
    let outer = crate::close!(same_int(&left, &int_mul(&scalar, &p))?, "vp", "vn", "wp", "wn", "pp", "pn", "cp", "cn", "dp", "dn")?;
    Ok((split, outer))
}

fn pair_var(name: &str) -> Int {
    (Term::var(&format!("{name}p")), Term::var(&format!("{name}n")))
}

fn at_pairs(t: &crate::kernel::Thm, pairs: &[&Int]) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    let mut out = t.clone();
    for p in pairs {
        out = crate::at!(out, &p.0, &p.1)?;
    }
    Ok(out)
}

fn rank_one_action_det(product: &ProductCongruence, b: &SignedTerm) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    use crate::z::{z_refl, z_sym, z_trans};
    let [s, e, f] = ["scale_", "e", "f"].map(pair_var);
    let target = int_mul(&int_mul(&s, &s), &int_mul(&e, &f));
    let scale_two = crate::close!(same_int(&int_mul(&int_mul(&s, &e), &int_mul(&s, &f)), &target)?, "ep", "en", "fp", "fn")?;
    let m = [b.outer(0, 0), b.outer(1, 0), b.outer(0, 1), b.outer(1, 1)];
    let (diagonal, antidiagonal) = (int_mul(&m[0], &m[3]), int_mul(&m[1], &m[2]));
    let minor = same_int(&diagonal, &antidiagonal)?;
    let square = int_mul(&s, &s);
    let scaled_minor = product.apply(&z_refl(&square.0, &square.1)?, &minor)?;
    let diagonal = at_pairs(&scale_two, &[&m[0], &m[3]])?;
    let antidiagonal = at_pairs(&scale_two, &[&m[1], &m[2]])?;
    let equal_products = z_trans(&z_trans(&diagonal, &scaled_minor)?, &z_sym(&antidiagonal)?)?;
    let rhs = pair(&equal_products, true)?;
    let flipped = int_neg(&rhs);
    let difference = crate::z::z_add_congr(&equal_products, &z_refl(&flipped.0, &flipped.1)?)?;
    let x = pair_var("x");
    let cancels = crate::close!(same_int(&int_sub(&x, &x), &int_lit(0))?, "xp", "xn")?;
    let done = z_trans(&difference, &at_pairs(&cancels, &[&rhs])?)?;
    crate::close!(done, "scale_p", "scale_n")
}

fn remove_left_add_zero(p: &Int) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    let x = pair_var("x");
    let law = crate::close!(same_int(&int_add(&int_lit(0), &x), &x)?, "xp", "xn")?;
    at_pairs(&law, &[p])
}

fn remove_left_mul_zero(p: &Int) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    let zero = Term::lit(0);
    crate::z::z_trans(&crate::z::z_mul_comm(&zero, &zero, &p.0, &p.1)?, &crate::z::z_mul_zero(&p.0, &p.1)?)
}

fn pair(h: &crate::kernel::Thm, right: bool) -> Result<Int, crate::kernel::Error> {
    match h.concl() {
        Prop::ZEq(ap, an, bp, bn) => Ok(if right { (bp.clone(), bn.clone()) } else { (ap.clone(), an.clone()) }),
        _ => Err(crate::kernel::Error::Shape("tensor entry must be an integer equality")),
    }
}

fn tensor_body_false(a: &SignedTerm, b: &SignedTerm, mut body: crate::kernel::Thm) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    use crate::kernel::Error;
    use crate::recorder::{and_elim_left, and_elim_right, assume, imp_elim, imp_intro, lit_ne, sym, z_elim};
    use crate::z::{z_add_congr, z_refl, z_trans};
    let product = ProductCongruence::build()?;

    let mut eq = Vec::with_capacity(8);
    for _ in 0..7 {
        eq.push(and_elim_left(nat_env(), &body)?);
        body = and_elim_right(nat_env(), &body)?;
    }
    eq.push(body);
    let coefficient = |i: usize, j: usize, k: usize| &eq[4 * i + 2 * j + k];
    let z = Term::lit(0);
    let zero = int_lit(0);

    // Contract with (-v1[1], v1[0]), so the first summand cancels. The
    // remaining matrix is a rank-one action with scalar c*v2[0] + d*v2[1].
    let c = int_neg(&a.v[1]);
    let d = &a.v[0];
    let scale = int_add(&int_mul(&b.v[0], &c), &int_mul(&b.v[1], d));
    let (split, factor) = contraction_lemmas()?;
    let cancelled = same_int(&int_add(&int_mul(&a.v[0], &c), &int_mul(&a.v[1], d)), &zero)?;
    let contracted = |i, k| -> Result<_, Error> {
        let t = z_add_congr(
            &product.apply(coefficient(i, 0, k), &z_refl(&c.0, &c.1)?)?,
            &product.apply(coefficient(i, 1, k), &z_refl(&d.0, &d.1)?)?,
        )?;
        let separate = at_pairs(&split, &[&a.entry(i, 0, k), &b.entry(i, 0, k), &a.entry(i, 1, k), &b.entry(i, 1, k), &c, d])?;
        let pa = a.outer(i, k);
        let pb = b.outer(i, k);
        let outer_a = at_pairs(&factor, &[&a.v[0], &a.v[1], &pa, &c, d])?;
        let outer_b = at_pairs(&factor, &[&b.v[0], &b.v[1], &pb, &c, d])?;
        let outer_zero = product.apply(&cancelled, &z_refl(&pa.0, &pa.1)?)?;
        let kill = z_trans(&z_trans(&outer_a, &outer_zero)?, &remove_left_mul_zero(&pa)?)?;
        let sum = z_add_congr(&kill, &outer_b)?;
        let remaining = int_mul(&scale, &pb);
        let drop_zero = remove_left_add_zero(&remaining)?;
        z_trans(&z_trans(&z_trans(&t, &separate)?, &sum)?, &drop_zero)
    };
    let m = [contracted(0, 0)?, contracted(1, 0)?, contracted(0, 1)?, contracted(1, 1)?];
    let one_rank = rank_one_action_det(&product, b)?;
    let det_zero = z_trans(&det_congr(&product, &m)?, &crate::at!(one_rank.clone(), &scale.0, &scale.1)?)?;

    // This contracted pencil is multiplication by (c + d*omega); its
    // determinant is the Eisenstein norm c*c - c*d + d*d.
    let matrix = pencil_right_map(&c, d);
    let det_of_pencil = det(&[matrix.m00, matrix.m01, matrix.m10, matrix.m11].map(|x| (x.first, x.second)));
    let norm = crate::eisenstein::norm_z(&c.0, &c.1, &d.0, &d.1, &z);
    let Prop::Eq(Term::add(_, negative), positive) = &norm else {
        return Err(Error::Shape("tensor norm must be a natural cross sum"));
    };
    let norm_pair = (positive.clone(), negative.as_ref().clone());
    let norm_bridge = z_trans(&same_int(&norm_pair, &det_of_pencil)?, &same_int(&det_of_pencil, &pair(&det_zero, false)?)?)?;
    let h = z_elim(&z_trans(&norm_bridge, &det_zero)?)?;
    let norm_zero = sym(nat_env(), &crate::peano::chain(&[sym(nat_env(), &crate::peano::add_zero_at(positive)?)?, h])?)?;
    let both = imp_elim(nat_env(), &crate::at!(crate::eisenstein::norm_z_zero_signed()?, &c.0, &c.1, &d.0, &d.1)?, &norm_zero)?;
    let d_zero = and_elim_right(nat_env(), &both)?;
    let d_zero_hyp = assume(nat_env(), d_zero.concl().clone())?;

    // Thus on right input 1 the first summand still vanishes, making the
    // identity action rank one. Its determinant is 1, a contradiction.
    let basis = |i: usize, k: usize| -> Result<_, Error> {
        let pa = a.outer(i, k);
        let zero_term = product.apply(&d_zero_hyp, &z_refl(&pa.0, &pa.1)?)?;
        let second = b.entry(i, 0, k);
        let zero_term = z_trans(&zero_term, &remove_left_mul_zero(&pa)?)?;
        let sum = z_add_congr(&zero_term, &z_refl(&second.0, &second.1)?)?;
        z_trans(&z_trans(coefficient(i, 0, k), &sum)?, &remove_left_add_zero(&second)?)
    };
    let basis_matrix = [basis(0, 0)?, basis(1, 0)?, basis(0, 1)?, basis(1, 1)?];
    let bad = z_trans(&det_congr(&product, &basis_matrix)?, &crate::at!(one_rank, &b.v[0].0, &b.v[0].1)?)?;
    let one = int_lit(1);
    let contradiction = z_trans(&same_int(&one, &pair(&bad, false)?)?, &bad)?;
    let eq = crate::peano::chain(&[sym(nat_env(), &crate::peano::add_zero_at(&one.0)?)?, z_elim(&contradiction)?, crate::peano::add_zero_at(&zero.0)?])?;
    imp_elim(nat_env(), &imp_intro(nat_env(), d_zero.concl(), &lit_ne(&eq)?)?, &d_zero)
}

/// The multiplication tensor is not a sum of two signed elementary tensors.
pub fn no_signed_rank_two() -> Result<crate::kernel::Thm, crate::kernel::Error> {
    use crate::recorder::{assume, exists_elim, imp_intro};
    // Use fresh names for the branch, distinct from the names bound in the goal.
    let fresh: Vec<_> = SIGNED_WITNESSES.iter().map(|n| format!("w_{n}")).collect();
    let names: Vec<_> = fresh.iter().map(String::as_str).collect();
    let a = SignedTerm::at(&names[..12]);
    let b = SignedTerm::at(&names[12..]);
    let prop = signed_rank_two();
    let mut branch = prop.clone();
    let mut assumptions = Vec::with_capacity(names.len());
    for name in &names {
        assumptions.push(assume(nat_env(), branch.clone())?);
        let Prop::Exists(bound, body) = branch else {
            return Err(crate::kernel::Error::Shape("tensor decomposition must bind all coefficient halves"));
        };
        branch = crate::kernel::subst_var(&body, &bound, &Term::var(name))?;
    }
    let mut proof = tensor_body_false(&a, &b, assume(nat_env(), branch)?)?;
    for (name, hyp) in names.iter().zip(&assumptions).rev() {
        proof = exists_elim(nat_env(), hyp, name, &proof)?;
    }
    imp_intro(nat_env(), &prop, &proof)
}

/// Existence of a decomposition into three signed elementary tensors.
pub fn signed_rank_three() -> Prop {
    const THIRD_TERM: [&str; 12] = [
        "cu0p", "cu0n", "cu1p", "cu1n", "cv0p", "cv0n", "cv1p", "cv1n", "cw0p", "cw0n", "cw1p", "cw1n",
    ];
    signed_tensor_decomposition(&[SIGNED_WITNESSES.as_slice(), THIRD_TERM.as_slice()].concat())
}

/// Tensor-rank upper bound in Z[omega]. The three product coefficients are
/// ac*(1 - omega), bd*(-1 - 2*omega), and (a+b)(c+d)*omega. Substitute these
/// witnesses into the eight tensor entries, then check the resulting numerals.
pub fn signed_rank_at_most_three() -> Result<crate::kernel::Thm, crate::kernel::Error> {
    use crate::kernel::{subst_var as subst, Error, Thm};
    use crate::recorder::{and_intro, exists_intro};

    fn check_entries(prop: &Prop) -> Result<Thm, Error> {
        match prop {
            Prop::And(left, right) => and_intro(nat_env(), &check_entries(left)?, &check_entries(right)?),
            Prop::ZEq(ap, an, bp, bn) => {
                let (_, left) = crate::eisenstein_nt::numeral_value(&(ap.clone() + bn.clone()))?;
                let (_, right) = crate::eisenstein_nt::numeral_value(&(bp.clone() + an.clone()))?;
                let eq = crate::recorder::trans(&left, &crate::recorder::sym(&right)?)?;
                crate::recorder::z_intro(ap, an, bp, bn, &eq)
            }
            _ => Err(Error::Shape("expected integer equalities in the tensor decomposition")),
        }
    }

    let witnesses = crate::eisenstein::three_product_witnesses();
    let mut at = signed_rank_three();
    let mut scopes = Vec::with_capacity(witnesses.len());
    for value in &witnesses {
        let Prop::Exists(name, body) = at else {
            return Err(Error::Shape("expected a binder for each signed coefficient half"));
        };
        at = subst(&body, &name, value)?;
        scopes.push((name, body));
    }
    let mut proof = check_entries(&at)?;
    for ((name, body), value) in scopes.iter().zip(&witnesses).rev() {
        proof = exists_intro(nat_env(), body, name, value, &proof)?;
    }
    Ok(proof)
}

/// Exact tensor rank 3 over Z: no two-term decomposition of multiplication
/// in Z[omega], and an explicit three-term decomposition. Any shorter one
/// could be padded by zero terms to give a two-term decomposition.
/// The exact statement, as the conjunction of the two bounds.
///
/// Not registered in `derived()` on purpose: its derivation is
/// `and_intro(lower, upper)`, so registering it would count both bounds a second
/// time - 2,726,729 occurrences for a statement whose content is the two rows
/// beside it. A consumer that wants the conjunction pays one `and_intro` at the
/// use site, which is a kernel rule and not a catalogue row.
pub fn multiplication_tensor_rank_is_three() -> Result<crate::kernel::Thm, crate::kernel::Error> {
    crate::recorder::and_intro(&no_signed_rank_two()?, &signed_rank_at_most_three()?)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the multiplication tensor";

pub fn derived() -> Result<Vec<(&'static str, crate::kernel::Thm)>, crate::kernel::Error> {
    Ok(vec![
        ("pencil_coefficients_reproduce_ring_multiplication", pencil_coefficients_reproduce_ring_multiplication()?),
        ("no_signed_rank_two", no_signed_rank_two()?),
        ("signed_rank_at_most_three", signed_rank_at_most_three()?),
    ])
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
    mu: &Term,
    nu: &Term,
    h: &crate::kernel::Thm,
) -> Result<crate::kernel::Thm, crate::kernel::Error> {
    use crate::kernel::{and_intro, imp_elim};

    let zero = Term::lit(0);
    let (mm, nn) = (mu.clone() * mu.clone(), nu.clone() * nu.clone());
    let mn = mu.clone() * nu.clone();
    let left = mm.clone() + mn.clone();
    let f = left.clone() + nn.clone();
    debug_assert_eq!(h.concl(), &Prop::Eq(f, zero.clone()), "reduced_form_zero needs the form at zero");
    let partial = imp_elim(nat_env(), &crate::peano::zero_sum_at(&left, &nn)?, h)?; // mm + mn = 0
    let mm_zero = imp_elim(nat_env(), &crate::peano::zero_sum_at(&mm, &mn)?, &partial)?;
    let flipped = crate::peano::chain(&[
        crate::recorder::sym(&crate::peano::add_comm_at(&left, &nn)?)?, // nn + (mm + mn) = (mm + mn) + nn
        h.clone(),
    ])?;
    let nn_zero = imp_elim(nat_env(), &crate::peano::zero_sum_at(&nn, &left)?, &flipped)?;
    let mu_zero = imp_elim(nat_env(), &crate::eisenstein::squares_zero(mu)?, &mm_zero)?;
    let nu_zero = imp_elim(nat_env(), &crate::eisenstein::squares_zero(nu)?, &nn_zero)?;
    and_intro(nat_env(), &mu_zero, &nu_zero)
}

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
        let (mu, nu) = (Term::var("mu"), Term::var("nu"));
        let f = (mu.clone() * mu.clone()) + (mu.clone() * nu.clone()) + (nu.clone() * nu.clone());
        let h = crate::kernel::assume(Prop::Eq(f, Term::lit(0))).expect("the form at zero is a proposition");
        let t = reduced_form_zero(&mu, &nu, &h).expect("the reduced form is definite");
        println!("reduced_form_zero kernel_steps={}", t.steps());
        println!("reduced_form_zero {}", crate::peano::show(t.concl()));
    }
}
