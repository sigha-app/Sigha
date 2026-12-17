//! The norm of `a + bω`, as a natural number.
//!
//! `N(a + bω) = a² − ab + b²` is the form the Eisenstein lane is built on, and it
//! has a subtraction in it. The naturals here have no `-`, so the form has to be
//! written in the shape that has none: `a² − ab + b² = (a − b)² + ab`, and the
//! difference `a - b` is the witness `k` that `b <= a` carries. The form is
//! `k*k + a*b` - two products added - and nothing is subtracted.
//!
//! Which coordinate is the larger is not something the form decides, and when it
//! is `b` the difference runs the other way. So the relation `norm_nat` carries
//! both directions as a disjunction, and `k` is the distance between the
//! coordinates. `norm_nat_swap` says the value does not depend on the order the
//! pair is written in; `norm_nat_distance` and `norm_nat_unique` say there is one
//! value per pair, whichever direction the witness runs. The two directions are
//! the two halves of one function, and that is what these four theorems say.
//!
//! The multiplication, and where it stands. `norm_mul_at` gives
//! `(a²+3b²)(c²+3d²) = k² + 3(ad+bc)²` at `k = ac - 3bd`, 31,431 steps; the blocked
//! route was the same identity at eight coordinates, 100 monomials a side, about
//! 400,000. Reaching `N(x*y) = N(x)N(y)` on `mul_coordinates` needs the two bases to
//! be related, and they differ by a factor four - `Z[sqrt-3]` contains `Z[omega]`
//! at index two, so the norm is multiplied by four and no change of basis removes
//! it. Two linear identities carry that relation, and both are stated as pairs:
//!
//! * `2U = X`, proved: `two_u_is_x`, 1,808 steps, where `U = u1*u2 - v1*v2` is the
//!   real coordinate of the product and `X = A1*B2 + B1*A2`.
//! * `4V = K + X`, proved: `four_v_is_k_plus_x`, 6,946 steps, where
//!   `V = u1*v2 + u2*v1 - v1*v2` is the imaginary
//!   coordinate and `K = A1*A2 - 3*B1*B2`. As pairs the positive side is
//!   `A1A2 + (u1u2+v1u2) + (u1u2+u1v2) + 3*(u1v2+v1u2)` and the negative side is
//!   `(u1v2+v1v2) + (v1u2+v1v2) + 3*(u1u2+v1v2)`; both sides were checked against
//!   the integers on four points.
//!
//! From the two, `K = 4V - 2U` (`k_is_four_v_minus_two_u`, 9,212, which carries
//! the 1,808 and 6,946 of the lemmas it subtracts). `K` is not an independent
//! quantity, and squaring it as `4V - 2U` is what keeps the last step at degree
//! two:
//!
//!   `K^2 + 3X^2 = (4V - 2U)^2 + 3(2U)^2 = 16V^2 - 16UV + 4U^2 + 12U^2`
//!              `= 16(U^2 - UV + V^2) = 16 N(x*y)`.
//!
//! That last line is the whole of the remaining arithmetic, and it is degree two
//! in the three atoms the product carries: `u1u2`, `v1v2` and `u1v2 + v1u2`. The
//! route that went through `4A3 = K + 3X` (`four_a3_is_k_plus_three_x`, 11,380)
//! and `4B3 = X - K` (`four_b3_is_x_minus_k`, 11,429) needs `(K+3X)^2` and
//! `(X-K)^2`, and a square of a difference is not a natural - both are kept, but
//! the path uses the degree-two line above.
//!
//! `K^2` is not a square either: `K` is the pair `(k1, k2)`, and
//! `k1*k1 + 4*k1*k2` is `(k1+k2)*(k1+k2)`, not `k1*k1`. So the step is stated as
//! the naturals allow - `K^2 + 4*k1*k2 = (k1+k2)^2` - and the same for `X`, which
//! gives `16n + 4*(k1*k2 + 3*x1*x2) = (k1+k2)^2 + 3*(x1+x2)^2` at the product's
//! norm `n`. The substitution of `K = 4V - 2U` into a square is the one place
//! `z::z_mul_congr` is needed, and it is needed once.
//!
//! The division is stated as `4*N(r) <= 3*N(beta)`, never as three quarters: the
//! three comes from `|a|, |b| <= 1/2` giving `a² - ab + b² <= 1/4 + 1/4 + 1/4`, and
//! `divmod.rs` is over the naturals, so a division in `Z[omega]` is a new theorem
//! over `zorder`, not a reuse.
//!
//! When a chain of rewrites fails, print each step's own equation and read the two
//! that do not meet. `add_congr` and `mul_congr` do not check the shape of what they
//! are given, so an equation about a product will sit inside a sum without
//! complaint and the failure surfaces several steps later at a middle term that
//! looks unrelated. One `eprintln` of the conclusion per step turns that into the
//! line that is wrong.
//!
//! One trap before the multiplication: `norm_z(a1, b1, a2, b2, n)` reads the real
//! coordinate as `a1 - b1` and the imaginary one as `a2 - b2`, while
//! `Coords::new(a1, a2, b1, b2)` reads the real pair as `(a1, a2)` and the
//! imaginary pair as `(b1, b2)`. The two orders are transposed, and a statement
//! that mixes them is false rather than hard - it fails by not being true. Nothing
//! related `norm_z` to `mul_coordinates` before the multiplicativity work, so the
//! two grew up separately. Until the names are unified, a norm of a product is
//! written `norm_z(p.r1, p.r2, p.i1, p.i2, n)` and its factors
//! `norm_z(a1, a2, b1, b2, n)`.
//!
//! Two rules a proof in this file keeps running into. The kernel compares
//! propositions by their written form, so the binder name of an `Exists` and the
//! witness a `Le` carries are part of the statement: a lemma taken from another
//! module is applied at the names *that* module wrote, not at names of our own
//! choosing. And a premise whose derivation was never recorded still counts -
//! `Thm::steps` walks through it at the premise's own number instead of stopping.
//!
//! Why a relation and not a function: a term here is `0`, `+` and `*` over
//! variables, so a function of the pair would be a polynomial, and no polynomial
//! without a subtraction in it equals `a² − ab + b²` at `a = a1 - a2` - the
//! coefficient of `a1*a2` in `a²` is negative, and every other term of the
//! expansion keeps its sign. The value is carried the way `<=` and division carry
//! theirs: written down, and shown to be the only one.
//!
//! Where this belongs, recorded before the move rather than after it. The 2x2
//! determinant, the norm form and its anisotropy are one layer, because in
//! dimension two the determinant of two vectors *is* the area of the
//! parallelogram they span. Three pieces of work read that one layer: Gauss
//! reduction of a lattice uses `|b1 ∧ b2|` for correctness and termination, and
//! on `Z[omega]` that reduction is the Euclidean algorithm; the preimage of
//! `alpha` modulo `beta` - the `q` that minimises `|alpha - q*beta|` - is the
//! closest-vector problem in dimension two, which Gauss reduction solves exactly,
//! and it is the same `q` the sharp-1/3 bound needs; and the tensor lane's lower
//! bound is the area form never vanishing off the origin. So the determinant
//! theorems, `norm_nat` and `norm_nat_zero` want to sit together in one shared
//! layer that all three cite. That move happens after the assembly lands and
//! after the anisotropy is proved - not mid-flight - and this paragraph is the
//! note that keeps it from being rediscovered.
//!
//! No kernel rule is added, and the three trusted lists do not move.

// Every rule that can appear in a derivation comes from the recorder, not from
// the kernel: a theorem whose derivation stops at an unwrapped rule carries no
// trace there, and `Thm::steps` then reports the tree size instead of the size
// of the derivation. The rules are the same rules - `recorder` wraps the
// kernel's own and writes down that they happened - so no statement and no law
// changes; what changes is that the derivation is written down.
use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{add_congr, all_elim, all_intro, and_elim_left, and_elim_right, and_intro, assume, exists_elim, exists_intro, false_elim, imp_elim, imp_intro, or_elim, or_intro_left, or_intro_right, refl, succ_congr, sym, trans};
use crate::kernel::subst_var as subst;
use crate::{divmod, order, peano, total};
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts, sym_parts, apply_parts};

/// `NormNat(a, b, k, n)`: `k` is the distance between `a` and `b`, and `n` is
/// `a² − ab + b²` written without a subtraction.
///
/// The distance is one of the two directions, `b + k = a` or `a + k = b`, and the
/// value is `k*k + a*b`, which is `(a − b)² + ab` with the difference standing in
/// as the witness. At `a = b` both directions hold at `k = 0` and both give the
/// same value, which is what `norm_nat_unique` turns into one value per pair.
pub fn norm_nat(a: &Term, b: &Term, k: &Term, n: &Term) -> Prop {
    Prop::And(Box::new(apart(a, b, k)), Box::new(value(a, b, k, n)))
}







/// `4*(k*k + (v+k)*v) = ((v+k)+v)*((v+k)+v) + 3*(k*k)`: four times the norm is a
/// sum of two squares.
///
/// This is `4(u² − uv + v²) = (u+v)² + 3(u−v)²` at `u = v + k`, with the distance
/// `k` the norm already carries. Both sides are carried to `4*(k*k + (v*v + v*k))`:
/// nothing is subtracted, so a bound on the norm is a bound on two squares.


/// `((v+k)+v)*((v+k)+v) = 4*(v*v + v*k) + k*k`: the square of the sum, with the
/// numeral work done by `four_at`.
///
/// The right-hand side of `4(u² − uv + v²) = (u+v)² + 3(u−v)²` at `u = v + k`.



/// `3*x = (x+x) + x`: the numeral three is two plus one.


/// `(x+x)*(x+x) = 4*(x*x)`: the square of a double is four times the square.
///
/// The two coordinates of a point are each at most half the bound, so the bound
/// on a coordinate is stated at its double; a bound on a square then has to read
/// the doubled coordinate's square as four squares, and this is that step.


/// `(x+x)*(y+y) = 4*(x*y)`: a double times a double is four times the product.
///
/// The cross term `u*v` of the form is bounded by the product of the two
/// doubled coordinates, and this is the step that reads that product back as
/// four times `u*v`.













/// `NormZ(a1, b1, a2, b2, n)`: the norm of the point `(a1 - b1, a2 - b2)`, with the
/// subtraction carried as a pair of naturals rather than as a negative number.
///
/// `x = a1 - b1` and `y = a2 - b2`, and the value is `x*x - x*y + y*y`. Expanded,
/// the positive terms are `a1*a1 + b1*b1 + a2*a2 + b2*b2 + a1*b2 + b1*a2` and the
/// negative ones are `2*a1*b1 + a1*a2 + b1*b2 + 2*a2*b2`, so the value is written
/// the way this tree writes every value it cannot name as a term: one equation
/// between two sums of naturals, `n + negative = positive`. A pair `(a, b)` is the
/// signed coordinate `a - b`, which is the shape the integers already have here,
/// and the two coordinates are a pair of pairs.
pub fn norm_z(a1: &Term, b1: &Term, a2: &Term, b2: &Term, n: &Term) -> Prop {
    let positive = (a1.clone() * a1.clone())
        + (b1.clone() * b1.clone())
        + ((a2.clone() * a2.clone()) + (b2.clone() * b2.clone()))
        + ((a1.clone() * b2.clone()) + (b1.clone() * a2.clone()));
    let negative = (Term::lit(2) * (a1.clone() * b1.clone()))
        + ((a1.clone() * a2.clone()) + (b1.clone() * b2.clone()))
        + (Term::lit(2) * (a2.clone() * b2.clone()));
    Prop::Eq(n.clone() + negative, positive)
}



/// `b + k = a or a + k = b`: `k` is the distance between the two coordinates.
fn apart(a: &Term, b: &Term, k: &Term) -> Prop {
    Prop::Or(
        Box::new(Prop::Eq(b.clone() + k.clone(), a.clone())),
        Box::new(Prop::Eq(a.clone() + k.clone(), b.clone())),
    )
}

/// `n = k*k + a*b`: the value half of the relation.
fn value(a: &Term, b: &Term, k: &Term, n: &Term) -> Prop {
    Prop::Eq(n.clone(), (k.clone() * k.clone()) + (a.clone() * b.clone()))
}

/// `exists k. a + k = b`, which is the shape `total::le_total` states.
fn le_at(a: &Term, b: &Term) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(a.clone() + Term::var("k"), b.clone())),
    )
}

/// `exists k n. NormNat(a, b, k, n)`.
fn norm_at(a: &Term, b: &Term) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Exists(
            "n".to_string(),
            Box::new(norm_nat(a, b, &Term::var("k"), &Term::var("n"))),
        )),
    )
}








/// The four coordinates of an element of `Z[w]`: `(r1 - r2) + (i1 - i2)w`.
///
/// The kernel states an integer as a pair of naturals, so an element is two pairs
/// and every coordinate formula reads all four. This is the one place they travel
/// together, so a formula takes two of these instead of eight naturals.
#[derive(Clone)]
pub struct Coords {
    pub(crate) r1: Term,
    pub(crate) r2: Term,
    pub(crate) i1: Term,
    pub(crate) i2: Term,
}

impl Coords {
    pub(crate) fn new(a1: &Term, a2: &Term, b1: &Term, b2: &Term) -> Self {
        Coords {
            r1: a1.clone(),
            r2: a2.clone(),
            i1: b1.clone(),
            i2: b2.clone(),
        }
    }
}








/// The four coordinates of the product `x * y` in `Z[w]`, as pairs of naturals.
///
/// `x` is `(a1 - a2) + (b1 - b2)w` and `y` is `(c1 - c2) + (d1 - d2)w`, and
/// `w^2 = -1 - w`, so the product is `(ac - bd) + (ad + bc - bd)w`. Each of the
/// two integers is a difference of two sums of products, which is the pair the
/// kernel's `ZEq` reads.
pub(crate) fn mul_coordinates(x: &Coords, y: &Coords) -> Coords {
    let (a1, a2, b1, b2) = (&x.r1, &x.r2, &x.i1, &x.i2);
    let (c1, c2, d1, d2) = (&y.r1, &y.r2, &y.i1, &y.i2);
    let p = |x: &Term, y: &Term| x.clone() * y.clone();
    let real_first = p(a1, c1) + p(a2, c2) + p(b1, d2) + p(b2, d1);
    let real_second = p(a1, c2) + p(a2, c1) + p(b1, d1) + p(b2, d2);
    let imag_first =
        p(a1, d1) + p(a2, d2) + p(b1, c1) + p(b2, c2) + p(b1, d2) + p(b2, d1);
    let imag_second =
        p(a1, d2) + p(a2, d1) + p(b1, c2) + p(b2, c1) + p(b1, d1) + p(b2, d2);
    Coords {
        r1: real_first,
        r2: real_second,
        i1: imag_first,
        i2: imag_second,
    }
}










/// The right-nested form of a list of terms: `t1 + (t2 + (t3 + t4))`.
fn right_of(ts: &[Term]) -> Term {
    let mut acc = ts[ts.len() - 1].clone();
    for t in ts[..ts.len() - 1].iter().rev() {
        acc = t.clone() + acc;
    }
    acc
}




/// How many steps the term matcher may take before it gives up.
///
/// A proof search that loops is worse than one that refuses: a refusal names the
/// terms, and a loop takes the whole round. The recursion below is structural and
/// shrinks its left side every step, so this never trips on a real match; it is
/// here so that a shape nobody anticipated comes back as `Shape` and not as a hang.
const MATCH_BUDGET: u32 = 200_000;





/// `pos(s)` as `norm_z` writes it, before anything is opened.
fn norm_positive_at(s1: &Term, t1: &Term, s2: &Term, t2: &Term) -> Term {
    let (a1, b1, a2, b2) = (s1, t1, s2, t2);
    (a1.clone() * a1.clone())
        + (b1.clone() * b1.clone())
        + ((a2.clone() * a2.clone()) + (b2.clone() * b2.clone()))
        + ((a1.clone() * b2.clone()) + (b1.clone() * a2.clone()))
}

/// `neg(s)` as `norm_z` writes it, before anything is opened.
fn norm_negative_at(s1: &Term, t1: &Term, s2: &Term, t2: &Term) -> Term {
    let (a1, b1, a2, b2) = (s1, t1, s2, t2);
    (Term::lit(2) * (a1.clone() * b1.clone()))
        + ((a1.clone() * a2.clone()) + (b1.clone() * b2.clone()))
        + (Term::lit(2) * (a2.clone() * b2.clone()))
}





/// `3*x + 3*x = 6*x`: the two halves of a doubled cross term come back as one.
///
/// A squared sum hands back its cross term twice, once from each order of the two
/// factors, and a coefficient of three on each makes six. The kernel has no
/// scalar multiplication to lean on: the six comes from `(3+3)*x`.


/// `3*(ad+bc)² = 3a²d² + 6abcd + 3b²c²`: the cross square of the identity with its
/// coefficient carried through and its two middle terms added together.


/// `(x*y)*(z*w) = (x*z)*(y*w)`: `y` and `z` trade places across the two halves.
///
/// Five steps and nothing else moves: `z` is brought inside the first half, traded
/// with `y`, and taken back out.


/// `(a*a)*(3*(d*d)) = 3*((a*a)*(d*d))`: the coefficient three comes out of the
/// right factor.


/// `(3*(b*b))*(3*(d*d)) = 9*((b*d)*(b*d))`: the two threes make a nine, and the
/// two squares of a product are the square of the product.


/// The left side of the identity, carried to one shape: five terms,
/// `a²c² + 3(b²c²) + 3(a²d²) + 9(bd)² + 6abcd`.



/// The right side of the identity, carried to the left side's five terms.


/// The closed Brahmagupta identity:
/// `(a²+3b²)(c²+3d²) + 6abcd = (ac)² + 9(bd)² + 3(ad+bc)²`.
///
/// Both sides are carried to the same five terms and matched. Nothing is
/// subtracted and nothing is divided, so it holds at zero coordinates as well; the
/// difference `ac - 3bd` enters later, through its square.


/// `(3*x)*(3*x) = 9*(x*x)`: two threes on one factor make a nine.


/// `(b*d)*(a*c) = (a*b)*(c*d)`: the product of the two coordinates read one way is
/// the four coordinates read the other.


/// `6*(3*x) = 18*x`: six threes are eighteen.


/// `k*(3*x) = 3*(k*x)`: the coefficient comes out of the factor the distance
/// multiplies.


/// `9*x + 9*x = 18*x`: the two nines of a doubled term come back as eighteen.



/// `((3bd)² + k*(3bd)) + ((3bd)*k + k²) = k² + (9*(bd)² + 6*(bd)*k)`: the square of
/// `3*(b*d) + k`, opened and read as a value in `bd` and `k`.
///
/// This is `(ac)²` once the hypothesis says `3*(b*d) + k = a*c`, written without
/// the hypothesis so that it is a statement about the terms themselves.




/// `2*x = x + x`: the numeral two is one plus one.



/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened: `(a*d + b*c)*(a*d + b*c)`
/// as a sum of three monomials.







/// Whether `target` sits somewhere inside `e`.
fn holds(e: &Term, target: &Term) -> bool {
    if e == target {
        return true;
    }
    if let Some((l, r)) = crate::term_ops::add_parts(e) {
        return holds(l, target) || holds(r, target);
    }
    if let Some((l, r)) = crate::term_ops::mul_parts(e) {
        return holds(l, target) || holds(r, target);
    }
    false
}

/// `(x+y) + (z+w) = (x+z) + (y+w)`: four summands, two pairings.





















/// Conjugation on the signed natural pairs for `c + dω`.
/// `N(ω)=1`, so `conj(ω)=ω⁻¹=ω²=-1-ω`. Thus the real coordinate
/// changes from `c` to `c-d`, and the imaginary coordinate changes to `-d`.
fn conjugate_coords(z: &Coords) -> Coords {
    Coords {
        r1: z.r1.clone() + z.i2.clone(),
        r2: z.r2.clone() + z.i1.clone(),
        i1: z.i2.clone(),
        i2: z.i1.clone(),
    }
}




















// ---------------------------------------------------------------------------
// The element's own laws: `Z[w]` as a ring and not as four coordinates.
//
// An element is the four naturals `Coords` already carries, and an equality of
// two elements is the conjunction of the two integer equalities, one per axis.
// Every lemma below therefore ends the same way: `sum_equal` on the naturals,
// `z_intro` on each axis, `and_intro` on the pair. Nothing here is a new rule
// and nothing here is an axiom.
// ---------------------------------------------------------------------------

/// `x = y` in `Z[w]`: the real axes are the same integer and the `w` axes are.
pub(crate) fn element_eq(x: &Coords, y: &Coords) -> Prop {
    Prop::And(
        Box::new(Prop::Eq(x.r1.clone().clone() + y.r2.clone().clone(), y.r1.clone().clone() + x.r2.clone().clone())),
        Box::new(Prop::Eq(x.i1.clone().clone() + y.i2.clone().clone(), y.i1.clone().clone() + x.i2.clone().clone())),
    )
}






















// ---------------------------------------------------------------------------
// Sums of monomials, matched by hand
// ---------------------------------------------------------------------------

/// The right side of an equation.
fn rhs(t: &Thm) -> Result<Term, Error> {
    match t.concl() {
        Prop::Eq(_, r) => Ok(r.clone()),
        _ => Err(Error::Shape("expected an equation")),
    }
}

/// The order the two factors of a product are written in, for `factors_ordered`.
fn shape_key(e: &Term) -> String {
    format!("{e:?}")
}






/// `forall b k. k*k + (b + k)*b = (b + k)*k + b*b`: the norm has two shapes and
/// they are the same number.
///
/// The left side is `(a - b)^2 + a*b` at `a = b + k`, the right side is
/// `a*(a - b) + b^2` at the same `a`. Opened out, both are `k*k + b*b + k*b` and
/// `b*k + k*k + b*b`: the same three products, and the permutation between them is
/// one `mul_comm` on `k*b` and the summands moved.
pub const NORM_NAT_SHAPE: &str =
    "script 1\ngoal: forall b. forall k. k * k + (b + k) * b = (b + k) * k + b * b\nsteps:\n  intros\n  identity\n";












// ---------------------------------------------------------------------------
// The algorithm the lower bound is about.
//
// Nothing in this tree defined a bilinear algorithm, so the definition is written
// here, once, as a proposition. What it says, for a length `r`:
//
//   exists  p_i q_i : Z (the coefficients of a linear form in x)
//           r_i s_i : Z (the coefficients of a linear form in y)
//           c_i     : Z[w]
//   forall  x y : Z[w]
//     x*y = sum_{i<r} (p_i*x_r + q_i*x_i)*(r_i*y_r + s_i*y_i) * c_i
//
// and the three decisions in it are these:
//
// * **The forms go to `Z`, not to `Z[w]`.** A linear form is `p*x_r + q*x_i`, so
//   `phi_i(x)*psi_i(y)` is a product of two integers and one element multiplies it.
//   That is the count `mu_Z` is a count of: one multiplication of two integers.
//   A form to `Z[w]` would be four coefficients, and its product with another
//   would not be a product of one integer by one integer, so the length would
//   count something else.
// * **The element is `c_i`, four naturals**, the pair of pairs the rest of this
//   module writes an element as.
// * **`r` is a length, not a bound.** The statement is a proposition per `r`, and
//   `mu_Z = 3` is two of them: `not bilinear_algorithm(2)` and
//   `bilinear_algorithm(3)`. There is no `mu` term and no least-operator: the
//   kernel has no function on `Nat` to write one with, so "least" is the negation
//   of the smaller length, which is the same statement said the other way round.
//
// The names are indexed, so the same builder writes the length the caller asks
// for and no second builder is needed for a length of three.
/// The twelve coefficient names of one term, in the order the `exists` binds them.
const COEFFS: [&str; 12] = [
    "pp", "pn", "qp", "qn", "rp", "rn", "sp", "sn", "ca", "cb", "cc", "cd",
];

/// The body of `bilinear_algorithm(r)`: each coefficient is free where `w` has
/// `None` and is that witness where it has `Some`.
///
/// One builder writes both the statement and the instances of it that a witness
/// proof has to discharge, so a length is written once and not twice.
fn algorithm_body(r: usize, w: &[Option<Term>]) -> Prop {
    assert_eq!(w.len(), 12 * r, "one witness slot per coefficient");
    let zero = Term::lit(0);
    let xr = (Term::var("x1"), Term::var("x2"));
    let xi = (Term::var("x3"), Term::var("x4"));
    let yr = (Term::var("y1"), Term::var("y2"));
    let yi = (Term::var("y3"), Term::var("y4"));
    let mut terms: Vec<Coords> = Vec::new();
    for i in 1..=r {
        let n = |s: &str| {
            let k = (i - 1) * 12
                + COEFFS
                    .iter()
                    .position(|c| *c == s)
                    .expect("a coefficient name");
            match &w[k] {
                Some(e) => e.clone(),
                None => Term::var(&format!("{s}{i}")),
            }
        };
        let p = (n("pp"), n("pn"));
        let q = (n("qp"), n("qn"));
        let rr = (n("rp"), n("rn"));
        let ss = (n("sp"), n("sn"));
        let c = Coords::new(&n("ca"), &n("cb"), &n("cc"), &n("cd"));
        let phi = crate::t2::int_add(&crate::t2::int_mul(&p, &xr), &crate::t2::int_mul(&q, &xi));
        let psi = crate::t2::int_add(&crate::t2::int_mul(&rr, &yr), &crate::t2::int_mul(&ss, &yi));
        let u = crate::t2::int_mul(&phi, &psi);
        let rational = Coords::new(&u.0, &u.1, &zero, &zero);
        terms.push(mul_coordinates(&rational, &c));
    }
    let sum = terms
        .into_iter()
        .reduce(|a, b| Coords {
            r1: a.r1 + b.r1,
            r2: a.r2 + b.r2,
            i1: a.i1 + b.i1,
            i2: a.i2 + b.i2,
        })
        .expect("a length of at least one term");
    let x = Coords::new(&xr.0, &xr.1, &xi.0, &xi.1);
    let y = Coords::new(&yr.0, &yr.1, &yi.0, &yi.1);
    let mut body = element_eq(&mul_coordinates(&x, &y), &sum);
    for name in ["y4", "y3", "y2", "y1", "x4", "x3", "x2", "x1"] {
        body = Prop::All(name.to_string(), Box::new(body));
    }
    body
}

pub fn bilinear_algorithm(r: usize) -> Prop {
    let mut p = algorithm_body(r, &vec![None; 12 * r]);
    for name in algorithm_coeff_names(r).into_iter().rev() {
        p = Prop::Exists(name, Box::new(p));
    }
    p
}

/// The coefficient names of a length `r`, in the order the `exists` binds them.
fn algorithm_coeff_names(r: usize) -> Vec<String> {
    (1..=r)
        .flat_map(|i| COEFFS.iter().map(move |k| format!("{k}{i}")))
        .collect()
}

/// The witnesses of a length-3 algorithm, in the order `bilinear_algorithm` binds
/// them: `p, q, r, s` an integer each (a pair of naturals) and `c` four naturals.
///
/// The three products are `(a + bw)(c + dw)` split by `mul_is_three_products`, and
/// each of its three integer factors is written as the form of one term:
/// `ac` is `x_r y_r + x_i y_i` at `phi = x_r`, `psi = y_r`, `bd` is the same at
/// `phi = x_i`, `psi = y_i`, and `(a + b)(c + d)` is `phi = x_r + x_i`,
/// `psi = y_r + y_i`.
pub(crate) fn three_product_witnesses() -> Vec<Term> {
    // term, phi = (first, second), psi = (first, second), c = (c1, c2, c3, c4)
    let plan: [((u128, u128), (u128, u128), (u128, u128), (u128, u128), (u128, u128, u128, u128)); 3] = [
        // ac * (1 - w): phi = x_r, psi = y_r
        ((1, 0), (0, 0), (1, 0), (0, 0), (1, 0, 0, 1)),
        // bd * (-1 - 2w): phi = x_i, psi = y_i
        ((0, 0), (1, 0), (0, 0), (1, 0), (0, 1, 0, 2)),
        // (a + b)(c + d) * w: phi = x_r + x_i, psi = y_r + y_i
        ((1, 0), (1, 0), (1, 0), (1, 0), (0, 0, 1, 0)),
    ];
    let mut out = Vec::with_capacity(36);
    for (p, q, r, s, c) in plan {
        for pair in [p, q, r, s] {
            out.push(Term::lit(pair.0));
            out.push(Term::lit(pair.1));
        }
        for k in [c.0, c.1, c.2, c.3] {
            out.push(Term::lit(k));
        }
    }
    out
}


/// The witness slots of `algorithm_body` with the first `m` filled and the rest free.
fn w_prefix(ws: &[Term], m: usize) -> Vec<Option<Term>> {
    (0..ws.len())
        .map(|i| if i < m { Some(ws[i].clone()) } else { None })
        .collect()
}



// ---------------------------------------------------------------------------
// The product as three products.
//
// `x * y` is four integer products read one way (`ac`, `bd` and the two halves
// of the cross term) and the algorithm below is the same product read as three:
// the two squares and one product of sums. It is the upper bound the lower-bound
// lane is measured against, and it is the first statement in this module that is
// about a *count* of products rather than about one of them.
//
// The identity, at `x = a + bw` and `y = c + dw` with `a`, `b`, `c`, `d` the
// integers the pairs carry:
//
//   (a + bw)(c + dw) = ac(1 - w) + bd(-1 - 2w) + (a + b)(c + d)w
//
// and the right side is three products of one integer by one integer by one
// element, which is what a bilinear algorithm of length three is. Nothing here
// says that no algorithm of length two exists: that is a different statement
// about every pair of linear forms, and this module cannot state it.













/// `4*(p*p + p*q + q*q) = (2p+q)*(2p+q) + 3*(q*q)`: the opposite-sign form as
/// two squares.
///
/// `p^2 - pq + q^2` is the same-sign form and `four_norm` is its `m^2 + 3d^2`.
/// The mixed sign is `p^2 + pq + q^2`, and four of it is `(2p+q)^2 + 3q^2` - the
/// same shape at `m = 2p+q` and `d = q`, which is what lets the sharp chain run
/// unchanged on the other two corners of the fundamental parallelogram.









/// `exists k. x + k = y`, the shape an inequality takes when the witness is not
/// the caller's to name.
fn le_exists(x: &Term, y: &Term, binder: &str) -> Prop {
    Prop::Exists(
        binder.to_string(),
        Box::new(Prop::Eq(x.clone() + Term::var(binder), y.clone())),
    )
}


/// The four condition pairs a corner of the fundamental domain can take.
///
/// `c00` and `c11` are the same-sign corners, `c10` and `c01` the mixed ones.
/// Each is the entry `region_same` or `region_mixed` reads, with the witnesses
/// existentially bound so that a branch can introduce its own.
fn cond_00(a: &Term, b: &Term, bound: &Term) -> Prop {
    let two = Term::lit(2);
    Prop::And(
        Box::new(le_exists(
            &(two.clone() * a.clone()),
            &(b.clone() + bound.clone()),
            "k00a",
        )),
        Box::new(Prop::And(
            Box::new(le_exists(
                &(two * b.clone()),
                &(a.clone() + bound.clone()),
                "k00b",
            )),
            Box::new(le_exists(
                &(a.clone() + b.clone()),
                &bound.clone(),
                "k00c",
            )),
        )),
    )
}

fn cond_11(a: &Term, b: &Term, bound: &Term) -> Prop {
    let two = Term::lit(2);
    Prop::And(
        Box::new(le_exists(&b.clone(), &(two.clone() * a.clone()), "k11a")),
        Box::new(Prop::And(
            Box::new(le_exists(&a.clone(), &(two * b.clone()), "k11b")),
            Box::new(le_exists(
                &bound.clone(),
                &(a.clone() + b.clone()),
                "k11c",
            )),
        )),
    )
}

fn cond_10(a: &Term, b: &Term, bound: &Term) -> Prop {
    let two = Term::lit(2);
    Prop::And(
        Box::new(le_exists(
            &(bound.clone() + b.clone()),
            &(two.clone() * a.clone()),
            "k10a",
        )),
        Box::new(le_exists(&(two * b.clone()), &a.clone(), "k10b")),
    )
}

fn cond_01(a: &Term, b: &Term, bound: &Term) -> Prop {
    let two = Term::lit(2);
    Prop::And(
        Box::new(le_exists(
            &(bound.clone() + a.clone()),
            &(two.clone() * b.clone()),
            "k01a",
        )),
        Box::new(le_exists(&(two * a.clone()), &b.clone(), "k01b")),
    )
}


/// The two sides of a disjunction, for a caller that has to name them.
fn or_parts(t: &Thm) -> Result<(Prop, Prop), Error> {
    match t.concl() {
        Prop::Or(l, r) => Ok((l.as_ref().clone(), r.as_ref().clone())),
        _ => Err(Error::Shape("or_parts needs a disjunction")),
    }
}


/// How many times `rewrite_all` may re-enter before it gives up.
const REWRITE_BUDGET: u32 = 100_000;


/// The positive and negative halves of `norm_z` at a point whose two coordinates
/// are unsigned, i.e. at `(a1, 0, a2, 0)`.
fn octant_halves(a1: &Term, a2: &Term) -> (Term, Term) {
    let zero = Term::lit(0);
    let positive = (a1.clone() * a1.clone())
        + (zero.clone() * zero.clone())
        + ((a2.clone() * a2.clone()) + (zero.clone() * zero.clone()))
        + ((a1.clone() * zero.clone()) + (zero.clone() * a2.clone()));
    let negative = (Term::lit(2) * (a1.clone() * zero.clone()))
        + ((a1.clone() * a2.clone()) + (zero.clone() * zero.clone()))
        + (Term::lit(2) * (a2.clone() * zero.clone()));
    (positive, negative)
}










/// The four naturals `ω` sends `(a1, b1, a2, b2)` to.
fn omega_point(a1: &Term, b1: &Term, a2: &Term, b2: &Term) -> (Term, Term, Term, Term) {
    (
        b2.clone(),
        a2.clone(),
        a1.clone() + b2.clone(),
        b1.clone() + a2.clone(),
    )
}

/// The four naturals `ω²` sends `(a1, b1, a2, b2)` to.
fn omega2_point(a1: &Term, b1: &Term, a2: &Term, b2: &Term) -> (Term, Term, Term, Term) {
    let (c1, d1, c2, d2) = omega_point(a1, b1, a2, b2);
    omega_point(&c1, &d1, &c2, &d2)
}










/// `3*(m*m) + (m+2k)*(m+2k) + 4*(m*k) = 4*((m+k)*(m+k))`: the gap is `4*m*k`.
///
/// This is the identity the sharp constant turns on. The 3/4 bound bounds three
/// terms by `N*N` each and adds them; the 1/3 bound cannot, because
/// `3*m^2 + (m+2k)^2` is four squares' worth of `m` and `k` and only `4*m*k` is
/// missing to make it `4*(m+k)^2`. Both sides are carried to a sum of the three
/// atoms `m*m`, `m*k`, `k*k`, and the two are the same sum - four `m*m`, eight
/// `m*k`, four `k*k` - so `align` closes it once the expansions are written.


/// `3*(1*1 + 2*1) = 3*3`: the bound `3*N(r) <= N(beta)` is attained, so the
/// constant cannot be lowered.
///
/// The point is `(2/3, 1/3)`, the deep hole of the hexagonal lattice: with
/// `q = 1`, `kd = 1` the pair is `p = q + kd = 2` and the form is
/// `kd*kd + p*q = 3`, at `N = 3`. So `3*N = 9 = N*N`, and the inequality
/// `3*N(r) <= N(beta)` is an equality here - not an artefact of the statement but
/// the covering radius of the lattice, `1/sqrt(3)` squared, reached at a point.
///
/// This is the sharpness half only, and it is a closed computation: the two
/// sides are numerals and `eval_lit` is the whole proof. The bound itself, for
/// every pair and every `N`, is the region lemma that is not in the tree yet;
/// this theorem is what says the constant in it is the right one.


/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the norm on the Eisenstein integers";


/// `6*((a*b)*(c*d)) = (a*c)*(3*(b*d)) + (3*(b*d))*(a*c)`.
///
/// The cross term of the Brahmagupta identity, written as the two products the
/// integer coordinates of `a*c - 3*b*d` actually form. Both sides are the same
/// six products; the point is the shape, because `(a*c)*(3*(b*d))` is the first
/// coordinate of `k*k` for `k = a*c - 3*b*d` read as a pair.















#[cfg(test)]
mod tests {

    #[test]
    fn the_algorithm_statement_binds_what_it_says() {
        fn count(p: &Prop, ex: &mut usize, all: &mut usize) {
            match p {
                Prop::Exists(_, body) => {
                    *ex += 1;
                    count(body, ex, all);
                }
                Prop::All(_, body) => {
                    *all += 1;
                    count(body, ex, all);
                }
                Prop::And(a, b) | Prop::Or(a, b) | Prop::Imp(a, b) => {
                    count(a, ex, all);
                    count(b, ex, all);
                }
                _ => {}
            }
        }
        for r in [2usize, 3] {
            let (mut ex, mut all) = (0usize, 0usize);
            count(&bilinear_algorithm(r), &mut ex, &mut all);
            // twelve naturals per term: p, q, r and s are integers and an integer
            // is two naturals, and c is four; and eight for x and y.
            assert_eq!(ex, 12 * r, "the length-{r} statement binds {ex} coefficients");
            assert_eq!(all, 8, "the length-{r} statement binds {all} arguments");
        }
    }

    #[test]
    fn the_algorithm_statement_is_closed() {
        for r in [2usize, 3] {
            let p = bilinear_algorithm(r);
            assert!(
                crate::peano::free_vars(&p).is_empty(),
                "the length-{r} statement leaves a variable free"
            );
            let text = crate::peano::show(&p);
            println!("ALG r={r} chars={} head={}", text.len(), &text[..text.len().min(160)]);
        }
    }

    use super::*;














































}


/// A right-nested product of a factor list, as a term.
fn nest_right_value(v: &[Term]) -> Result<Term, Error> {
    let mut it = v.iter().rev();
    let mut acc = match it.next() {
        Some(f) => f.clone(),
        None => return Err(Error::Shape("nest_right_value needs a factor list")),
    };
    for f in it {
        acc = f.clone() * acc;
    }
    Ok(acc)
}












/// How many summands a term carries once every bracket is open.
pub fn leaf_count(e: &Term) -> usize {
    match e {
        _ if add_parts(e).is_some() => { let (l, r) = add_parts(e).unwrap(); leaf_count(l) + leaf_count(r) },
        _ => 1,
    }
}

// TEMP MIRROR BUILD








/// The four binder names `difference_division` closes its existential chain at,
/// outermost first.
///
/// The names live here and nowhere else: the callee builds its goal from them, and
/// a caller that has to close the same chain - the division test, through
/// `wrap_at!` - reads them from here instead of retyping the array. A name written
/// twice is a name that can disagree with itself, and `exists_intro` would then
/// close a chain the callee did not open.
pub const DIFFERENCE_DIVISION_NAMES: [&str; 4] = ["d", "v", "q2", "q1"];

/// The default binder names for [`difference_division_named`], outermost first.
///
/// `difference_division_named` takes its names from the caller so a proof can keep
/// them apart from its own; this is the set the division test uses, and the set it
/// closes the chain with. The callee reads it, the script reads it, and neither
/// writes the four strings out.
pub const DIFFERENCE_DIVISION_NAMED_NAMES: [&str; 4] = ["b", "vb", "q4", "q3"];



/// Only the hand-written reference under `cfg(test)` peels a four-binder chain by
/// name now: the script takes the names from the theorem with [`crate::peel!`].




#[cfg(test)]
mod coordinate_division_measured {
    use crate::kernel::*;


    fn fnv(bytes: &[u8]) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        for b in bytes {
            h ^= *b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }

}


// ---- M1: the norm is zero only at zero, for a signed point ----




/// One of the four cases: `h1 : p1 + k1 = q1` and `h2 : p2 + k2 = q2`, with
/// `positive`/`negative` the two halves of the norm equation and `h_norm` the
/// equation `negative = positive` it gives at `n = 0`.
// Twelve coordinates and the two derivations that order them: `a1`, `b1`, `a2`, `b2` are the
// two signed points, `k1`/`k2` the terms the norm is taken at, `h1`/`h2` the derivations that
// put each point in its region, and `negative`, `positive`, `h_norm`, `zero` the four facts the
// case splits on. They are the lemma's own statement, so a struct would rename them without
// making any of them optional, and would hide which one the proof is reading. This is the case
// the lint names, not a signature that grew.


// The second case: the same coordinates without the second point's `k2` and `h2`, ten in all,
// and the same reason - they belong to the statement the proof is about, not to the function.

#[cfg(test)]
mod measure_quarter {
    use super::*;


}

#[cfg(test)]
mod measure_sign {
    use super::*;

}

#[cfg(test)]
mod measure_three_quarters {
    use super::*;

}

#[cfg(test)]
mod the_sign_is_what_the_bound_needs {
    use super::*;

}

#[cfg(test)]
mod measure_norm_mul_at_elements {
    use super::*;

}

#[cfg(test)]
mod measure_norm_of_the_conjugate {
    use super::*;

}

#[cfg(test)]
mod measure_norm_respects_the_coordinates {
    use super::*;

}

#[cfg(test)]
mod measure_remainder_times_the_mirror {
    use super::*;

}




